let find_bounds (ty : Types.ty) =
  match Types.list_value_ranges ty with
  | [] -> None
  | (low, _) :: _ as ranges -> Some (low, snd (List.nth ranges (List.length ranges - 1)))

let rec list_gaps = function
  | (_, high) :: ((low, _) :: _ as later) -> (Z.succ high, Z.pred low) :: list_gaps later
  | [ _ ] | [] -> []

let sum_gaps ty ~is_counted =
  List.fold_left
    (fun total (low, high) ->
      let size = Logic.Integer (Z.succ (Z.sub high low)) in
      match is_counted low high with
      | Logic.Boolean true -> Logic.add total size
      | Logic.Boolean false -> total
      | condition -> Logic.add total (Logic.ite condition size (Logic.int 0)))
    (Logic.int 0)
    (list_gaps (Types.list_value_ranges ty))

let make_in_values ty term ~low ~high ~inclusive =
  List.fold_left
    (fun between (gap_low, gap_high) ->
      Logic.(
        between &&& not_ (less_equal (Integer gap_low) term &&& less_equal term (Integer gap_high))))
    Logic.(less_equal low term &&& (if inclusive then less_equal else less) term high)
    (list_gaps (Types.list_value_ranges ty))

let count_values ty ~low ~high ~inclusive =
  let span =
    if inclusive then Logic.add (Logic.subtract high low) (Logic.int 1) else Logic.subtract high low
  in
  let gaps =
    sum_gaps ty ~is_counted:(fun gap_low gap_high ->
        match (low, high) with
        | Logic.Integer low_value, Logic.Integer high_value ->
            Logic.Boolean (Z.lt low_value gap_low && Z.gt high_value gap_high)
        | _ -> Logic.(less low (Integer gap_low) &&& greater high (Integer gap_high)))
  in
  Logic.subtract span gaps

let offset_value ty ~low offset =
  let unskipped = Logic.add low offset in
  Logic.add unskipped
    (sum_gaps ty ~is_counted:(fun gap_low _ ->
         Logic.(less low (Integer gap_low) &&& greater_equal unskipped (Integer gap_low))))

let is_numeric (ty : Types.ty) = match ty with Types.Integer -> true | _ -> find_bounds ty <> None

let find_float_format (ty : Types.ty) =
  match Types.find_builtin ty with
  | Some Float32 -> Some (8, 24)
  | Some Float64 -> Some (11, 53)
  | _ -> None

let is_bool ty = Types.is_builtin Bool ty

let make_constructor_symbol (ty : Types.ty) variant =
  Logic.Symbol.Constructor { type_ = ty; variant }

let make_selector_symbol ty variant field = Logic.Symbol.Field { type_ = ty; variant; field }
let sequence_path : Path.t = Well_known.make_path Sequence

let make_sequence_type element =
  Types.Named { path = sequence_path; arguments = [ Types.Type element ] }

let find_type_interface (env : Env.t) (ty : Types.ty) =
  match ty with
  | Named { path; arguments } when Types.find_builtin ty = None -> (
      match Interface.Definition.find_interface env.lookups.interface path with
      | Some (Interface.Environment.Type_interface interface) ->
          Some (interface, Types.make_substitution interface.type_generics arguments)
      | _ -> None)
  | _ -> None

let find_visible_type (env : Env.t) (ty : Types.ty) =
  let ty = Types.erase_views ty in
  match ty with
  | Named { path; _ } when Types.find_builtin ty = None -> (
      match Tables.Type_table.find_opt env.visible_types ty with
      | Some visible -> visible
      | None ->
          let visible =
            Option.bind (find_type_interface env ty) (fun ((interface, _) as definition) ->
                if
                  (not interface.opaque)
                  || Path.locate_package path = Path.locate_package env.current
                then Some definition
                else None)
          in
          Tables.Type_table.replace env.visible_types ty visible;
          visible)
  | _ -> None

let unpack_constructors ?(erase_views = true) (interface : Types.type_interface) substitution =
  let substitute = if erase_views then Types.substitute_erased else Types.substitute in
  let list_fields (fields : Types.field list) =
    List.sort compare
      (List.map
         (fun (field : Types.field) -> (field.field_name, substitute substitution field.field_type))
         fields)
  in
  match interface.shape with
  | Record fields -> Some [ (None, list_fields fields) ]
  | Sum variants ->
      Some
        (List.sort compare
           (List.map
              (fun (variant : Types.variant) ->
                ( Some variant.variant_name,
                  match variant.fields with Some fields -> list_fields fields | None -> [] ))
              variants))
  | Todo_type | Builtin_type _ -> None

let find_constructors (env : Env.t) ty =
  Option.bind (find_visible_type env ty) (fun (interface, substitution) ->
      unpack_constructors interface substitution)

let find_declared_fields (env : Env.t) (declared : Types.ty) =
  Option.map
    (fun (interface, substitution) ->
      match unpack_constructors ~erase_views:false interface substitution with
      | Some constructors ->
          List.concat_map
            (fun (variant, fields) ->
              List.map (fun (field, field_type) -> ((variant, field), field_type)) fields)
            constructors
      | None -> [])
    (find_type_interface env declared)

let find_storage_element (ty : Types.ty) =
  let ty = Types.erase_views ty in
  match (Types.find_builtin ty, ty) with
  | Some Storage, Types.Named { arguments = [ Types.Type element ]; _ } -> Some element
  | _ -> None

let find_storage_wrapper ?(visible_only = true) (env : Env.t) (ty : Types.ty) =
  let constructors =
    if visible_only then find_constructors env ty
    else
      Option.bind (find_type_interface env ty) (fun (interface, substitution) ->
          unpack_constructors interface substitution)
  in
  match constructors with
  | Some [ (None, [ (field, field_type) ]) ] ->
      Option.map (fun element -> (field, field_type, element)) (find_storage_element field_type)
  | _ -> None

let find_field_type (env : Env.t) ty variant field =
  Option.bind (find_constructors env ty) (fun shape ->
      Option.bind (List.assoc_opt variant shape) (List.assoc_opt field))

let sort_of (ty : Types.ty) : Logic.sort =
  let ty = Types.erase_views ty in
  if is_numeric ty then Int
  else if is_bool ty then Bool
  else
    match (ty, find_float_format ty) with
    | _, Some (exponent, significand) -> Float (exponent, significand)
    | Function function_type, _ -> Function_sort (List.length function_type.inputs)
    | _ -> Type_sort ty

let list_constructors (env : Env.t) (ty : Types.ty) =
  let ty = Types.erase_views ty in
  if Types.equal ty Types.unit then Some [ (Logic.Symbol.Unit, []) ]
  else
    Option.map
      (List.map (fun (variant, fields) ->
           ( make_constructor_symbol ty variant,
             List.map
               (fun (field, field_type) ->
                 (make_selector_symbol ty variant field, sort_of field_type))
               fields )))
      (find_constructors env ty)

let is_equality_identity (ty : Types.ty) =
  is_numeric ty || is_bool ty || Types.is_builtin Character ty || Types.equal ty Types.unit

let make_in_range ty term =
  match Types.list_value_ranges ty with
  | [] -> Logic.Boolean true
  | ranges ->
      Logic.disjunction
        (List.map
           (fun (low, high) ->
             Logic.(less_equal (Integer low) term &&& less_equal term (Integer high)))
           ranges)

let substitute_declared_type (env : Env.t) substitution ty =
  Interface.Impls.normalize env.lookups.interface ~list_bounds:env.bounds
    (Types.substitute substitution ty)

let substitute_type (env : Env.t) substitution ty =
  Types.erase_views (substitute_declared_type env substitution ty)

let find_impl (env : Env.t) (trait : Types.trait_reference) (ty : Types.ty) =
  match
    Interface.Impls.resolve_evidence env.lookups.interface Types.no_substitution ~self_type:ty
      ~trait Bound
  with
  | Impl { impl; substitution } | Derived_for_view { viewed = impl; substitution } ->
      Some (impl, substitution)
  | Bound -> None

let select_field (env : Env.t) ty variant field term =
  match (term, find_constructors env ty) with
  | Logic.Apply (name, arguments), Some shape when name = make_constructor_symbol ty variant -> (
      let fields = Option.value (List.assoc_opt variant shape) ~default:[] in
      match List.find_index (fun (named, _) -> named = field) fields with
      | Some index when index < List.length arguments -> List.nth arguments index
      | _ -> Logic.Apply (make_selector_symbol ty variant field, [ term ]))
  | _ -> Logic.Apply (make_selector_symbol ty variant field, [ term ])

let replace_field (env : Env.t) ty variant field whole new_value =
  match Option.bind (find_constructors env ty) (List.assoc_opt variant) with
  | Some fields ->
      Logic.Apply
        ( make_constructor_symbol ty variant,
          List.map
            (fun (name, _) ->
              if name = field then new_value else select_field env ty variant name whole)
            fields )
  | None -> Env.raise_unsupported Whole_definition (Fields_of ty)

let rec replace_part (env : Env.t) ty whole fields make_part =
  match fields with
  | [] -> Some (make_part ty whole)
  | field :: fields ->
      Option.bind (find_field_type env ty None field) (fun field_type ->
          Option.map
            (replace_field env ty None field whole)
            (replace_part env field_type (select_field env ty None field whole) fields make_part))

let find_sequence_element (env : Env.t) substitution (sequence : Types.ty) =
  match Types.strip_view sequence with
  | Types.Named { arguments = Types.Type element :: _; _ } ->
      substitute_type env substitution element
  | text when Types.is_well_known String text -> Types.make_builtin UInt8
  | _ -> Env.raise_bug "an element of `%s`, which is no sequence" (Types.show sequence)

let find_array_shape (ty : Types.ty) =
  let ty = Types.erase_views ty in
  match (Types.find_builtin ty, ty) with
  | Some Array, Types.Named { arguments = [ Types.Type element; Types.Value count ]; _ } ->
      let count_term =
        match count with
        | Types.Known n -> Some (Logic.Integer n)
        | Types.Value_parameter parameter ->
            Some
              (Logic.Symbol
                 (Logic.Symbol.Generic_value { owner = parameter.owner; name = parameter.name }))
        | Types.Value_variable _ | Types.Value_error _ -> None
      in
      Some (element, count_term)
  | _ -> None

let find_sequence_type_element (ty : Types.ty) =
  let ty = Types.erase_views ty in
  match ty with
  | Types.Named { path; arguments = [ Types.Type element ] } when Path.equal path sequence_path ->
      Some element
  | _ -> None

let rec compute_place_type (env : Env.t) substitution (locals : Mir.local_info array)
    (place : Mir.place) =
  match place.Mir.projections with
  | [] -> (
      match place.Mir.root with
      | Local local -> substitute_type env substitution locals.(local).type_
      | Constant { path; substitution = constant_substitution } ->
          substitute_type env substitution
            (Types.substitute constant_substitution
               (Interface.Definition.read_constant_type env.lookups.interface path))
      | Literal { type_; _ } -> substitute_type env substitution type_)
  | _ -> (
      let base =
        { place with Mir.projections = List.rev (List.tl (List.rev place.Mir.projections)) }
      in
      let base_type = compute_place_type env substitution locals base in
      let find_field_type variant field =
        match find_field_type env base_type variant field with
        | Some field_type -> substitute_type env substitution field_type
        | None -> Env.raise_unsupported Whole_definition (Field field)
      in
      match List.nth place.Mir.projections (List.length place.Mir.projections - 1) with
      | Field field -> find_field_type None field
      | Variant_field { variant; field } -> find_field_type (Some variant) field
      | Element _ -> find_sequence_element env substitution base_type
      | Range _ ->
          if Types.is_well_known String base_type || Types.is_well_known Sequence base_type then
            base_type
          else
            Types.make_named (Well_known.make_path List)
              [ find_sequence_element env substitution base_type ])

let compute_declared_place_type (env : Env.t) substitution (locals : Mir.local_info array)
    (place : Mir.place) =
  match place with
  | { root = Local local; projections = [] } ->
      substitute_declared_type env substitution locals.(local).type_
  | _ -> compute_place_type env substitution locals place

let list_method_type_arguments (trait : Types.trait_reference) ~self_type arguments =
  Types.Type self_type :: (trait.trait_arguments @ arguments)

let make_sequence_length_symbol element =
  Logic.Symbol.Function
    {
      callee = Well_known.make_method_path Sequence_length;
      type_arguments = [ Types.Type element ];
    }

let make_sequence_at_symbol element =
  Logic.Symbol.Function
    { callee = Well_known.make_method_path Index_at; type_arguments = [ Types.Type element ] }

let make_rank_term (ty : Types.ty) term =
  let ty = Types.erase_views ty in
  match sort_of ty with
  | Logic.Int -> term
  | Logic.Bool -> Logic.ite term (Logic.int 1) (Logic.int 0)
  | Logic.Type_sort _ | Logic.Float _ | Logic.Function_sort _ ->
      Logic.Apply (Logic.Symbol.Rank ty, [ term ])

let make_float_equal left right =
  let is_nan value = Logic.Operation (Fp_is_nan, [ value ]) in
  Logic.(Operation (Fp_eq, [ left; right ]) ||| (is_nan left &&& is_nan right))

let make_power_term base exponent = Logic.Apply (Logic.Symbol.Integer_power, [ base; exponent ])
let make_log_term value = Logic.Apply (Logic.Symbol.Integer_log, [ value ])
