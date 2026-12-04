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
      Logic.add total
        (Logic.ite
           (is_counted (Logic.Integer low) (Logic.Integer high))
           (Logic.Integer (Z.succ (Z.sub high low)))
           (Logic.int 0)))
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
  Logic.subtract
    (if inclusive then Logic.add (Logic.subtract high low) (Logic.int 1)
     else Logic.subtract high low)
    (sum_gaps ty ~is_counted:(fun gap_low gap_high ->
         Logic.(less low gap_low &&& greater high gap_high)))

let offset_value ty ~low offset =
  let unskipped = Logic.add low offset in
  Logic.add unskipped
    (sum_gaps ty ~is_counted:(fun gap_low _ ->
         Logic.(less low gap_low &&& greater_equal unskipped gap_low)))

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

let find_type_interface (environment : State.environment) (ty : Types.ty) =
  match ty with
  | Named { path; arguments } when Types.find_builtin ty = None -> (
      match Interface.Definition.find_interface environment.lookups.interface path with
      | Some (Interface.Environment.Type_interface interface) ->
          Some (interface, Types.make_substitution interface.type_generics arguments)
      | _ -> None)
  | _ -> None

let unpack_constructors ?(erase_views = true) (interface : Types.type_interface) substitution =
  let substitute = if erase_views then Types.substitute_erased else Types.substitute in
  let list_fields (list : Types.field list) =
    List.sort compare
      (List.map
         (fun (field : Types.field) -> (field.field_name, substitute substitution field.field_type))
         list)
  in
  match interface.shape with
  | Record list -> Some [ (None, list_fields list) ]
  | Sum variants ->
      Some
        (List.sort compare
           (List.map
              (fun (variant : Types.variant) ->
                ( Some variant.variant_name,
                  match variant.fields with Some list -> list_fields list | None -> [] ))
              variants))
  | Todo_type | Builtin_type _ -> None

type visible_type = {
  interface : Types.type_interface;
  substitution : Types.substitution;
  constructors : (string option * (string * Types.ty) list) list option Lazy.t;
}

let visible_types : visible_type option Tables.Type_table.t Private_state.key =
  Private_state.make_key (fun () -> Tables.Type_table.create 16)

let find_visible_type_entry (environment : State.environment) (ty : Types.ty) =
  let visible_types = Private_state.read environment.memos visible_types in
  match ty with
  | Named { path; _ } when Types.find_builtin ty = None -> (
      match Tables.Type_table.find_opt visible_types ty with
      | Some visible -> visible
      | None ->
          let visible =
            Option.bind (find_type_interface environment ty) (fun (interface, substitution) ->
                if
                  (not interface.opaque)
                  || Path.locate_package path = Path.locate_package environment.current
                then
                  Some
                    {
                      interface;
                      substitution;
                      constructors = lazy (unpack_constructors interface substitution);
                    }
                else None)
          in
          Tables.Type_table.replace visible_types ty visible;
          visible)
  | _ -> None

let find_visible_type (environment : State.environment) ty =
  Option.map
    (fun visible -> (visible.interface, visible.substitution))
    (find_visible_type_entry environment ty)

let find_constructors (environment : State.environment) ty =
  match Types.erase_views ty with
  | Types.Tuple elements ->
      Some [ (None, List.mapi (fun index element -> (string_of_int index, element)) elements) ]
  | _ ->
      Option.bind (find_visible_type_entry environment ty) (fun visible ->
          Lazy.force visible.constructors)

let find_representation (environment : State.environment) ty =
  match find_constructors environment ty with
  | Some constructors -> Some constructors
  | None ->
      Option.bind (find_type_interface environment ty) (fun (interface, substitution) ->
          unpack_constructors interface substitution)

let is_hidden_from (lookups : Lookups.t) ~(current : Path.t) (ty : Types.ty) =
  match Types.erase_views ty with
  | Named { path; _ } as erased when Types.find_builtin erased = None -> (
      match Interface.Definition.find_interface lookups.interface path with
      | Some (Interface.Environment.Type_interface interface) ->
          interface.opaque && Path.locate_package path <> Path.locate_package current
      | _ -> false)
  | _ -> false

let find_field_type (environment : State.environment) ty variant field =
  Option.bind (find_constructors environment ty) (fun shape ->
      Option.bind (List.assoc_opt variant shape) (List.assoc_opt field))

let find_declared_fields (environment : State.environment) (declared : Types.ty) =
  match declared with
  | Types.Tuple elements ->
      Some (List.mapi (fun index element -> ((None, string_of_int index), element)) elements)
  | _ ->
      Option.map
        (fun (interface, substitution) ->
          match unpack_constructors ~erase_views:false interface substitution with
          | Some constructors ->
              List.concat_map
                (fun (variant, fields) ->
                  List.map (fun (field, field_type) -> ((variant, field), field_type)) fields)
                constructors
          | None -> [])
        (find_type_interface environment declared)

let find_storage_element = function
  | Types.Named { path; arguments = [ Types.Type element ] }
    when Well_known.find_builtin_type path = Some Storage ->
      Some element
  | _ -> None

let find_storage_wrapper ?(visible_only = true) (environment : State.environment) (ty : Types.ty) =
  let constructors =
    if visible_only then find_constructors environment ty else find_representation environment ty
  in
  match constructors with
  | Some [ (None, [ (field, field_type) ]) ] ->
      Option.map (fun element -> (field, field_type, element)) (find_storage_element field_type)
  | _ -> None

let sort_of (ty : Types.ty) : Logic.sort =
  let ty = Types.erase_views ty in
  if is_numeric ty then Int
  else if is_bool ty then Bool
  else
    match (ty, find_float_format ty) with
    | _, Some (exponent, significand) -> Float (exponent, significand)
    | Function function_type, _ -> Function_sort (List.length function_type.parameters)
    | _ -> Type_sort ty

let list_constructors (environment : State.environment) (ty : Types.ty) =
  if Types.equal ty Types.unit then Some [ (Logic.Symbol.Unit, []) ]
  else
    Option.map
      (List.map (fun (variant, fields) ->
           ( make_constructor_symbol ty variant,
             List.map
               (fun (field, field_type) ->
                 (make_selector_symbol ty variant field, sort_of field_type))
               fields )))
      (find_representation environment ty)

let test_variant (environment : State.environment) query ty variant term =
  if Query.is_hidden query ty then
    match find_type_interface environment ty with
    | Some ({ shape = Sum variants; _ }, _) -> (
        match
          List.find_index
            (fun (declared : Types.variant) -> declared.variant_name = variant)
            variants
        with
        | Some index ->
            Logic.equal (Logic.Apply (Logic.Symbol.Discriminant ty, [ term ])) (Logic.int index)
        | None -> Facts.raise_bug "`%s` has no variant `%s`" (Types.show ty) variant)
    | _ -> Facts.raise_bug "a variant test of `%s`, which has no variants" (Types.show ty)
  else Logic.test_constructor (make_constructor_symbol ty (Some variant)) term

let rec is_equality_identity (environment : State.environment) ?(seen = []) (ty : Types.ty) =
  ignore seen;
  is_numeric ty || is_bool ty || Types.is_builtin Character ty || Types.equal ty Types.unit
  ||
  match Types.erase_views ty with
  | Types.Tuple elements -> List.for_all (is_equality_identity environment) elements
  | _ -> false

let make_in_range ty term =
  match Types.list_value_ranges ty with
  | [] -> Logic.Boolean true
  | ranges ->
      Logic.disjunction
        (List.map
           (fun (low, high) ->
             Logic.(less_equal (Integer low) term &&& less_equal term (Integer high)))
           ranges)

let arrive (symbolic_state : State.symbolic_state) prefix ty =
  let value = Facts.declare_fresh symbolic_state prefix (sort_of ty) in
  Facts.assume symbolic_state (make_in_range ty value);
  value

let list_definition_bounds (lookups : Lookups.t) ~(current : Path.t) ~(condition : Types.condition)
    : Interface.Impls.bounds =
  let list_impl_generics path =
    match Interface.Definition.find_impl_interface lookups.interface path with
    | Some interface -> interface.impl_generics
    | None -> []
  in
  let generics =
    match current with
    | Method { owner; _ } -> (
        list_impl_generics owner
        @
        match Interface.Impls.read_signature lookups.interface current with
        | Some signature -> signature.generics
        | None -> [])
    | _ -> (
        match Interface.Impls.read_signature lookups.interface current with
        | Some signature -> signature.generics
        | None -> list_impl_generics current)
  in
  let list_self_bounds (parameter : Types.parameter) =
    match
      if Types.is_self_parameter parameter then
        Interface.Definition.find_trait_interface lookups.interface parameter.owner
      else None
    with
    | Some interface ->
        [
          {
            Types.trait = parameter.owner;
            trait_arguments = Types.list_generic_arguments interface.trait_generics;
            associated = [];
          };
        ]
    | None -> []
  in
  Interface.Impls.add_condition_bounds lookups.interface
    (Interface.Properties.Bounds.close lookups.interface (fun parameter ->
         list_self_bounds parameter @ Types.list_bounds generics parameter))
    condition

let substitute_declared_type (symbolic_state : State.symbolic_state) ty =
  (Interface.Impls.normalize symbolic_state.environment.lookups.interface
     ~list_bounds:symbolic_state.environment.bounds)
    (Types.substitute symbolic_state.substitution ty)

let substitute_type (symbolic_state : State.symbolic_state) ty =
  Types.erase_views (substitute_declared_type symbolic_state ty)

let find_local_type (symbolic_state : State.symbolic_state) local =
  Option.map (substitute_type symbolic_state) (Locals.find_opt local symbolic_state.types)

let find_impl (environment : State.environment) (trait : Types.trait_reference) (ty : Types.ty) =
  match
    Interface.Impls.resolve_evidence environment.lookups.interface Types.no_substitution
      ~self_type:ty ~trait Bound
  with
  | Impl { impl; substitution } | Derived_for_view { viewed = impl; substitution } ->
      Some (impl, substitution)
  | Derived_for_tuple _ | Bound -> None

let select_field (environment : State.environment) ty variant field term =
  match (term, find_constructors environment ty) with
  | Logic.Apply (name, arguments), Some shape when name = make_constructor_symbol ty variant -> (
      let fields = Option.value (List.assoc_opt variant shape) ~default:[] in
      match List.find_index (fun (named, _) -> named = field) fields with
      | Some index when index < List.length arguments -> List.nth arguments index
      | _ -> Logic.Apply (make_selector_symbol ty variant field, [ term ]))
  | _ -> Logic.Apply (make_selector_symbol ty variant field, [ term ])

let replace_field (environment : State.environment) ty variant field whole new_value =
  match Option.bind (find_representation environment ty) (List.assoc_opt variant) with
  | Some fields ->
      Logic.Apply
        ( make_constructor_symbol ty variant,
          List.map
            (fun (name, _) ->
              if name = field then new_value else select_field environment ty variant name whole)
            fields )
  | None -> Facts.raise_bug "a write to the field `%s` of `%s`" field (Types.show ty)

let rec find_part (environment : State.environment) ty term = function
  | [] -> Some (ty, term)
  | field :: fields ->
      Option.bind (find_field_type environment ty None field) (fun field_type ->
          find_part environment field_type (select_field environment ty None field term) fields)

let find_root (symbolic_state : State.symbolic_state) root =
  match (find_local_type symbolic_state root, Locals.find_opt root symbolic_state.locals) with
  | Some ty, Some term -> Some (ty, term)
  | _ -> None

let find_changed_part (symbolic_state : State.symbolic_state) (part : State.changed_part) =
  Option.bind (find_root symbolic_state part.root) (fun (ty, term) ->
      find_part symbolic_state.environment ty term part.fields)

let rec replace_part (environment : State.environment) ty whole fields make_part =
  match fields with
  | [] -> Some (make_part ty whole)
  | field :: fields ->
      Option.bind (find_field_type environment ty None field) (fun field_type ->
          Option.map
            (replace_field environment ty None field whole)
            (replace_part environment field_type
               (select_field environment ty None field whole)
               fields make_part))
