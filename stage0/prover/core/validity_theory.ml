type formula_evaluator =
  source:Env.source ->
  substitution:Types.substitution ->
  self:(Types.ty * Logic.term) option ->
  locals:(Locals.local * Types.ty * Logic.term) list ->
  result:Logic.term option ->
  binders:(Logic.symbol * Logic.sort * Logic.term) list ->
  Mir.formula ->
  Logic.term * Logic.term list

let max_validity_depth = 32
let type_head = function Types.Named { path; _ } -> Some path | _ -> None

let rec type_size = function
  | Types.Named { arguments; _ } -> arguments_size 1 arguments
  | Projection { base; trait; _ } -> arguments_size (1 + type_size base) trait.trait_arguments
  | Function { inputs; output; _ } ->
      List.fold_left (fun total (_, ty) -> total + type_size ty) (1 + type_size output) inputs
  | Parameter _ | Never | Integer | Variable _ | Hole | Error _ -> 1

and arguments_size initial arguments =
  List.fold_left
    (fun total -> function Types.Type arg -> total + type_size arg | Value _ -> total + 1)
    initial arguments

let is_type_cycle seen ty =
  let head = type_head ty and size = type_size ty in
  List.exists
    (fun ancestor ->
      Types.equal ancestor ty
      || (Option.is_some head && type_head ancestor = head && size >= type_size ancestor))
    seen

let is_private_to_another_module (env : Env.t) ~current path =
  match env.lookups.interface.find_key path with
  | Some key -> env.lookups.is_private key && Some key.module_ <> current
  | None -> false

let names_private_definition (env : Env.t) ~current (clause : Mir.formula) =
  let is_hidden = ref false in
  Mir.iter_formula
    (fun (statement : Mir.statement) ->
      List.iter
        (fun (edge : Mir.Call_edges.edge) ->
          let paths = match edge with Calls path -> [ path ] | Passes { code; _ } -> code in
          if List.exists (is_private_to_another_module env ~current) paths then is_hidden := true)
        (Mir.Call_edges.list_statement_edges env.lookups.interface Types.no_substitution statement))
    clause;
  !is_hidden

let make_valid_term (env : Env.t) (ty : Types.ty) term =
  let ty = Types.erase_views ty in
  if not (Contracts.has_deep_validity env ty) then Logic.Boolean true
  else if Encoding.find_bounds ty <> None then Encoding.make_in_range ty term
  else if Option.is_some (Encoding.find_constructors env ty) then
    Logic.Apply (Logic.Symbol.Valid ty, [ term ])
  else Logic.Boolean true

let rec compute_validity_body (env : Env.t) ~eval_formula ~validating ~includes_invariants
    ~includes_ranges ~deep ~binders (ty : Types.ty) term =
  let ty = Types.erase_views ty in
  let range_part = if includes_ranges then [ Encoding.make_in_range ty term ] else [] in
  let own_invariants, own_assumes =
    match (includes_invariants, Contracts.list_type_clauses env ty) with
    | true, Some (source, { invariants = _ :: _ as invariants; _ }) ->
        let substitution =
          Option.fold ~none:Types.no_substitution ~some:snd (Encoding.find_type_interface env ty)
        in
        let current =
          Option.map
            (fun (key : Resolve.Names.key) -> key.module_)
            (env.lookups.interface.find_key env.current)
        in
        let visible, hidden =
          List.partition
            (fun (req : Mir.requirement) -> not (names_private_definition env ~current req.clause))
            invariants
        in
        let results =
          List.map
            (fun (req : Mir.requirement) ->
              eval_formula ~source ~substitution
                ~self:(Some (ty, term))
                ~locals:[] ~result:None ~binders req.clause)
            visible
        in
        let hidden_part =
          if hidden <> [] then [ Logic.Apply (Logic.Symbol.Hidden_invariants ty, [ term ]) ] else []
        in
        (List.map fst results @ hidden_part, List.concat_map snd results)
    | _ -> ([], [])
  in
  let field_parts, field_assumes =
    match (deep, Encoding.find_constructors env ty) with
    | false, _ | _, None -> ([], [])
    | true, Some variants -> (
        let check_field field_type selected =
          if includes_ranges then
            expand_validity env ~eval_formula ~validating ~includes_invariants:true
              ~includes_ranges:true ~deep:true ~binders field_type selected
          else if
            (not (Contracts.has_deep_validity env field_type))
            || Encoding.find_bounds field_type <> None
          then (Logic.Boolean true, [])
          else
            match selected with
            | Logic.Apply (Logic.Symbol.Constructor _, _) ->
                expand_validity env ~eval_formula ~validating ~includes_invariants:true
                  ~includes_ranges:false ~deep:true ~binders field_type selected
            | _ -> (make_valid_term env field_type selected, [])
        in
        let check_fields variant fields =
          let parts =
            List.map
              (fun (field, field_type) ->
                check_field field_type (Encoding.select_field env ty variant field term))
              fields
          in
          (List.map fst parts, List.concat_map snd parts)
        in
        match variants with
        | [ (variant, fields) ] -> check_fields variant fields
        | _ ->
            let arms =
              List.map
                (fun (variant, fields) ->
                  let field_goals, assumes = check_fields variant fields in
                  let is_variant = Logic.Is (Encoding.make_constructor_symbol ty variant, term) in
                  ( Logic.( ==> ) is_variant (Logic.conjunction field_goals),
                    List.map (Logic.( ==> ) is_variant) assumes ))
                variants
            in
            ([ Logic.conjunction (List.map fst arms) ], List.concat_map snd arms))
  in
  (Logic.conjunction (range_part @ own_invariants @ field_parts), own_assumes @ field_assumes)

and expand_validity (env : Env.t) ~eval_formula ~validating ~includes_invariants ~includes_ranges
    ~deep ~binders (ty : Types.ty) term =
  let ty = Types.erase_views ty in
  match term with
  | Logic.Operation (Ite, [ cond; left; right ]) when not includes_ranges ->
      let expand =
        expand_validity env ~eval_formula ~validating ~includes_invariants ~includes_ranges ~deep
          ~binders ty
      in
      let left_goal, left_assumes = expand left and right_goal, right_assumes = expand right in
      ( Logic.ite cond left_goal right_goal,
        List.map (Logic.( ==> ) cond) left_assumes
        @ List.map (Logic.( ==> ) (Logic.not_ cond)) right_assumes )
  | _ -> (
      if not (Contracts.has_deep_validity env ty) then (Logic.Boolean true, [])
      else if Encoding.find_bounds ty <> None then
        ((if includes_ranges then Encoding.make_in_range ty term else Logic.Boolean true), [])
      else if (not includes_ranges) && Option.is_none (Encoding.find_constructors env ty) then
        (Logic.Boolean true, [])
      else if List.length validating >= max_validity_depth || is_type_cycle validating ty then
        (make_valid_term env ty term, [])
      else
        match term with
        | Logic.Apply (Logic.Symbol.Constructor _, _) ->
            compute_validity_body env ~eval_formula ~validating ~includes_invariants
              ~includes_ranges ~deep ~binders ty term
        | _
          when includes_invariants && includes_ranges && deep
               && Option.is_some (Encoding.find_constructors env ty) ->
            (Logic.Apply (Logic.Symbol.Valid ty, [ term ]), [])
        | _ ->
            compute_validity_body env ~eval_formula ~validating:(ty :: validating)
              ~includes_invariants ~includes_ranges ~deep ~binders ty term)

let axioms_for_valid (env : Env.t) ~eval_formula (ty : Types.ty) : Logic.term list =
  let ty = Types.erase_views ty in
  let symbol = Logic.Symbol.Valid ty in
  let value_symbol = Symbols.make_variable "valid.value" in
  let value_term = Logic.Symbol value_symbol in
  let sort = Encoding.sort_of ty in
  let applied = Logic.Apply (symbol, [ value_term ]) in
  let binders = [ (value_symbol, sort, Logic.Boolean true) ] in
  let own_body, extra_assumes =
    compute_validity_body env ~eval_formula ~validating:[ ty ] ~includes_invariants:true
      ~includes_ranges:true ~deep:false ~binders ty value_term
  in
  let forall_value body =
    match body with
    | Logic.Boolean true -> []
    | body ->
        [ Logic.forall ~trigger:[ applied ] ([ (value_symbol, sort) ], Logic.( ==> ) applied body) ]
  in
  let own_axiom = forall_value own_body in
  let assume_axioms = forall_value (Logic.nest_under_conditions extra_assumes) in
  let is_recursive_field field_type =
    let rec reaches depth seen current =
      let current = Types.erase_views current in
      if is_type_cycle [ ty ] current then true
      else if depth >= max_validity_depth || is_type_cycle seen current then false
      else
        match Encoding.find_constructors env current with
        | Some shape ->
            List.exists
              (fun (_, fields) ->
                List.exists (fun (_, fty) -> reaches (depth + 1) (current :: seen) fty) fields)
              shape
        | None -> false
    in
    reaches 0 [] field_type
  in
  let expand_field ~binders field_type term =
    fst
      (expand_validity env ~eval_formula ~validating:[ ty ] ~includes_invariants:true
         ~includes_ranges:true ~deep:true ~binders field_type term)
  in
  let field_axioms, constructor_axioms =
    match Encoding.find_constructors env ty with
    | None -> ([], [])
    | Some shape ->
        let fields =
          List.concat_map
            (fun (variant, fields) ->
              let guard =
                match shape with
                | [ (None, _) ] -> applied
                | _ ->
                    Logic.(applied &&& Is (Encoding.make_constructor_symbol ty variant, value_term))
              in
              List.filter_map
                (fun (field, field_type) ->
                  if not (Contracts.has_deep_validity env field_type) then None
                  else
                    let selected = Encoding.select_field env ty variant field value_term in
                    match expand_field ~binders field_type selected with
                    | Logic.Boolean true -> None
                    | field_valid ->
                        let trigger =
                          if is_recursive_field field_type then [ field_valid ]
                          else [ applied; selected ]
                        in
                        Some
                          (Logic.forall ~trigger
                             ([ (value_symbol, sort) ], Logic.( ==> ) guard field_valid)))
                fields)
            shape
        in
        let constructors =
          List.filter_map
            (fun (variant, fields) ->
              if List.exists (fun (_, field_type) -> is_recursive_field field_type) fields then None
              else
                let parts =
                  List.mapi
                    (fun index (_, field_type) ->
                      ( field_type,
                        Symbols.make_variable "valid.part" ~numbers:[ index ],
                        Encoding.sort_of field_type ))
                    fields
                in
                let part_binders = List.map (fun (_, sym, part_sort) -> (sym, part_sort)) parts in
                let constructed =
                  Logic.Apply
                    ( Encoding.make_constructor_symbol ty variant,
                      List.map (fun (_, sym, _) -> Logic.Symbol sym) parts )
                in
                let valid_constructed = Logic.Apply (symbol, [ constructed ]) in
                let part_valids =
                  List.map
                    (fun (field_type, sym, _) ->
                      expand_field ~binders:[] field_type (Logic.Symbol sym))
                    parts
                in
                let rhs =
                  Logic.conjunction
                    (Logic.substitute [ (value_symbol, constructed) ] own_body :: part_valids)
                in
                let stmt = Logic.equal valid_constructed rhs in
                if stmt = Logic.Boolean true || Logic.has_quantifier rhs then None
                else Some (Logic.forall ~trigger:[ valid_constructed ] (part_binders, stmt)))
            shape
        in
        (fields, constructors)
  in
  own_axiom @ assume_axioms @ field_axioms @ constructor_axioms

let make_equality (env : Env.t) (symbols : Symbols.t) (ty : Types.ty) left right =
  let ty = Types.erase_views ty in
  if Encoding.is_equality_identity ty then Logic.equal left right
  else if Encoding.find_float_format ty <> None then Encoding.make_float_equal left right
  else
    let equal = Well_known.locate_method Equal_equal in
    let trait : Types.trait_reference =
      { trait = Well_known.make_path equal.owner; trait_arguments = []; associated = [] }
    in
    match Encoding.find_impl env trait ty with
    | Some (((Impl _ : Path.t) as impl), substitution) -> (
        match Contracts.find_method_contract env trait equal.name (Impl { impl; substitution }) with
        | Some contract when contract.is_logic_function ->
            let symbol =
              Logic.Symbol.Function
                {
                  callee = Well_known.make_impl_method_path Equal_equal ~impl;
                  type_arguments = [ Types.Type ty ];
                }
            in
            let sort = Encoding.sort_of ty in
            Symbols.declare symbols (Logic.Function (symbol, [ sort; sort ], Logic.Bool));
            Logic.Apply (symbol, [ left; right ])
        | _ -> Logic.Apply (Logic.Symbol.Equal ty, [ left; right ]))
    | _ -> Logic.Apply (Logic.Symbol.Equal ty, [ left; right ])
