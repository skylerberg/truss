type clauses = {
  callee : Env.source;
  parameters : Mir.parameter list;
  conditional_uses : Mir.conditional_use list;
  requires : Mir.requirement list;
  ensures : Mir.formula list;
  decreases : Mir.formula list;
  costs : Mir.cost list;
  callbacks : (int * Mir.callback) list;
  inherited : bool;
  bindings : Types.substitution;
}

type contract = {
  callee_clauses : clauses;
  trait_clauses : clauses option;
  restated_clauses : clauses list;
  is_logic_function : bool;
  result_kind : [ `Returns | `Lends ];
}

let make_trait_substitution (lookups : Lookups.t) (trait : Types.trait_reference) (ty : Types.ty) =
  Types.make_trait_substitution
    (Interface.Definition.read_trait_interface lookups.interface trait.trait).trait_generics
    ~self:ty trait

let keep_holding (env : Env.t) ~substitution (clauses : clauses) =
  let decide holds_when =
    match Conditions.decide env ~substitution holds_when with
    | Always -> Some []
    | In_run condition -> Some condition
    | Elsewhere (Some _) -> Some holds_when
    | Elsewhere None -> None
  in
  let keep (clause : Mir.formula) =
    Option.map (fun holds_when -> { clause with holds_when }) (decide clause.holds_when)
  in
  {
    clauses with
    requires =
      List.filter_map
        (fun (requirement : Mir.requirement) ->
          Option.map (fun clause -> { requirement with clause }) (keep requirement.clause))
        clauses.requires;
    ensures = List.filter_map keep clauses.ensures;
    decreases = List.filter_map keep clauses.decreases;
    costs =
      List.filter_map
        (fun (cost : Mir.cost) ->
          Option.map (fun holds_when -> { cost with holds_when }) (decide cost.holds_when))
        clauses.costs;
  }

let find_clauses (lookups : Lookups.t) path callee =
  Option.map
    (fun ({ form = contract; _ } : Mir.contract Mir.sourced) ->
      {
        callee;
        parameters = contract.parameters;
        conditional_uses = contract.conditional_uses;
        requires = contract.requires;
        ensures = contract.ensures;
        decreases = contract.decreases;
        costs = contract.costs;
        callbacks = contract.callbacks;
        inherited = false;
        bindings = Types.no_substitution;
      })
    (Mir.read_contract lookups.mir path)

let list_modified_parts (env : Env.t) path position =
  Option.bind (Env.read_signature env path) (fun signature ->
      Types.list_modified_parts signature position)

let find_callee_clauses (env : Env.t) path =
  Option.bind (Env.find_source env.lookups path) (fun (source, _, _) ->
      find_clauses env.lookups path source)

let make_contract ?trait_clauses (env : Env.t) path callee_clauses =
  let signature = Env.read_signature env path in
  let is_logic_function =
    match signature with
    | Some (signature : Types.signature) -> (
        (not
           (Types.exists_capability
              (function
                | Types.Capability_parameter _ -> false
                | Types.Built_in _ | Types.Capability _ | Types.Capability_projection _
                | Types.Capability_variable _ | Types.Capability_error _ ->
                    true
                | Types.Capability_unless _ | Types.Capability_unless_values _ ->
                    Env.raise_bug "a capability's base has a condition")
              (Env.remove_panic signature.uses)))
        && List.for_all
             (fun (info : Types.parameter_info) -> info.mode <> Language.Mode.Mut)
             signature.parameters
        && match signature.receiver with Some (Mut, _) -> false | _ -> true)
    | None -> false
  in
  let result_kind = match signature with Some { output = Lends _; _ } -> `Lends | _ -> `Returns in
  { callee_clauses; trait_clauses; restated_clauses = []; is_logic_function; result_kind }

let select_precondition_clauses (contract : contract) =
  match contract.trait_clauses with
  | Some trait_clauses when contract.callee_clauses.requires = [] -> trait_clauses
  | Some _ | None -> contract.callee_clauses

let list_clause_sets (contract : contract) =
  (contract.callee_clauses :: Option.to_list contract.trait_clauses) @ contract.restated_clauses

let find_inherited_clauses (env : Env.t) (path : Path.t) =
  Option.bind (Interface.Impls.find_implemented_method env.lookups.interface path)
    (fun (implemented : Interface.Impls.implemented_method) ->
      Option.map
        (fun (clauses : clauses) ->
          let method_substitution =
            match (Env.read_signature env path, Env.read_signature env implemented.declaration) with
            | Some impl_sig, Some trait_sig ->
                let impl_generic_count =
                  List.length implemented.implementation.impl.impl_generics
                in
                let impl_method_generics =
                  List.filteri (fun i _ -> i >= impl_generic_count) impl_sig.generics
                in
                let trait_generic_count =
                  List.length implemented.implementation.trait.trait_generics
                in
                let trait_method_generics =
                  List.filteri (fun i _ -> i >= trait_generic_count) trait_sig.generics
                in
                let type_sub =
                  if List.length trait_method_generics = List.length impl_method_generics then
                    Types.make_substitution trait_method_generics
                      (Types.list_generic_arguments impl_method_generics)
                  else Types.no_substitution
                in
                let impl_cap_params = impl_sig.capability_parameters in
                let trait_cap_params = trait_sig.capability_parameters in
                let cap_sub =
                  if List.length trait_cap_params = List.length impl_cap_params then
                    Types.make_capability_substitution trait_cap_params
                      (List.map
                         (fun (p : Types.parameter) ->
                           (p.name, Types.make_capability_set [ Types.Capability_parameter p ]))
                         impl_cap_params)
                  else Types.no_substitution
                in
                Types.combine_substitutions type_sub cap_sub
            | _ -> Types.no_substitution
          in
          let substitution =
            Types.combine_substitutions implemented.implementation.substitution method_substitution
          in
          ({ clauses with inherited = true }, substitution))
        (find_callee_clauses env implemented.declaration))

let find_function_contract (env : Env.t) (path : Path.t) =
  Option.map
    (make_contract ?trait_clauses:(Option.map fst (find_inherited_clauses env path)) env path)
    (find_callee_clauses env path)

let list_added_clauses (env : Env.t) (path : Path.t) =
  List.filter_map
    (fun ({ restating_method; substitution; holds_when } : Interface.Impls.added_clauses) ->
      Option.map
        (fun (clauses : clauses) ->
          ( {
              clauses with
              inherited = true;
              ensures =
                List.map
                  (fun (clause : Mir.formula) ->
                    { clause with holds_when = clause.holds_when @ holds_when })
                  clauses.ensures;
              costs =
                List.map
                  (fun (cost : Mir.cost) -> { cost with holds_when = cost.holds_when @ holds_when })
                  clauses.costs;
            },
            substitution ))
        (find_callee_clauses env restating_method))
    (Interface.Impls.list_added_clauses env.lookups.interface path)

let restates (lookups : Lookups.t) ~self_type (subtrait : Types.trait_reference)
    (trait : Types.trait_reference) ~name =
  List.exists
    (fun (restated : Types.restated_method) ->
      restated.restated_name = name
      &&
      match
        Interface.Impls.find_trait_restated_by lookups.interface ~self:self_type subtrait restated
      with
      | Some declared -> Interface.Impls.is_same_trait declared trait
      | None -> false)
    (Interface.Definition.read_trait_interface lookups.interface subtrait.trait).restated

let list_implemented_traits (lookups : Lookups.t) ~list_bounds (self_type : Types.ty) ~packages
    ~is_wanted =
  match self_type with
  | Types.Named { path; _ } ->
      List.concat_map
        (fun package ->
          List.filter_map
            (fun (implemented, impl) ->
              if not (is_wanted implemented) then None
              else
                let interface = Interface.Definition.read_impl_interface lookups.interface impl in
                let variables =
                  List.map
                    (fun (generic : Types.generic) -> generic.generic)
                    interface.impl_generics
                in
                Option.bind
                  (Interface.Impls.match_type ~variables Types.no_substitution interface.for_type
                     self_type) (fun arguments ->
                    let implemented =
                      Types.substitute_trait_erased arguments interface.implements
                    in
                    Option.map
                      (fun _ -> implemented)
                      (Interface.Impls.find_evidence lookups.interface ~list_bounds self_type
                         implemented)))
            (Interface.Impls.list_impls_for_type lookups.interface path package))
        packages
  | _ ->
      List.filter
        (fun (bound : Types.trait_reference) -> is_wanted bound.trait)
        (Interface.Properties.list_known_bounds lookups.interface ~list_bounds self_type)

let list_restated_clauses (env : Env.t) ~packages ~self_type (trait : Types.trait_reference) name =
  let restates_a_method subtrait =
    match Interface.Definition.find_trait_interface env.lookups.interface subtrait with
    | Some interface -> interface.restated <> []
    | None -> false
  in
  List.filter_map
    (fun (subtrait : Types.trait_reference) ->
      if restates env.lookups ~self_type subtrait trait ~name then
        Option.map
          (fun clauses -> (subtrait, clauses))
          (find_callee_clauses env (Path.Method { owner = subtrait.trait; name }))
      else None)
    (List.sort_uniq compare
       (list_implemented_traits env.lookups ~list_bounds:env.bounds self_type ~packages
          ~is_wanted:restates_a_method))

let find_capability_contract (env : Env.t) (capability : Path.t) name =
  let path = Path.Method { owner = capability; name } in
  Option.map
    (fun callee_clauses ->
      { (make_contract env path callee_clauses) with is_logic_function = false })
    (find_callee_clauses env path)

let find_method_contract (env : Env.t) (trait : Types.trait_reference) name
    (evidence : Types.evidence) =
  let declaration = Path.Method { owner = trait.trait; name } in
  let find_declared_contract path =
    Option.map
      (fun (clauses : clauses) -> make_contract env path { clauses with inherited = true })
      (find_callee_clauses env declaration)
  in
  match evidence with
  | Impl { impl; _ } | Derived_for_view { viewed = impl; _ } -> (
      let path = Path.Method { owner = impl; name } in
      match Env.find_source env.lookups path with
      | Some (_, _, Written _) -> find_function_contract env path
      | Some (_, _, Inherited _) | None -> find_declared_contract path)
  | Bound -> find_declared_contract declaration

let find_promiser (source : Env.source) =
  match source.definition with Method { owner; _ } -> owner | path -> path

let list_impl_packages (env : Env.t) (ty : Types.ty) =
  List.sort_uniq compare
    ((match ty with Types.Named { path; _ } -> [ Path.locate_package path ] | _ -> [])
    @ [ Path.locate_package env.current; Path.standard_package ])

let list_type_clauses (env : Env.t) (ty : Types.ty) =
  match ty with
  | Types.Named { path; _ } when Types.find_builtin ty = None -> (
      let entry =
        match Tables.Path_table.find_opt env.type_clauses path with
        | Some entry -> entry
        | None ->
            let entry =
              Option.map
                (fun (source, _, _) ->
                  ( source,
                    lazy
                      (Option.map
                         (fun ({ form; _ } : Mir.type_clauses Mir.sourced) -> form)
                         (Mir.read_type_clauses env.lookups.mir path)) ))
                (Env.find_source env.lookups path)
            in
            Tables.Path_table.replace env.type_clauses path entry;
            entry
      in
      match entry with
      | Some (source, (lazy (Some clauses))) -> Some (source, clauses)
      | Some (_, (lazy None)) | None -> None)
  | _ -> None

let list_todo_origins (lookups : Lookups.t) (key : Resolve.Names.key) =
  match Mir.find_code (lookups.mir.read_body_part key) with
  | Some code ->
      let origins = ref [] in
      Mir.iter_code
        (fun (statement : Mir.statement) ->
          match statement.kind with Jump Todo -> origins := statement.origin :: !origins | _ -> ())
        code;
      List.rev !origins
  | None -> []

let list_law_proofs (lookups : Lookups.t) package (trait : Types.trait_reference)
    (for_type : Types.ty) =
  List.map
    (fun (law, key, renaming) -> (law, (Env.read_source_at_key lookups key, renaming)))
    (Mir.Call_edges.list_law_proofs
       { interface = lookups.interface; mir = lookups.mir }
       package trait for_type)

let list_impl_holes (lookups : Lookups.t) (key : Resolve.Names.key) =
  List.concat_map
    (fun contained ->
      List.map
        (fun origin -> (contained, Obligation.Node origin))
        (list_todo_origins lookups contained))
    (lookups.list_contained key)

let list_law_holes (lookups : Lookups.t) (impl : Path.t) (trait : Types.trait_reference) for_type
    name =
  match lookups.interface.find_key impl with
  | Some key ->
      list_impl_holes lookups key
      @ List.concat_map
          (fun (law, ((proof : Env.source), _)) ->
            if law = name then
              List.map
                (fun origin -> (proof.key, Obligation.Node origin))
                (list_todo_origins lookups proof.key)
            else [])
          (list_law_proofs lookups (Path.locate_package impl) trait for_type)
  | None -> []

let rec has_invariants_in (env : Env.t) ~seen (ty : Types.ty) =
  let ty = Types.erase_views ty in
  if List.exists (Types.equal ty) seen then false
  else
    let seen = ty :: seen in
    let has_own =
      Option.is_some (Encoding.find_visible_type env ty)
      &&
      match list_type_clauses env ty with
      | Some (_, { invariants = _ :: _; _ }) -> true
      | Some _ | None -> false
    in
    has_own
    ||
    match Encoding.find_array_shape ty with
    | Some (element, _) -> has_invariants_in env ~seen element
    | None -> (
        match Encoding.find_storage_element ty with
        | Some element -> has_invariants_in env ~seen element
        | None -> (
            match Encoding.find_sequence_type_element ty with
            | Some element -> has_invariants_in env ~seen element
            | None -> (
                match Encoding.find_constructors env ty with
                | Some shape ->
                    List.exists
                      (fun (_, fields) ->
                        List.exists
                          (fun (_, field_type) -> has_invariants_in env ~seen field_type)
                          fields)
                      shape
                | None -> false)))

let has_invariants env ty = has_invariants_in env ~seen:[] ty

let has_own_invariants (env : Env.t) (ty : Types.ty) =
  Option.is_some (Encoding.find_visible_type env ty)
  &&
  match list_type_clauses env ty with
  | Some (_, { invariants = _ :: _; _ }) -> true
  | Some _ | None -> false

let rec has_deep_validity_in (env : Env.t) ~seen (ty : Types.ty) =
  let ty = Types.erase_views ty in
  if Encoding.find_bounds ty <> None || has_own_invariants env ty then true
  else if List.exists (Types.equal ty) seen then false
  else
    let seen = ty :: seen in
    match Encoding.find_constructors env ty with
    | Some shape ->
        List.exists
          (fun (_, fields) ->
            List.exists (fun (_, field_type) -> has_deep_validity_in env ~seen field_type) fields)
          shape
    | None -> false

let has_deep_validity env ty = has_deep_validity_in env ~seen:[] ty
