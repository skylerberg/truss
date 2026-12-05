let raise_bug format = Compiler_bug.raise_bug ~stage:"Interface" format

let read_declaring_type_trait lookups ~base (trait : Types.trait_reference) name =
  match Properties.find_trait_declaring_type lookups ~base trait name with
  | Some declaring -> declaring
  | None ->
      raise_bug "no trait among `%s` and its requirements declares `%s`" (Types.show_trait trait)
        name

let read_declaring_capability_trait lookups ~base (trait : Types.trait_reference) name =
  match Properties.find_trait_declaring_capability_set lookups ~base trait name with
  | Some declaring -> declaring
  | None ->
      raise_bug "no trait among `%s` and its requirements declares `%s`" (Types.show_trait trait)
        name

let find_head = function Types.Named { path; _ } -> Some path | _ -> None

let list_impls_for_type (lookups : Lookups.t) (type_ : Path.t) package =
  lookups.list_impls_of_type package type_

let list_impls_of_trait_for_type (lookups : Lookups.t) ~trait ~type_ package =
  lookups.list_impls_of_trait_for_type package ~trait ~type_

let list_impls_of_trait (lookups : Lookups.t) ~trait package =
  List.sort_uniq Path.compare (lookups.list_impls_of_trait package trait)

let derived_generics (generics : Types.generic list) (trait_reference : Types.trait_reference) =
  List.map
    (fun (generic : Types.generic) ->
      match generic.kind with
      | Type_generic bounds -> { generic with kind = Type_generic (bounds @ [ trait_reference ]) }
      | Value_generic -> generic)
    generics

type implementation = {
  impl : Types.impl_interface;
  trait : Types.trait_interface;
  substitution : Types.substitution;
}

let find_implementation_of lookups (impl : Types.impl_interface) =
  Option.map
    (fun trait ->
      {
        impl;
        trait;
        substitution =
          Types.make_trait_substitution trait.trait_generics ~self:impl.for_type impl.implements;
      })
    (Definition.find_trait_interface lookups impl.implements.trait)

let find_implementation lookups (impl : Path.t) =
  Option.bind (Definition.find_impl_interface lookups impl) (find_implementation_of lookups)

type implemented_method = {
  implementation : implementation;
  declared : Types.trait_method;
  declaration : Path.t;
}

let find_method_implemented_by (implementation : implementation) ~name =
  Option.map
    (fun (declared : Types.trait_method) ->
      {
        implementation;
        declared;
        declaration =
          Method { owner = implementation.impl.implements.trait; name = declared.method_name };
      })
    (Definition.find_method_of_trait implementation.trait ~name)

let find_implemented_method lookups (path : Path.t) =
  match path with
  | Method { owner = Impl _ as owner; name } ->
      Option.bind (find_implementation lookups owner) (find_method_implemented_by ~name)
  | Top _ | Method _ | Member_constant _ | Default _ | Impl _ | Test _ | Law_proof _ | Unresolved _
    ->
      None

let is_open_value = function
  | Types.Value_variable _ | Value_error _ -> true
  | Types.Known _ | Value_parameter _ -> false

let rec match_type ~variables (substitution : Types.substitution) pattern type_ =
  match (pattern, type_) with
  | Types.Parameter parameter, _ when List.mem parameter variables -> (
      match Types.find_argument parameter substitution with
      | Some (Types.Type bound) ->
          if Types.equal bound type_ || Types.is_open_type type_ then Some substitution
          else if Types.is_open_type bound then
            Some (Types.bind_argument parameter (Types.Type type_) substitution)
          else None
      | Some (Types.Value _) -> None
      | None -> Some (Types.bind_argument parameter (Types.Type type_) substitution))
  | _, argument_type when Types.is_open_type argument_type -> Some substitution
  | Types.Named left, Types.Named right when Path.equal left.path right.path ->
      match_arguments ~variables substitution left.arguments right.arguments
  | _ -> if Types.equal pattern type_ then Some substitution else None

and match_arguments ~variables substitution patterns arguments =
  if List.length patterns <> List.length arguments then None
  else
    List.fold_left2
      (fun substitution pattern argument ->
        match substitution with
        | None -> None
        | Some substitution -> (
            match (pattern, argument) with
            | Types.Type pattern, Types.Type argument ->
                match_type ~variables substitution pattern argument
            | Types.Value (Types.Value_parameter parameter), Types.Value value
              when List.mem parameter variables -> (
                match Types.find_argument parameter substitution with
                | Some (Types.Value bound) -> if bound = value then Some substitution else None
                | _ -> Some (Types.bind_argument parameter (Types.Value value) substitution))
            | Types.Value left, Types.Value right ->
                if left = right || is_open_value right then Some substitution else None
            | _ -> None))
      (Some substitution) patterns arguments

let find_trait_restated_by lookups ~self (restating : Types.trait_reference)
    (restated : Types.restated_method) =
  List.find_opt
    (fun (required : Types.trait_reference) -> Path.equal required.trait restated.declared_by)
    (Properties.list_bound_closure lookups ~self restating)

let is_same_trait (left : Types.trait_reference) (right : Types.trait_reference) =
  Path.equal left.trait right.trait
  && List.equal
       (fun (left : Types.argument) (right : Types.argument) ->
         match (left, right) with
         | Type left, Type right -> Types.equal left right
         | left, right -> left = right)
       left.trait_arguments right.trait_arguments

type added_clauses = {
  restating_method : Path.t;
  substitution : Types.substitution;
  holds_when : Types.condition;
}

let list_added_clauses lookups (path : Path.t) =
  match path with
  | Method { owner = Impl { module_; for_type = head; _ } as owner; name } -> (
      match Definition.find_impl_interface lookups owner with
      | None -> []
      | Some implementing ->
          let adds_to_this_method (trait : Types.trait_interface) reference =
            List.exists
              (fun (restated : Types.restated_method) ->
                restated.restated_name = name
                &&
                match
                  find_trait_restated_by lookups ~self:implementing.for_type reference restated
                with
                | Some declared -> is_same_trait declared implementing.implements
                | None -> false)
              trait.restated
          in
          List.filter_map
            (fun (restating_trait, restating_impl) ->
              match
                ( Definition.find_trait_interface lookups restating_trait,
                  Definition.find_impl_interface lookups restating_impl )
              with
              | Some ({ restated = _ :: _; _ } as trait), Some restating ->
                  Option.bind
                    (match_type
                       ~variables:
                         (List.map
                            (fun (generic : Types.generic) -> generic.generic)
                            restating.impl_generics)
                       Types.no_substitution restating.for_type implementing.for_type)
                    (fun arguments ->
                      let reference =
                        Types.substitute_trait_erased arguments restating.implements
                      in
                      if adds_to_this_method trait reference then
                        Some
                          {
                            restating_method = Method { owner = restating_trait; name };
                            substitution =
                              Types.make_trait_substitution trait.trait_generics
                                ~self:implementing.for_type reference;
                            holds_when =
                              List.concat_map
                                (fun (generic : Types.generic) ->
                                  match generic.kind with
                                  | Type_generic bounds ->
                                      List.map
                                        (fun bound ->
                                          {
                                            Types.subject =
                                              Types.substitute arguments (Parameter generic.generic);
                                            bound = Types.substitute_trait arguments bound;
                                          })
                                        bounds
                                  | Value_generic -> [])
                                restating.impl_generics;
                          }
                      else None)
              | _ -> None)
            (list_impls_for_type lookups head module_.package))
  | Top _ | Method _ | Member_constant _ | Default _ | Impl _ | Test _ | Law_proof _ | Unresolved _
    ->
      []

type solution = Evidence of Types.evidence | Built_in | Accepted of Types.ty
type bounds = Properties.Bounds.t

let list_no_bounds = Properties.Bounds.none

type required_bound = {
  parameter : Types.parameter;
  argument : Types.ty;
  bound : Types.trait_reference;
}

let list_required_bounds_of_parameters (generics : Types.generic list)
    (substitution : Types.substitution) =
  List.concat_map
    (fun (generic : Types.generic) ->
      match (generic.kind, Types.find_argument generic.generic substitution) with
      | Type_generic generic_bounds, Some (Types.Type argument) ->
          List.map
            (fun bound ->
              {
                parameter = generic.generic;
                argument;
                bound = Types.substitute_trait substitution bound;
              })
            generic_bounds
      | _ -> [])
    generics

let list_required_bounds generics substitution =
  List.map
    (fun { argument; bound; _ } -> (argument, bound))
    (list_required_bounds_of_parameters generics substitution)

let list_associated_type_bounds lookups (impl : Types.impl_interface)
    (substitution : Types.substitution) =
  match Definition.find_trait_interface lookups impl.implements.trait with
  | None -> []
  | Some trait ->
      let implements = Types.substitute_trait substitution impl.implements in
      let of_trait =
        Types.make_trait_substitution trait.trait_generics
          ~self:(Types.substitute substitution impl.for_type)
          implements
      in
      List.concat_map
        (fun (associated : Types.associated_type) ->
          match List.assoc_opt associated.associated_name implements.associated with
          | Some chosen ->
              List.map
                (fun bound -> (chosen, Types.substitute_trait of_trait bound))
                associated.associated_bounds
          | None -> [])
        trait.associated_types

let list_impl_bounds lookups (impl : Types.impl_interface) ~(list_bounds : bounds) : bounds =
  Properties.Bounds.override list_bounds
    ~for_:
      (List.filter_map
         (fun (generic : Types.generic) ->
           match generic.kind with Type_generic _ -> Some generic.generic | Value_generic -> None)
         impl.impl_generics)
    (Properties.Bounds.close lookups (Types.list_bounds impl.impl_generics))

let read_trait_signature lookups (implemented : implemented_method) =
  Definition.read_method_signature lookups ~owner:implemented.implementation.impl.implements.trait
    ~name:implemented.declared.method_name

let rename_as_written (declared : Types.signature) (written : Types.signature) =
  let renaming = Types.make_signature_renaming ~declared ~written in
  let renamed = Types.substitute_signature renaming declared in
  {
    renamed with
    generics =
      List.map
        (fun (generic : Types.generic) ->
          match (generic.kind, Types.find_argument generic.generic renaming) with
          | Type_generic _, Some (Type (Parameter written_parameter))
          | Value_generic, Some (Value (Value_parameter written_parameter)) ->
              { generic with generic = written_parameter }
          | (Type_generic _ | Value_generic), _ -> generic)
        renamed.generics;
    capability_parameters =
      List.map
        (fun (parameter : Types.parameter) ->
          Option.value ~default:parameter
            (List.find_opt
               (fun (written_parameter : Types.parameter) ->
                 written_parameter.name = parameter.name)
               written.capability_parameters))
        renamed.capability_parameters;
  }

let find_built_in_solution : Properties.decision -> solution option = function
  | Holds -> Some Built_in
  | Fails -> None
  | Depends_on open_type -> Some (Accepted open_type)

let list_candidate_impls lookups ~head (wanted : Types.trait_reference) =
  let packages =
    List.sort_uniq compare
      (Path.locate_package wanted.trait :: Path.locate_package head
      :: List.filter_map
           (function
             | Types.Type (Types.Named { path; _ }) -> Some (Path.locate_package path) | _ -> None)
           wanted.trait_arguments)
  in
  List.concat_map
    (fun package -> list_impls_of_trait_for_type lookups ~trait:wanted.trait ~type_:head package)
    packages

let list_impl_variables (impl : Types.impl_interface) =
  List.map (fun (generic : Types.generic) -> generic.generic) impl.impl_generics

type placement = By_trait_or_type | By_arguments of int list | Misplaced

let find_placement (impl : Types.impl_interface) ~package =
  let is_in_package path = Path.locate_package path = package in
  let is_type_in_package =
    match impl.for_type with Types.Named { path; _ } -> is_in_package path | _ -> false
  in
  if is_in_package impl.implements.trait || is_type_in_package then By_trait_or_type
  else
    match
      List.filter_map Fun.id
        (List.mapi
           (fun index -> function
             | Types.Type (Types.Named { path; _ }) when is_in_package path -> Some index
             | _ -> None)
           impl.implements.trait_arguments)
    with
    | [] -> Misplaced
    | positions -> By_arguments positions

let admits_reference placement (wanted : Types.trait_reference) =
  match placement with
  | By_trait_or_type -> true
  | Misplaced -> false
  | By_arguments positions ->
      List.exists
        (fun index ->
          match List.nth_opt wanted.trait_arguments index with
          | Some (Types.Type argument) -> not (Types.is_open_type argument)
          | _ -> false)
        positions

type matched_impl = {
  impl_path : Path.t;
  impl : Types.impl_interface;
  substitution : Types.substitution;
}

let list_matching_impls lookups type_ (wanted : Types.trait_reference) =
  List.filter_map
    (fun impl_path ->
      Option.bind (Definition.find_impl_interface lookups impl_path) (fun impl ->
          if
            not
              (admits_reference
                 (find_placement impl ~package:(Path.locate_package impl_path))
                 wanted)
          then None
          else
            let variables = list_impl_variables impl in
            Option.map
              (fun substitution -> { impl_path; impl; substitution })
              (Option.bind (match_type ~variables Types.no_substitution impl.for_type type_)
                 (fun substitution ->
                   match_arguments ~variables substitution impl.implements.trait_arguments
                     wanted.trait_arguments))))
    (Option.fold ~none:[]
       ~some:(fun head -> list_candidate_impls lookups ~head wanted)
       (find_head type_))

let check_recursion_depth ~depth type_ trait =
  if depth > Properties.recursion_limit then
    raise
      (Properties.Recursion_limit
         (Recursion_limit
            { limit = Properties.recursion_limit; recursion = Evidence { type_; trait } }))

let inherits_method (impl : Types.impl_interface) (declared : Types.trait_method) =
  declared.provided && not (List.mem declared.method_name impl.impl_methods)

type method_code =
  | Method_of_impl of { impl : Path.t; substitution : Types.substitution }
  | Declaration_for_view
  | Synthesized_for_tuple of {
      trait : Path.t;
      elements : Types.ty list;
      element_evidences : Types.evidence list;
    }

let locate_method lookups (evidence : Types.evidence) ~name =
  match evidence with
  | Impl { impl; substitution } -> Some (Method_of_impl { impl; substitution })
  | Derived_for_view { viewed; substitution } -> (
      let viewed_impl = Definition.read_impl_interface lookups viewed in
      let trait = Definition.read_trait_interface lookups viewed_impl.implements.trait in
      match Definition.find_method_of_trait trait ~name with
      | Some declared when inherits_method viewed_impl declared -> Some Declaration_for_view
      | Some _ -> Some (Method_of_impl { impl = viewed; substitution })
      | None ->
          raise_bug "`%s` declares no method `%s`" (Path.show viewed_impl.implements.trait) name)
  | Derived_for_tuple { trait = trait_path; elements; element_evidences } -> (
      let trait = Definition.read_trait_interface lookups trait_path in
      match Definition.find_method_of_trait trait ~name with
      | Some declared when declared.provided -> Some Declaration_for_view
      | Some _ -> Some (Synthesized_for_tuple { trait = trait_path; elements; element_evidences })
      | None -> raise_bug "`%s` declares no method `%s`" (Path.show trait_path) name)
  | Bound -> None

type obligation =
  | Provides of Types.trait_method
  | Bounds_associated_type of { name : string; chosen : Types.ty; bound : Types.trait_reference }
  | Requires of Types.trait_reference

let holds_array lookups type_ =
  let visited = Hashtbl.create 8 in
  let rec visit ~enclosing (type_ : Types.ty) =
    match type_ with
    | Named _ when Types.is_builtin Array type_ -> true
    | Named { path; _ } when Hashtbl.mem visited type_ || List.exists (Path.equal path) enclosing ->
        false
    | Named { path; arguments } -> (
        Hashtbl.replace visited type_ ();
        match Definition.find_type_interface lookups path with
        | Some interface ->
            List.exists
              (visit ~enclosing:(path :: enclosing))
              (Types.list_instance_field_types interface arguments)
        | None -> false)
    | Parameter _ | Projection _ -> true
    | Tuple elements -> List.exists (visit ~enclosing) elements
    | Function _ | Never | Integer | Variable _ | Hole | Error _ -> false
  in
  visit ~enclosing:[] type_

type view_by_value = Wrapper of Types.parameter list | Header

let list_held_parameters (interface : Types.type_interface) =
  List.sort_uniq compare
    (List.filter_map
       (function
         | Types.Parameter parameter
           when List.exists
                  (fun (generic : Types.generic) -> generic.generic = parameter)
                  interface.type_generics ->
             Some parameter
         | _ -> None)
       (Types.list_field_types interface))

let classify_view_by_value lookups path =
  match Definition.find_type_interface lookups path with
  | Some { shape = Builtin_type Storage; _ } -> Some Header
  | Some interface when List.exists (Well_known.is View_by_value) interface.derives -> (
      match list_held_parameters interface with [] -> Some Header | held -> Some (Wrapper held))
  | Some _ | None -> None

let rec find_evidence lookups ~(list_bounds : bounds) ?(depth = 0) ?(checks_conditions = true)
    (type_ : Types.ty) (wanted : Types.trait_reference) : solution option =
  let broken_trait =
    match Definition.find_interface lookups wanted.trait with
    | Some (Error_interface report) -> Some report
    | _ -> None
  in
  check_recursion_depth ~depth type_ wanted;
  if Option.is_some broken_trait then
    Option.map (fun report -> Accepted (Types.Error report)) broken_trait
  else
    match decide_property_trait lookups ~list_bounds wanted.trait type_ with
    | Some _ when not checks_conditions -> Some Built_in
    | Some decision -> find_built_in_solution decision
    | None -> (
        match type_ with
        | Types.Error _ | Types.Hole | Types.Variable _ -> Some (Accepted type_)
        | Types.Never | Types.Integer | Types.Function _ -> None
        | Types.Tuple elements ->
            if
              wanted.trait_arguments = []
              && (Well_known.is Equal wanted.trait
                 || Well_known.is Ordered wanted.trait
                 || Well_known.is Hash wanted.trait || Well_known.is Encode wanted.trait)
            then
              let rec collect evidences accepted = function
                | [] -> (
                    match accepted with
                    | Some error_type -> Some (Accepted error_type)
                    | None ->
                        Some
                          (Evidence
                             (Derived_for_tuple
                                {
                                  trait = wanted.trait;
                                  elements;
                                  element_evidences = List.rev evidences;
                                })))
                | element :: rest -> (
                    match
                      find_evidence lookups ~list_bounds ~depth:(depth + 1) ~checks_conditions
                        element wanted
                    with
                    | Some (Evidence evidence) -> collect (evidence :: evidences) accepted rest
                    | Some (Accepted error_type) ->
                        let accepted =
                          match accepted with Some _ -> accepted | None -> Some error_type
                        in
                        collect evidences accepted rest
                    | Some Built_in | None -> None)
              in
              collect [] None elements
            else None
        | Types.Parameter _ | Types.Projection _ ->
            if list_matching_bounds lookups ~list_bounds type_ wanted <> [] then
              Some (Evidence Bound)
            else None
        | Types.Named _ when Types.is_view type_ -> (
            match
              find_evidence lookups ~list_bounds ~depth ~checks_conditions (Types.strip_view type_)
                wanted
            with
            | Some (Evidence (Impl { impl = viewed; substitution }))
              when derives_impl_for_view lookups ~list_bounds ~depth ~checks_conditions ~view:type_
                     viewed substitution ->
                Some (Evidence (Derived_for_view { viewed; substitution }))
            | Some (Evidence Bound)
              when forwards_bound_to_view lookups ~list_bounds ~depth ~checks_conditions ~view:type_
                     wanted ->
                Some (Evidence Bound)
            | Some _ | None -> None)
        | Types.Named _ ->
            List.find_map
              (fun { impl_path; impl; substitution } ->
                let associated =
                  List.map
                    (fun (name, type_) -> (name, Types.substitute substitution type_))
                    impl.implements.associated
                in
                let associated =
                  associated
                  @ List.filter_map
                      (fun (name, _) ->
                        if List.mem_assoc name associated then None
                        else
                          Some
                            ( name,
                              normalize lookups ~list_bounds
                                (Types.Projection
                                   { base = type_; trait = { wanted with associated = [] }; name })
                            ))
                      wanted.associated
                in
                let conditions_hold =
                  (not checks_conditions)
                  || List.for_all
                       (fun (argument, bound) ->
                         Option.is_some
                           (find_evidence lookups ~list_bounds ~depth:(depth + 1) argument bound))
                       (list_required_bounds impl.impl_generics substitution)
                in
                if
                  conditions_hold
                  && has_matching_associated_types lookups ~list_bounds wanted ~base:None associated
                then Some (Evidence (Impl { impl = impl_path; substitution }))
                else None)
              (list_matching_impls lookups type_ wanted))

and list_obligations lookups ~list_bounds (trait : Types.trait_interface)
    (impl : Types.impl_interface) ~self =
  let substitution = Types.make_trait_substitution trait.trait_generics ~self impl.implements in
  let instantiate bound =
    Types.map_trait
      (normalize_in_impl lookups ~list_bounds impl)
      (Types.substitute_trait substitution bound)
  in
  List.map (fun declared -> Provides declared) trait.methods
  @ List.concat_map
      (fun (associated : Types.associated_type) ->
        match List.assoc_opt associated.associated_name impl.implements.associated with
        | None -> []
        | Some chosen ->
            List.map
              (fun bound ->
                Bounds_associated_type
                  { name = associated.associated_name; chosen; bound = instantiate bound })
              associated.associated_bounds)
      trait.associated_types
  @ List.map (fun required -> Requires (instantiate required)) trait.requires

and derives_impl_for_view lookups ~list_bounds ~depth ~checks_conditions ~(view : Types.ty)
    (impl : Path.t) impl_substitution =
  match Definition.find_impl_interface lookups impl with
  | None -> false
  | Some viewed_impl -> (
      match Definition.find_trait_interface lookups viewed_impl.implements.trait with
      | Some trait when not trait.is_capability ->
          let implements type_ bound =
            Option.is_some
              (find_evidence lookups ~list_bounds ~depth:(depth + 1) ~checks_conditions
                 (Types.substitute impl_substitution type_)
                 (Types.substitute_trait impl_substitution bound))
          in
          List.for_all
            (function
              | Provides declared ->
                  inherits_method viewed_impl declared
                  || forwards_to_viewed_method lookups trait viewed_impl declared
              | Bounds_associated_type { chosen; bound; _ } -> implements chosen bound
              | Requires required -> implements view required)
            (list_obligations lookups ~list_bounds trait viewed_impl
               ~self:(Types.make_view viewed_impl.for_type))
      | Some _ | None -> false)

and forwards_bound_to_view lookups ~list_bounds ~depth ~checks_conditions ~(view : Types.ty)
    (bound : Types.trait_reference) =
  match Definition.find_trait_interface lookups bound.trait with
  | Some trait when (not trait.is_capability) && trait.associated_types = [] ->
      let instantiate ~self (declared : Types.trait_method) =
        Types.substitute_signature
          (Types.make_trait_substitution trait.trait_generics ~self bound)
          (Definition.read_method_signature lookups ~owner:bound.trait ~name:declared.method_name)
      in
      let passes (mode : Language.Mode.t) argument parameter =
        mode = Read || Types.equal argument parameter
      in
      List.for_all
        (fun (declared : Types.trait_method) ->
          let of_view = instantiate ~self:view declared
          and of_viewed = instantiate ~self:(Types.strip_view view) declared in
          (match (of_view.receiver, of_viewed.receiver) with
            | Some (mode, argument), Some (_, parameter) -> passes mode argument parameter
            | None, None -> true
            | Some _, None | None, Some _ -> false)
          && List.for_all2
               (fun (argument : Types.parameter_info) (parameter : Types.parameter_info) ->
                 passes parameter.mode argument.type_ parameter.type_)
               of_view.parameters of_viewed.parameters
          && Types.equal
               (Types.extract_result_type of_view.output)
               (Types.extract_result_type of_viewed.output))
        trait.methods
      && List.for_all
           (fun required ->
             Option.is_some
               (find_evidence lookups ~list_bounds ~depth:(depth + 1) ~checks_conditions view
                  (Types.substitute_trait
                     (Types.make_trait_substitution trait.trait_generics ~self:view bound)
                     required)))
           trait.supertraits
  | Some _ | None -> false

and forwards_to_viewed_method lookups (trait : Types.trait_interface)
    (viewed_impl : Types.impl_interface) (declared : Types.trait_method) =
  let declared_signature =
    Definition.read_method_signature lookups ~owner:viewed_impl.implements.trait
      ~name:declared.method_name
  in
  let list_bounds =
    Properties.Bounds.close lookups
      (Types.list_bounds (viewed_impl.impl_generics @ declared_signature.generics))
  in
  let instantiate ~self : Types.signature =
    normalize_signature_in_impl lookups ~list_bounds
      {
        impl = { viewed_impl with for_type = self };
        trait;
        substitution =
          Types.make_trait_substitution trait.trait_generics ~self viewed_impl.implements;
      }
      declared_signature
  in
  let of_view = instantiate ~self:(Types.make_view viewed_impl.for_type)
  and of_viewed = instantiate ~self:viewed_impl.for_type in
  let passes (mode : Language.Mode.t) argument parameter =
    mode = Read || Types.equal argument parameter
  in
  (match (of_view.receiver, of_viewed.receiver) with
    | Some (mode, argument), Some (_, parameter) -> passes mode argument parameter
    | None, None -> true
    | Some _, None | None, Some _ -> false)
  && List.for_all2
       (fun (argument : Types.parameter_info) (parameter : Types.parameter_info) ->
         passes parameter.mode argument.type_ parameter.type_)
       of_view.parameters of_viewed.parameters
  && Types.equal
       (Types.extract_result_type of_view.output)
       (Types.extract_result_type of_viewed.output)

and decide_property_trait lookups ~list_bounds trait type_ =
  let normalize = normalize lookups ~list_bounds in
  if Well_known.is Copyable trait then
    Some (Properties.decide_property lookups ~list_bounds ~normalize Copyable type_)
  else if Well_known.is Plain trait then
    Some (Properties.decide_property lookups ~list_bounds ~normalize Plain type_)
  else if Well_known.is Storable trait then
    Some (Properties.decide_storable lookups ~list_bounds ~normalize type_)
  else if Well_known.is View_by_value trait then
    Some
      (match normalize type_ with
      | Types.Named { path; _ } ->
          if Option.is_some (classify_view_by_value lookups path) then Properties.Holds
          else Properties.Fails
      | (Types.Parameter _ | Types.Projection _) as open_type ->
          if
            List.exists
              (fun (bound : Types.trait_reference) -> Path.equal bound.trait trait)
              (Properties.list_known_bounds lookups ~list_bounds open_type)
          then Properties.Holds
          else Properties.Depends_on open_type
      | Types.Error _ | Types.Hole | Types.Variable _ -> Properties.Depends_on type_
      | Types.Tuple _ | Types.Function _ | Types.Never | Types.Integer -> Properties.Fails)
  else None

and list_matching_bounds lookups ~list_bounds (type_ : Types.ty) (wanted : Types.trait_reference) =
  let arguments_match actual_arguments =
    List.length actual_arguments = List.length wanted.trait_arguments
    && List.for_all2
         (fun wanted actual ->
           match (wanted, actual) with
           | Types.Type wanted, Types.Type actual ->
               Types.is_open_type wanted || Types.is_open_type actual
               || Types.equal (normalize lookups ~list_bounds wanted) actual
           | Types.Value wanted, Types.Value actual ->
               is_open_value wanted || is_open_value actual || wanted = actual
           | _ -> false)
         wanted.trait_arguments actual_arguments
  in
  List.filter
    (fun (bound : Types.trait_reference) ->
      arguments_match bound.trait_arguments
      && has_matching_associated_types lookups ~list_bounds wanted ~base:(Some type_)
           bound.associated)
    (List.filter_map
       (fun (bound : Types.trait_reference) ->
         if Path.equal bound.trait wanted.trait then
           Some
             {
               bound with
               trait_arguments =
                 List.map
                   (Types.map_argument (normalize lookups ~list_bounds))
                   bound.trait_arguments;
             }
         else None)
       (Properties.list_known_bounds lookups ~list_bounds type_))

and has_matching_associated_types lookups ~list_bounds (wanted : Types.trait_reference) ~base fixed
    =
  List.for_all
    (fun (name, wanted_type) ->
      let wanted_type = normalize lookups ~list_bounds wanted_type in
      if Types.is_open_type wanted_type then true
      else
        match List.assoc_opt name fixed with
        | Some defined ->
            Types.is_open_type defined
            || Types.equal (normalize lookups ~list_bounds defined) wanted_type
        | None -> (
            match (base, wanted_type) with
            | Some base, Types.Projection { base = projected; name = projected_name; _ } ->
                Types.equal base projected && projected_name = name
            | _ -> false))
    wanted.associated

and project_associated_type lookups ~list_bounds ?defining type_ (trait : Types.trait_reference)
    name =
  project_declared_type lookups ~list_bounds ?defining type_
    (read_declaring_type_trait lookups ~base:type_ trait name)
    name

and project_declared_type lookups ~list_bounds ?defining type_ (trait : Types.trait_reference) name
    =
  match List.assoc_opt name trait.associated with
  | Some fixed -> Some fixed
  | None -> (
      match find_evidence lookups ~list_bounds ~checks_conditions:false type_ trait with
      | Some
          (Evidence (Impl { impl; substitution } | Derived_for_view { viewed = impl; substitution }))
        -> (
          match Definition.find_impl_interface lookups impl with
          | Some interface ->
              Option.iter (fun defining -> defining := impl :: !defining) defining;
              Option.map (Types.substitute substitution)
                (List.assoc_opt name interface.implements.associated)
          | None -> None)
      | Some (Evidence Bound) -> (
          match
            List.find_map
              (fun (bound : Types.trait_reference) ->
                if Path.equal bound.trait trait.trait then List.assoc_opt name bound.associated
                else None)
              (Properties.list_known_bounds lookups ~list_bounds type_)
          with
          | Some fixed -> Some fixed
          | None -> Some (Types.Projection { base = type_; trait; name }))
      | Some (Built_in | Evidence (Derived_for_tuple _)) -> None
      | Some (Accepted unknown) -> Some unknown
      | None -> None)

and project_capability_set lookups ~list_bounds ?(depth = 0) type_ (trait : Types.trait_reference)
    name =
  let trait = read_declaring_capability_trait lookups ~base:type_ trait name in
  let projection =
    Types.make_capability_set [ Types.Capability_projection { base = type_; trait; name } ]
  in
  if depth > Properties.recursion_limit then
    raise
      (Properties.Recursion_limit
         (Recursion_limit
            {
              limit = Properties.recursion_limit;
              recursion = Capability_set (Capability_projection { base = type_; trait; name });
            }))
  else
    match find_evidence lookups ~list_bounds ~checks_conditions:false type_ trait with
    | Some
        (Evidence (Impl { impl; substitution } | Derived_for_view { viewed = impl; substitution }))
      -> (
        match Definition.find_impl_interface lookups impl with
        | Some interface ->
            normalize_capabilities lookups ~list_bounds ~depth:(depth + 1)
              (Types.substitute_capabilities substitution
                 (Option.value ~default:Types.no_capabilities
                    (List.assoc_opt name interface.capability_sets)))
        | None -> Types.no_capabilities)
    | Some (Evidence Bound) | Some (Accepted (Types.Variable _)) | None -> projection
    | Some (Built_in | Evidence (Derived_for_tuple _) | Accepted _) -> Types.no_capabilities

and normalize_capabilities lookups ~list_bounds ?depth (capabilities : Types.capability_set) =
  let reads_an_impl : Types.capability -> bool = function
    | Capability_projection _ -> true
    | _ -> false
  in
  let is_conditional : Types.capability -> bool = function
    | Capability_unless _ -> true
    | _ -> false
  in
  let capabilities =
    if not (Types.exists_capability reads_an_impl capabilities) then capabilities
    else
      Types.replace_capabilities
        (function
          | Types.Capability_projection { base; trait; name } ->
              Some
                (project_capability_set lookups ~list_bounds ?depth
                   (normalize lookups ~list_bounds base)
                   { trait with associated = [] } name)
          | _ -> None)
        capabilities
  in
  if not (List.exists is_conditional (Types.list_capabilities capabilities)) then capabilities
  else
    Types.make_capability_set
      (List.concat_map
         (fun (capability : Types.capability) ->
           match capability with
           | Capability_unless { capability; unless } -> (
               match decide_condition lookups ~list_bounds ?depth unless with
               | None -> [ capability ]
               | Some [] -> []
               | Some unless -> [ Types.Capability_unless { capability; unless } ])
           | _ -> [ capability ])
         (Types.list_capabilities capabilities))

and decide_condition lookups ~list_bounds ?(depth = 0) (condition : Types.condition) =
  List.fold_left
    (fun decided (bound : Types.bound_condition) ->
      match (decided, decide_bound_condition lookups ~list_bounds ~depth bound) with
      | Some remaining, Some undecided -> Some (remaining @ undecided)
      | _ -> None)
    (Some []) condition
  |> Option.map Types.make_condition

and add_condition_bounds lookups (list_bounds : bounds) (condition : Types.condition) : bounds =
  Properties.Bounds.append list_bounds
    (Properties.Bounds.close lookups (fun parameter ->
         List.filter_map
           (fun (bound : Types.bound_condition) ->
             match bound.subject with
             | Types.Parameter subject when subject = parameter -> Some bound.bound
             | _ -> None)
           condition))

and implies_condition lookups ~list_bounds (premise : Types.condition)
    (conclusion : Types.condition) =
  decide_condition lookups
    ~list_bounds:(add_condition_bounds lookups list_bounds premise)
    conclusion
  = Some []

and decide_bound_condition lookups ~list_bounds ~depth (bound : Types.bound_condition) =
  let subject = normalize lookups ~list_bounds bound.subject in
  let holds () = Option.is_some (find_evidence lookups ~list_bounds ~depth subject bound.bound) in
  match subject with
  | Types.Error _ -> Some []
  | Types.Variable _ | Types.Hole -> Some [ { bound with subject } ]
  | Types.Parameter _ | Types.Projection _ ->
      if holds () then Some [] else Some [ { bound with subject } ]
  | Types.Named _ -> (
      if holds () then Some []
      else
        match
          find_evidence lookups ~list_bounds ~depth ~checks_conditions:false subject bound.bound
        with
        | Some
            (Evidence
               (Impl { impl; substitution } | Derived_for_view { viewed = impl; substitution }))
          -> (
            match Definition.find_impl_interface lookups impl with
            | Some interface ->
                decide_condition lookups ~list_bounds ~depth:(depth + 1)
                  (List.map
                     (fun (argument, required) -> { Types.subject = argument; bound = required })
                     (list_required_bounds interface.impl_generics substitution))
            | None -> None)
        | _ -> None)
  | Types.Tuple elements ->
      if holds () then Some []
      else if
        bound.bound.trait_arguments = []
        && (Well_known.is Equal bound.bound.trait
           || Well_known.is Ordered bound.bound.trait
           || Well_known.is Hash bound.bound.trait
           || Well_known.is Encode bound.bound.trait)
      then
        decide_condition lookups ~list_bounds ~depth:(depth + 1)
          (List.map (fun element -> { Types.subject = element; bound = bound.bound }) elements)
      else None
  | Types.Function _ | Types.Never | Types.Integer -> if holds () then Some [] else None

and normalize lookups ~list_bounds ?defining (type_ : Types.ty) : Types.ty =
  let normalize = normalize lookups ~list_bounds ?defining in
  let project_declared_type = project_declared_type lookups ~list_bounds ?defining in
  Types.map
    ~map_capabilities:(normalize_capabilities lookups ~list_bounds)
    (function
      | Types.Named _ as type_ when Types.is_view type_ ->
          Some (normalize_view lookups ~list_bounds ?defining (normalize (Types.strip_view type_)))
      | Types.Projection { base; trait; name } -> (
          let base = normalize base in
          let trait =
            Types.map_trait normalize (read_declaring_type_trait lookups ~base trait name)
          in
          match base with
          | Types.Hole -> Some (Types.Projection { base; trait; name })
          | Types.Error _ -> Some base
          | Types.Parameter _ | Types.Projection _ -> (
              match project_declared_type base trait name with
              | Some (Types.Projection projection) ->
                  Some
                    (Types.Projection
                       { projection with trait = Types.map_trait normalize projection.trait })
              | Some fixed when not (Types.is_error fixed) -> Some (normalize fixed)
              | _ -> Some (Types.Projection { base; trait; name }))
          | _ -> (
              match project_declared_type base trait name with
              | Some fixed -> Some (normalize fixed)
              | None -> Some (Types.Projection { base; trait; name })))
      | _ -> None)
    type_

and normalize_view lookups ~list_bounds ?defining (viewed : Types.ty) : Types.ty =
  let normalize = normalize lookups ~list_bounds ?defining in
  match viewed with
  | _ when Types.is_view viewed -> viewed
  | Types.Error _ | Types.Hole | Types.Never | Types.Integer | Types.Function _ -> viewed
  | Types.Variable _ -> Types.make_view viewed
  | Types.Parameter _ | Types.Projection _ ->
      if Properties.decide_property lookups ~list_bounds ~normalize Plain viewed = Holds then viewed
      else Types.make_view viewed
  | Types.Tuple elements ->
      Types.Tuple (List.map (normalize_view lookups ~list_bounds ?defining) elements)
  | Types.Named { path; arguments } -> (
      if
        Properties.decide_property lookups ~list_bounds ~normalize Plain viewed = Holds
        && not (holds_array lookups viewed)
      then viewed
      else
        match
          (classify_view_by_value lookups path, Definition.find_type_interface lookups path)
        with
        | Some (Wrapper held), Some interface
          when List.length interface.type_generics = List.length arguments ->
            Types.Named
              {
                path;
                arguments =
                  List.map2
                    (fun (generic : Types.generic) (argument : Types.argument) ->
                      match argument with
                      | Type argument when List.mem generic.generic held ->
                          Types.Type (normalize_view lookups ~list_bounds ?defining argument)
                      | argument -> argument)
                    interface.type_generics arguments;
              }
        | _ -> Types.make_view viewed)

and normalize_in_impl lookups ~list_bounds (impl : Types.impl_interface) type_ =
  Types.map
    ~map_capabilities:(normalize_capabilities_in_impl lookups ~list_bounds impl)
    (function
      | Types.Projection { base; trait = projected; name } when Types.equal base impl.for_type ->
          let projected = read_declaring_type_trait lookups ~base projected name in
          if Path.equal projected.trait impl.implements.trait then
            match List.assoc_opt name impl.implements.associated with
            | Some chosen -> Some chosen
            | None -> Some (Types.Error Catalog.reported_elsewhere)
          else
            project_associated_type lookups
              ~list_bounds:(list_impl_bounds lookups impl ~list_bounds)
              impl.for_type projected name
      | _ -> None)
    type_

and normalize_capabilities_in_impl lookups ~list_bounds (impl : Types.impl_interface) capabilities =
  normalize_capabilities lookups
    ~list_bounds:(list_impl_bounds lookups impl ~list_bounds)
    (Types.replace_capabilities
       (function
         | Types.Capability_projection { base; trait = projected; name }
           when Types.equal base impl.for_type
                && Path.equal (read_declaring_capability_trait lookups ~base projected name).trait
                     impl.implements.trait ->
             Some
               (Option.value ~default:Types.no_capabilities
                  (List.assoc_opt name impl.capability_sets))
         | _ -> None)
       capabilities)

and normalize_signature_in_impl lookups ~list_bounds (implementation : implementation)
    (signature : Types.signature) =
  let signature = Types.substitute_signature implementation.substitution signature in
  let normalized =
    Types.map_signature (normalize_in_impl lookups ~list_bounds implementation.impl) signature
  in
  {
    normalized with
    uses = normalize_capabilities_in_impl lookups ~list_bounds implementation.impl signature.uses;
    specification_only =
      signature.specification_only
      || Option.is_some (Types.find_specification_only_type implementation.impl.for_type);
    capture_free_parameters = Types.list_capture_free_parameters normalized.parameters;
  }

and make_expected_signature lookups ?written (implemented : implemented_method) =
  let implementation = implemented.implementation in
  let declared = read_trait_signature lookups implemented in
  let declared = Option.fold ~none:declared ~some:(rename_as_written declared) written in
  let expected =
    normalize_signature_in_impl lookups
      ~list_bounds:
        (Properties.Bounds.close lookups
           (Types.list_bounds (implementation.impl.impl_generics @ declared.generics)))
      implementation declared
  in
  match written with
  | Some written ->
      {
        (if implementation.trait.is_capability then Types.add_receiver expected written.receiver
         else expected)
        with
        parameters =
          List.map
            (fun (parameter : Types.parameter_info) -> { parameter with has_default = false })
            expected.parameters;
      }
  | None -> expected

and combine_modifies ~(declared : Types.signature option) ~(stated : Types.signature) =
  let is_stated position =
    List.exists (fun (part : Types.modified) -> part.position = position) stated.modifies
  in
  match declared with
  | Some declared ->
      stated.modifies
      @ List.filter (fun (part : Types.modified) -> not (is_stated part.position)) declared.modifies
  | None -> stated.modifies

and read_signature lookups (path : Path.t) =
  let ( let* ) = Option.bind in
  match path with
  | Method { owner = Impl _ as owner; name } ->
      let* impl = Definition.find_impl_interface lookups owner in
      let written = Definition.find_declared_signature lookups path in
      let declared =
        Option.map
          (make_expected_signature lookups ?written)
          (Option.bind (find_implementation_of lookups impl) (find_method_implemented_by ~name))
      in
      let* stated = if Option.is_some written then written else declared in
      let signature =
        Types.add_impl_generics_and_uses ~impl_generics:impl.impl_generics ~impl_uses:impl.impl_uses
          {
            (Option.value declared ~default:stated) with
            uses = stated.uses;
            costs = stated.costs;
            modifies = combine_modifies ~declared ~stated;
          }
      in
      let uses =
        normalize_capabilities_in_impl lookups
          ~list_bounds:(Properties.Bounds.close lookups (Types.list_bounds signature.generics))
          impl signature.uses
      in
      Some
        {
          signature with
          uses;
          costs =
            (match declared with
            | Some declared -> List.sort_uniq compare (signature.costs @ declared.costs)
            | None -> signature.costs);
        }
  | Top _ | Method _ | Member_constant _ | Default _ | Impl _ | Test _ | Law_proof _ | Unresolved _
    ->
      Definition.find_declared_signature lookups path

module Conformance = struct
  let find_implementation_of = find_implementation_of
  let list_impl_bounds = list_impl_bounds
  let normalize_capabilities_in_impl = normalize_capabilities_in_impl
  let normalize_signature_in_impl = normalize_signature_in_impl
  let make_expected_signature = make_expected_signature
  let rename_as_written = rename_as_written
end

let rec resolve_evidence lookups substitution ~self_type ~trait (evidence : Types.evidence) :
    Types.evidence =
  match Types.substitute_evidence substitution evidence with
  | Bound -> (
      let normalize type_ = normalize lookups ~list_bounds:list_no_bounds type_ in
      match
        find_evidence lookups ~list_bounds:list_no_bounds ~checks_conditions:false
          (normalize (Types.substitute substitution self_type))
          (Types.map_trait normalize (Types.substitute_trait substitution trait))
      with
      | Some (Evidence evidence) -> evidence
      | Some (Built_in | Accepted _) | None -> Bound)
  | Derived_for_tuple { trait = tuple_trait; elements; element_evidences } ->
      let normalize type_ = normalize lookups ~list_bounds:list_no_bounds type_ in
      let elements = List.map normalize elements in
      let tuple_trait_reference = Types.make_trait_reference ~arguments:[] tuple_trait in
      let element_evidences =
        List.map2
          (fun element_type element_evidence ->
            resolve_evidence lookups Types.no_substitution ~self_type:element_type
              ~trait:tuple_trait_reference element_evidence)
          elements element_evidences
      in
      Derived_for_tuple { trait = tuple_trait; elements; element_evidences }
  | (Impl _ | Derived_for_view _) as evidence -> evidence

let read_scope (lookups : Lookups.t) (key : Names.key) : Environment.known_bounds Environment.scope
    =
  let scope = lookups.read_scope key in
  match key.path with
  | Method { owner = Impl _; _ } -> (
      match read_signature lookups key.path with
      | None -> scope
      | Some signature ->
          {
            scope with
            bounds =
              List.map
                (fun (parameter, known) ->
                  ( parameter,
                    match
                      List.find_opt
                        (fun (generic : Types.generic) -> generic.generic = parameter)
                        signature.generics
                    with
                    | Some { kind = Type_generic bounds; _ } ->
                        List.concat_map
                          (Properties.list_bound_closure lookups ~self:(Types.Parameter parameter))
                          bounds
                    | Some { kind = Value_generic; _ } | None -> known ))
                scope.bounds;
          })
  | Top _ | Method _ | Member_constant _ | Default _ | Impl _ | Test _ | Law_proof _ | Unresolved _
    ->
      scope

type declaring_clause = Catalog.Inference.declaring_clause =
  | Own_uses
  | Impl_uses
  | Associated_capability_set of { name : string; is_defined : bool; is_named : bool }

type capability_declaration = Catalog.Inference.declaration =
  | Declared_by of declaring_clause
  | Fixed_by_trait of { trait : Types.trait_reference; method_name : string }

let find_self_capability_set (implemented : implemented_method) (declared : Types.signature) =
  let trait = implemented.implementation.trait in
  let trait_path = implemented.implementation.impl.implements.trait in
  List.find_map
    (function
      | Types.Capability_projection { base = Parameter parameter; name; _ }
        when Path.equal parameter.owner trait_path
             && Types.is_self_parameter parameter
             && List.mem name trait.associated_capabilities ->
          Some name
      | _ -> None)
    (Types.list_capabilities declared.uses)

let names_capability_set (impl : Types.impl_interface) name (own : Types.signature) =
  Types.exists_capability
    (function
      | Types.Capability_projection { base; name = named; _ } ->
          Types.equal base impl.for_type && named = name
      | _ -> false)
    own.uses

let find_capability_declaration lookups (path : Path.t) (capability : Types.capability) =
  let ( let* ) = Option.bind in
  match path with
  | Method { owner = Impl _; name } ->
      let* implemented = find_implemented_method lookups path in
      let impl = implemented.implementation.impl in
      if implemented.implementation.trait.is_capability then Some (Declared_by Impl_uses)
      else if
        Types.is_capability_subset
          ~implies:
            (implies_condition lookups
               ~list_bounds:(Properties.Bounds.close lookups (Types.list_bounds impl.impl_generics)))
          (Types.make_capability_set [ capability ])
          (make_expected_signature lookups implemented).uses
      then Some (Declared_by Own_uses)
      else
        Some
          (match
             find_self_capability_set implemented (read_trait_signature lookups implemented)
           with
          | Some set ->
              Declared_by
                (Associated_capability_set
                   {
                     name = set;
                     is_defined = List.mem_assoc set impl.capability_sets;
                     is_named =
                       (match Definition.find_declared_signature lookups path with
                       | Some own -> names_capability_set impl set own
                       | None -> false);
                   })
          | None -> Fixed_by_trait { trait = impl.implements; method_name = name })
  | Top _ | Method _ | Test _ -> Some (Declared_by Own_uses)
  | Member_constant _ | Default _ | Impl _ | Law_proof _ | Unresolved _ ->
      raise_bug "%s declares no capabilities" (Path.show path)

let decide_property property lookups ~list_bounds type_ =
  Properties.decide_property lookups ~list_bounds ~normalize:(normalize lookups ~list_bounds)
    property type_

let has_property property lookups ~list_bounds type_ =
  match decide_property property lookups ~list_bounds type_ with
  | Holds -> true
  | Fails -> false
  | Depends_on open_type ->
      raise_bug "whether `%s` %s depends on the open type `%s`, so it has no bool answer"
        (Types.show type_)
        (Catalog.Interface_description.show_property property)
        (Types.show open_type)

let is_copyable = has_property Copyable
let is_plain = has_property Plain
let is_view = has_property View
let holds_function = has_property Holds_function

let rec holds_function_accepting ?(enclosing = []) lookups (stored : Types.function_type)
    (type_ : Types.ty) =
  match type_ with
  | Function held -> List.map fst held.parameters = List.map fst stored.parameters
  | Named _ when List.exists (Types.equal type_) enclosing -> false
  | Named _ when List.length enclosing > Properties.recursion_limit -> true
  | Named { path; arguments } -> (
      let holds_accepting =
        holds_function_accepting ~enclosing:(type_ :: enclosing) lookups stored
      in
      match Definition.find_type_interface lookups path with
      | Some ({ shape = Record _ | Sum _; _ } as interface) ->
          List.exists holds_accepting (Types.list_instance_field_types interface arguments)
      | Some { shape = Builtin_type _; _ } ->
          List.exists
            (function Types.Type argument -> holds_accepting argument | Types.Value _ -> false)
            arguments
      | Some { shape = Todo_type; _ } -> true
      | None -> false)
  | Parameter _ | Projection _ -> true
  | Tuple elements -> List.exists (holds_function_accepting ~enclosing lookups stored) elements
  | Never | Integer | Variable _ | Hole | Error _ -> false

let holds_function_accepting lookups stored type_ = holds_function_accepting lookups stored type_

let binding_may_alias lookups ~list_bounds (mode : Language.Mode.t) type_ =
  match mode with
  | Mut -> true
  | Read | Own -> is_view lookups ~list_bounds type_ || not (is_plain lookups ~list_bounds type_)

let collect_contents lookups ~list_bounds type_ =
  Properties.collect_contents lookups
    ~normalize:(fun type_ ->
      let defining = ref [] in
      let normalized = normalize lookups ~list_bounds ~defining type_ in
      (normalized, !defining))
    type_
