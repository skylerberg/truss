let list_bound_diagnostics lookups ~package ~list_bounds ~at ~definition generics arguments =
  List.concat_map
    (fun (argument, bound) ->
      match Impls.find_evidence lookups ~list_bounds argument bound with
      | None -> [ Catalog.Interface.Bound_unmet { at; definition; arguments; argument; bound } ]
      | Some evidence ->
          List.map
            (fun ((interface : Types.impl_interface), package, capability) ->
              Catalog.Interface.Not_granted
                {
                  at;
                  granted =
                    Implemented_method
                      { implements = interface.implements; for_type = interface.for_type };
                  package;
                  capability;
                })
            (Grants.list_missing_in_impls lookups ~package
               (Grants.list_evidence_uses lookups ~list_bounds evidence)))
    (Impls.list_required_bounds generics (Types.make_substitution generics arguments))

let list_ambiguous_declarations lookups ~base bounds name (kind : Types.associated_kind) =
  let declares (reference : Types.trait_reference) =
    match (Definition.find_trait_interface lookups reference.trait, kind) with
    | Some interface, Associated_type ->
        List.exists
          (fun (associated : Types.associated_type) -> associated.associated_name = name)
          interface.associated_types
    | Some interface, Associated_capability_set -> List.mem name interface.associated_capabilities
    | None, _ -> false
  in
  let declaring =
    List.filter declares (List.concat_map (Properties.list_bound_closure lookups ~self:base) bounds)
  in
  let instances =
    List.fold_left
      (fun instances (reference : Types.trait_reference) ->
        let instance = { reference with associated = [] } in
        if List.mem instance instances then instances else instances @ [ instance ])
      [] declaring
  in
  let find_fixed instance =
    List.find_map
      (fun (reference : Types.trait_reference) ->
        if { reference with associated = [] } = instance then
          List.assoc_opt name reference.associated
        else None)
      declaring
  in
  let is_fixed_to_one_type =
    match List.map find_fixed instances with
    | Some first :: rest -> List.for_all (Option.fold ~none:false ~some:(Types.equal first)) rest
    | None :: _ | [] -> false
  in
  match instances with [] | [ _ ] -> [] | _ when is_fixed_to_one_type -> [] | _ -> instances

let list_application_diagnostics lookups ~package ~list_bounds applications =
  List.concat_map
    (fun (id, (application : Types.application)) ->
      let at : Source.origin = Written id in
      let list_bound_diagnostics = list_bound_diagnostics lookups ~package ~list_bounds ~at in
      match application with
      | Type_application (Named { path; arguments }) ->
          Option.fold ~none:[]
            ~some:(fun (interface : Types.type_interface) ->
              list_bound_diagnostics ~definition:path interface.type_generics arguments)
            (Definition.find_type_interface lookups path)
      | Type_application _ -> []
      | Trait_application { trait; trait_arguments; _ } ->
          Option.fold ~none:[]
            ~some:(fun (interface : Types.trait_interface) ->
              list_bound_diagnostics ~definition:trait interface.trait_generics trait_arguments)
            (Definition.find_trait_interface lookups trait)
      | Associated_application { base; bounds; name; kind } -> (
          match list_ambiguous_declarations lookups ~base bounds name kind with
          | _ :: _ :: _ as traits ->
              [
                Catalog.Interface.Ambiguous_associated { at; base; name; associated = kind; traits };
              ]
          | [] | [ _ ] -> [])
      | Modified_part_application { parameter; root_type; fields = named_fields; is_elements } -> (
          let fields = List.map snd named_fields in
          match Definition.find_field_path_type lookups ~package root_type fields with
          | Ok type_
            when is_elements
                 && not
                      (Types.is_error type_
                      || Option.is_some (Types.find_sequence_element type_)
                      || Types.is_builtin Storage type_) ->
              [ Catalog.Interface.Part_without_elements { at; parameter; fields; type_ } ]
          | Ok _ | Error Broken_type -> []
          | Error (No_fields { type_; prefix }) ->
              [
                Catalog.Interface.Fieldless_part
                  { at; parameter; prefix; fields; type_; has_variants = false };
              ]
          | Error (Variant_fields { type_; prefix }) ->
              [
                Catalog.Interface.Fieldless_part
                  { at; parameter; prefix; fields; type_; has_variants = true };
              ]
          | Error (Hidden_fields type_) -> [ Catalog.Interface.Opaque_part { at; type_ } ]
          | Error (Unknown_field { type_; field }) ->
              let at : Source.origin =
                match List.find_opt (fun (_, text) -> text = field) named_fields with
                | Some (field_id, _) -> Written field_id
                | None -> at
              in
              [ Catalog.Interface.Unknown_part_field { at; type_; field } ]))
    applications

let check_bounds (state : Checking.state) =
  state.diagnostics :=
    list_application_diagnostics state.lookups ~package:state.key.module_.package
      ~list_bounds:(Checking.list_bounds state) state.elaborated.applications
    @ !(state.diagnostics)

let rec list_mentioned_paths = function
  | Types.Named { path; arguments } -> path :: List.concat_map list_argument_paths arguments
  | Types.Function { parameters; return_type; _ } ->
      List.concat_map (fun (_, type_) -> list_mentioned_paths type_) parameters
      @ list_mentioned_paths return_type
  | Types.Tuple elements -> List.concat_map list_mentioned_paths elements
  | Types.Projection { base; _ } -> list_mentioned_paths base
  | _ -> []

and list_argument_paths = function
  | Types.Type type_ -> list_mentioned_paths type_
  | Types.Value _ -> []

let list_trait_paths (trait : Types.trait_reference) =
  trait.trait :: List.concat_map list_argument_paths trait.trait_arguments

let find_visibility (state : Checking.state) (path : Path.t) =
  match path with
  | Top { module_; name } -> (
      match state.elaboration.names.symbols.find_entry module_ name with
      | Some entry -> Some entry.visibility
      | None -> None)
  | _ -> None

let check_private_in_public state ~visibility paths (span : Source.origin) =
  if Names.is_public visibility then
    List.iter
      (fun path ->
        match find_visibility state path with
        | Some (Private | Internal) -> Checking.report state (Private_in_public { at = span; path })
        | _ -> ())
      (List.sort_uniq Path.compare paths)

let check_method_location (state : Checking.state) (head : Syntax.type_head) =
  let owner =
    match state.key.path with
    | Method { owner; _ } | Member_constant { owner; _ } -> Some owner
    | _ -> None
  in
  match owner with
  | Some (Top { module_ = owner_module; name } as owner) -> (
      match state.elaboration.names.symbols.find_entry owner_module name with
      | Some { kind = Type; visibility; _ } ->
          if owner_module.package <> state.key.module_.package then
            Checking.report state
              (Method_outside_package
                 { at = Written head.id; owner; package = owner_module.package })
          else if visibility = Private && owner_module <> state.key.module_ then
            Checking.report state (Method_outside_module { at = Written head.id; owner })
      | _ -> ())
  | _ -> ()

let list_signature_paths (signature : Types.signature) =
  List.concat_map list_mentioned_paths
    (Types.extract_result_type signature.output
    :: List.map (fun (parameter : Types.parameter_info) -> parameter.type_) signature.parameters)
  @ List.concat_map
      (fun (generic : Types.generic) ->
        match generic.kind with
        | Type_generic bounds -> List.concat_map list_trait_paths bounds
        | _ -> [])
      signature.generics

let check_real_implementations (state : Checking.state) (resolved : Resolve.resolved) ~recipient
    (uses : Syntax.capability_reference list) =
  List.iter
    (fun (capability : Syntax.capability_reference) ->
      match capability.kind with
      | Capability_path written -> (
          match resolved.names.(written.path.last.id) with
          | Some (Definition (Capability, path)) -> (
              match Well_known.find_builtin_capability path with
              | Some (Panic | Run_forever) -> ()
              | Some System ->
                  Checking.report state
                    (System_not_provided { at = Written capability.id; recipient })
              | None when Option.is_none (Definition.find_real_implementation state.lookups path) ->
                  Checking.report state
                    (No_real_implementation
                       {
                         at = Written capability.id;
                         written = Names.cover_path written.path;
                         recipient;
                       })
              | None -> ())
          | _ -> ())
      | Self_capabilities _ | Associated_capabilities _ | Generic_capability _ -> ())
    uses

let check_main state resolved (clauses : Syntax.clause list) (signature : Types.signature)
    (span : Source.origin) =
  let list_of_strings =
    match signature.parameters with
    | [
     {
       name = "arguments";
       mode = Read;
       type_ = Named { path = list; arguments = [ Type (Named { path = string; arguments = [] }) ] };
       has_default = false;
     };
    ] ->
        Well_known.is List list && Well_known.is String string
    | _ -> false
  in
  let exit_code =
    match signature.output with
    | Returns (Named { path; arguments = [] }) -> Well_known.is Exit_code path
    | _ -> false
  in
  if not (list_of_strings && exit_code && signature.generics = [] && signature.receiver = None) then
    Checking.report state (Main_signature { at = span });
  check_real_implementations state resolved ~recipient:Catalog.Interface.Main
    (List.concat_map
       (fun (clause : Syntax.clause) ->
         match clause.kind with
         | Uses uses -> List.map (fun (use : Syntax.capability_use) -> use.capability) uses
         | _ -> [])
       clauses)

let check_duplicates state member_kind (names : Syntax.name list) =
  ignore
    (List.fold_left
       (fun seen (name : Syntax.name) ->
         if List.mem name.text seen then
           Checking.report state
             (Duplicate_member { at = Written name.id; member_kind; name = name.text });
         name.text :: seen)
       [] names)

let list_trait_member_names (members : Syntax.trait_member Syntax.node list) =
  let select select =
    List.filter_map (fun (member : _ Syntax.node) -> select member.kind) members
  in
  [
    ( Catalog.Interface.Associated_type_member,
      select (function Syntax.Associated_type (name, _) -> Some name | _ -> None) );
    ( Capability_set_member,
      select (function Syntax.Associated_capability name -> Some name | _ -> None) );
    (Law_member, select (function Syntax.Law law -> Some law.name | _ -> None));
  ]

let list_field_names (fields : Syntax.field list) =
  List.filter_map
    (fun (field : Syntax.field) ->
      match field.kind with Field_declaration { name; _ } -> Some name | Field_error -> None)
    fields

let list_named_field_types (interface : Types.type_interface) =
  let name_fields fields =
    List.map (fun (field : Types.field) -> (field.field_name, field.field_type)) fields
  in
  match interface.shape with
  | Record fields -> name_fields fields
  | Sum variants ->
      List.concat_map
        (fun (variant : Types.variant) -> name_fields (Option.value ~default:[] variant.fields))
        variants
  | Todo_type | Builtin_type _ -> []

let find_view_by_value_failure lookups (interface : Types.type_interface) =
  let parameters =
    List.map (fun (generic : Types.generic) -> generic.generic) interface.type_generics
  in
  let mentions_parameter type_ =
    let mentions = ref false in
    ignore
      (Types.map
         (function
           | Types.Parameter parameter when List.mem parameter parameters ->
               mentions := true;
               None
           | _ -> None)
         type_);
    !mentions
  in
  let is_plain_without_array type_ =
    (not (mentions_parameter type_))
    && Impls.is_plain lookups ~list_bounds:Impls.list_no_bounds type_
    && not (Impls.holds_array lookups type_)
  in
  let rec keeps_layout (type_ : Types.ty) =
    is_plain_without_array type_
    ||
    match type_ with
    | Named { path; arguments } -> (
        match
          (Impls.classify_view_by_value lookups path, Definition.find_type_interface lookups path)
        with
        | Some Header, _ -> true
        | Some (Wrapper held), Some wrapped
          when List.length wrapped.type_generics = List.length arguments ->
            List.for_all2
              (fun (generic : Types.generic) (argument : Types.argument) ->
                match argument with
                | Type argument when List.mem generic.generic held -> keeps_layout argument
                | Type _ | Value _ -> true)
              wrapped.type_generics arguments
        | _ -> false)
    | _ -> false
  in
  let is_held = function
    | Types.Parameter parameter -> List.mem parameter parameters
    | _ -> false
  in
  let fields = list_named_field_types interface in
  let find_field failure select =
    Option.map
      (fun (field, field_type) -> (field, field_type, failure))
      (List.find_opt (fun (_, field_type) -> select field_type) fields)
  in
  match Impls.list_held_parameters interface with
  | [] -> find_field Catalog.Interface.Viewed_by_pointer (fun type_ -> not (keeps_layout type_))
  | _ :: _ when interface.opaque -> find_field Catalog.Interface.Held_by_opaque_type is_held
  | _ :: _ ->
      find_field Catalog.Interface.Not_held_by_wrapper (fun type_ ->
          not (is_held type_ || is_plain_without_array type_))

let find_indirect_wrapper_variant (interface : Types.type_interface) =
  match (Impls.list_held_parameters interface, interface.shape) with
  | _ :: _, Sum variants ->
      Option.map
        (fun (variant : Types.variant) -> variant.variant_name)
        (List.find_opt (fun (variant : Types.variant) -> variant.indirect) variants)
  | _ -> None

let check_derives state (interface : Types.type_interface) (clauses : Syntax.type_clause list)
    resolved =
  let field_types = Types.list_field_types interface in
  let list_derived_bounds trait =
    Properties.Bounds.close state.Checking.lookups
      (Types.list_bounds
         (Impls.derived_generics interface.type_generics
            { Types.trait; trait_arguments = []; associated = [] }))
  in
  let has_derived_impl trait =
    Option.is_some
      (state.lookups.find_key
         (Impl
            {
              module_ = state.key.module_;
              trait = { path = trait; arguments = []; associated = [] };
              for_type = state.key.path;
            }))
  in
  let entries = Definition.list_derives_entries resolved clauses in
  List.iteri
    (fun index (_, (written : Syntax.path_type), trait) ->
      let shown = Names.cover_path written.path in
      let is_repeated =
        List.exists
          (fun (_, _, earlier) -> Path.equal earlier trait)
          (List.filteri (fun earlier _ -> earlier < index) entries)
      in
      if is_repeated then ()
      else if Well_known.is View_by_value trait then
        match find_indirect_wrapper_variant interface with
        | Some variant ->
            Checking.report state
              (View_by_value_indirect_variant { at = Written written.id; variant })
        | None ->
            Option.iter
              (fun (field, field_type, failure) ->
                Checking.report state
                  (View_by_value_field { at = Written written.id; field; field_type; failure }))
              (find_view_by_value_failure state.lookups interface)
      else if Well_known.is Copyable trait || Well_known.is Plain trait then
        begin if not interface.opaque then
          Checking.report state (Derives_inferred { at = Written written.id; written = shown })
        else
          let self : Types.ty =
            Named
              {
                path = state.key.path;
                arguments = Types.list_generic_arguments interface.type_generics;
              }
          in
          let list_bounds = list_derived_bounds trait in
          let holds =
            if Well_known.is Plain trait then Impls.is_plain state.lookups ~list_bounds self
            else Impls.is_copyable state.lookups ~list_bounds self
          in
          if Well_known.is Plain trait && interface.declares_potential then
            Checking.report state (Potential_not_plain { at = Written written.id })
          else if not holds then
            Checking.report state (Field_not_derivable { at = Written written.id; written = shown })
        end
      else if has_derived_impl trait then begin
        let needed =
          match interface.shape with
          | Record fields when Well_known.is Default trait ->
              List.filter_map
                (fun (field : Types.field) ->
                  if field.field_has_default then None else Some field.field_type)
                fields
          | _ -> field_types
        in
        List.iter
          (fun type_ ->
            let wanted : Types.trait_reference = { trait; trait_arguments = []; associated = [] } in
            if
              Option.is_none
                (Impls.find_evidence state.lookups ~list_bounds:(list_derived_bounds trait) type_
                   wanted)
            then
              Checking.report state
                (Field_lacks_impl { at = Written written.id; type_; written = shown }))
          needed
      end)
    entries

let check_trait_cycle (state : Checking.state) (requires : Syntax.path_type list) =
  let is_required_by required =
    List.exists (Path.equal state.key.path)
      (Elaborator.list_trait_closure state.elaboration required)
  in
  match state.elaboration.find_trait_header state.key.path with
  | Some header when List.exists is_required_by header.required -> (
      match requires with
      | first :: _ -> Checking.report state (Trait_cycle { at = Written first.id })
      | [] -> ())
  | _ -> ()

let rec name_declaring_traits lookups (type_ : Types.ty) =
  Types.map
    ~map_capabilities:(name_declaring_capability_traits lookups)
    (function
      | Types.Projection { base; trait; name } ->
          let base = name_declaring_traits lookups base in
          Some
            (Types.Projection
               {
                 base;
                 trait =
                   Option.value ~default:trait
                     (Properties.find_trait_declaring_type lookups ~base trait name);
                 name;
               })
      | _ -> None)
    type_

and name_declaring_capability_traits lookups capabilities =
  Types.replace_capabilities
    (function
      | Types.Capability_projection { base; trait; name } ->
          let base = name_declaring_traits lookups base in
          Some
            (Types.make_capability_set
               [
                 Types.Capability_projection
                   {
                     base;
                     trait =
                       Option.value ~default:trait
                         (Properties.find_trait_declaring_capability_set lookups ~base trait name);
                     name;
                   };
               ])
      | _ -> None)
    (Types.map_conditions
       (Types.map_condition_types (name_declaring_traits lookups) (fun trait ->
            {
              trait with
              trait_arguments =
                List.map
                  (function
                    | Types.Type type_ -> Types.Type (name_declaring_traits lookups type_)
                    | value -> value)
                  trait.trait_arguments;
            }))
       capabilities)

let name_signature_declaring_traits lookups (signature : Types.signature) =
  let signature = Types.map_signature (name_declaring_traits lookups) signature in
  { signature with uses = name_declaring_capability_traits lookups signature.uses }

let check_restated (state : Checking.state) (signature : Syntax.signature) ~has_body
    (written : Types.signature) ~(trait_path : Path.t) (trait : Types.trait_interface) =
  let name = Names.extract_signature_name signature in
  match
    List.find_opt
      (fun (restated : Types.restated_method) -> restated.restated_name = name.text)
      trait.restated
  with
  | None -> ()
  | Some restated ->
      let declared_by = restated.declared_by in
      let original =
        Definition.read_method_signature state.lookups ~owner:restated.declared_by ~name:name.text
      in
      let is_added (clause : Syntax.clause) =
        match clause.kind with Ensures _ | Cost _ -> true | _ -> false
      in
      List.iter
        (fun (clause : Syntax.clause) ->
          match clause.kind with
          | Requires _ ->
              Checking.report state
                (Restated_requires { at = Written clause.id; name = name.text; declared_by })
          | Decreases _ ->
              Checking.report state
                (Restated_decreases { at = Written clause.id; name = name.text; declared_by })
          | Modifies _ ->
              Checking.report state
                (Restated_modifies { at = Written clause.id; name = name.text; declared_by })
          | Ensures _ | Cost _ | Uses _ | Clause_error -> ())
        signature.clauses;
      if Impl_checks.has_default original then
        Checking.report state
          (Restated_default { at = Written name.id; name = name.text; declared_by })
      else if has_body then
        Checking.report state
          (Restated_body { at = Written name.id; name = name.text; declared_by })
      else if not (List.exists is_added signature.clauses) then
        Checking.report state
          (Redeclared_method { at = Written name.id; declared_by; name = name.text })
      else
        let self = Types.Parameter (Types.make_self_parameter trait_path) in
        let substitution =
          match
            List.find_opt
              (fun (bound : Types.trait_reference) -> Path.equal bound.trait restated.declared_by)
              (List.concat_map (Properties.list_bound_closure state.lookups ~self) trait.requires)
          with
          | Some reference ->
              Types.make_trait_substitution
                (Definition.read_trait_interface state.lookups restated.declared_by).trait_generics
                ~self reference
          | None ->
              Compiler_bug.raise_bug ~stage:"Interface"
                "`%s` restates a method of `%s`, which it does not require" (Path.show trait_path)
                (Path.show declared_by)
        in
        let expected =
          name_signature_declaring_traits state.lookups
            (Types.substitute_signature substitution
               (Impls.Conformance.rename_as_written original written))
        and written = name_signature_declaring_traits state.lookups written in
        let implies =
          Impls.implies_condition state.lookups
            ~list_bounds:
              (Properties.Bounds.close state.lookups (Types.list_bounds expected.generics))
        in
        if
          not
            (Impl_checks.signatures_agree
               ~normalize:
                 (Impls.normalize state.lookups
                    ~list_bounds:
                      (Properties.Bounds.close state.lookups (Types.list_bounds expected.generics)))
               expected written
            && Types.is_capability_subset ~implies expected.uses written.uses
            && Types.is_capability_subset ~implies written.uses expected.uses)
        then
          Checking.report state
            (Restated_signature
               { at = Written name.id; name = name.text; declared_by; signature = expected })

let check_defaults_without_body (state : Checking.state) (signature : Syntax.signature) =
  let name = Names.extract_signature_name signature in
  List.iter
    (fun (parameter : Syntax.parameter) ->
      match parameter.kind with
      | Named_parameter { default = Some default; _ } ->
          Checking.report state (Default_without_body { at = Written default.id; name = name.text })
      | Named_parameter { default = None; _ } | Self_parameter _ | Parameter_error -> ())
    signature.parameters

let check_proof_bounds (state : Checking.state) (written : Syntax.type_head)
    (generics : Types.generic list) (impl : Types.impl_interface) =
  if List.length generics = List.length impl.impl_generics then begin
    let renaming =
      Types.make_substitution generics (Types.list_generic_arguments impl.impl_generics)
    in
    let list_impl_bounds =
      Properties.Bounds.close state.lookups (Types.list_bounds impl.impl_generics)
    in
    List.iteri
      (fun index ((proof : Types.generic), (of_impl : Types.generic)) ->
        match proof.kind with
        | Type_generic bounds ->
            List.iter
              (fun (bound : Types.trait_reference) ->
                if
                  Option.is_none
                    (Impls.find_evidence state.lookups ~list_bounds:list_impl_bounds
                       (Types.Parameter of_impl.generic)
                       (Types.substitute_trait renaming bound))
                then
                  let span : Source.origin =
                    match List.nth_opt written.generics index with
                    | Some (generic : Syntax.generic_parameter) -> Written generic.id
                    | None -> Written written.id
                  in
                  Checking.report state
                    (Proof_bound_unmet { at = span; generic = proof.generic.name; bound }))
              bounds
        | Value_generic -> ())
      (List.combine generics impl.impl_generics)
  end

let check (state : Checking.state) =
  let lookups = state.lookups in
  let elaboration = state.elaboration in
  let definition = state.definition in
  let visibility = (elaboration.names.read_declaration state.key).visibility in
  let is_broken part = Names.is_broken elaboration.names state.key part in
  check_bounds state;
  let resolved = elaboration.read_resolved Interface state.key in
  if not (is_broken Header) then
    match (lookups.find_container state.key, definition.kind, state.elaborated.interface) with
    | ( Some container,
        (Function { signature; _ } | Method_declaration signature),
        Function_interface written ) -> (
        let name = Names.extract_signature_name signature in
        match (elaboration.names.read_definition container, lookups.read_interface container) with
        | { kind = Trait _; _ }, Trait_interface trait ->
            let has_body = match definition.kind with Function _ -> true | _ -> false in
            let is_restated =
              List.exists
                (fun (restated : Types.restated_method) -> restated.restated_name = name.text)
                trait.restated
            in
            if not (has_body || is_restated) then check_defaults_without_body state signature;
            check_restated state signature ~has_body written ~trait_path:container.path trait;
            check_private_in_public state ~visibility (list_signature_paths written)
              (Written name.id)
        | { kind = Impl _ | Capability_impl _; _ }, Impl_interface impl ->
            Impl_checks.check_impl_method state name written impl
        | _ -> ())
    | Some _, _, _ -> ()
    | None, Function { signature; _ }, Function_interface elaborated ->
        (match signature.name with
        | Member_name (head, _) -> check_method_location state head
        | Plain_name name ->
            if Path.is_entry_point state.key.path then
              check_main state resolved signature.clauses elaborated (Written name.id));
        let span : Source.origin =
          match signature.name with Plain_name name | Member_name (_, name) -> Written name.id
        in
        check_private_in_public state ~visibility (list_signature_paths elaborated) span
    | None, Law_proof { law; type_; _ }, Law_proof_interface { generics; trait; for_type; _ } -> (
        (match elaboration.find_trait_header trait.trait with
        | Some header when not (List.mem law.text header.laws) ->
            Checking.report state (Unknown_law { at = Written law.id; trait; law = law.text })
        | _ -> ());
        let arity_matches =
          match for_type with
          | Types.Named { path; _ } -> (
              match Names.find_generics elaboration.names path with
              | Some expected -> List.length expected = List.length generics
              | None -> true)
          | _ -> true
        in
        if arity_matches && not (Types.is_error for_type) then
          match Checking.find_evidence state for_type trait with
          | None ->
              Checking.report state (Law_without_impl { at = Written type_.id; for_type; trait })
          | Some (Impls.Evidence (Impl { impl; _ })) ->
              Option.iter
                (check_proof_bounds state type_ generics)
                (Definition.find_impl_interface lookups impl)
          | Some _ -> ())
    | None, Type_definition { name; body; clauses; _ }, Type_interface interface ->
        (match body with
        | Fields fields -> check_duplicates state Field_member (list_field_names fields)
        | Variants variants ->
            check_duplicates state Variant_member
              (List.map (fun (variant : Syntax.variant) -> variant.name) variants);
            List.iter
              (fun (variant : Syntax.variant) ->
                Option.iter
                  (fun fields -> check_duplicates state Field_member (list_field_names fields))
                  variant.fields)
              variants
        | Type_todo -> ());
        check_derives state interface clauses resolved;
        if visibility = Public then
          check_private_in_public state ~visibility
            (List.concat_map list_mentioned_paths (Types.list_field_types interface))
            (Written name.id)
    | None, Trait { name; requires; members; _ }, Trait_interface trait ->
        check_trait_cycle state requires;
        List.iter
          (fun (member_kind, names) -> check_duplicates state member_kind names)
          (list_trait_member_names members);
        check_private_in_public state ~visibility
          (List.concat_map list_trait_paths trait.requires)
          (Written name.id)
    | None, Constant { name = Plain_name name; _ }, Constant_interface constant ->
        check_private_in_public state ~visibility
          (list_mentioned_paths constant.constant_type)
          (Written name.id)
    | None, Impl { trait_; members; _ }, Impl_interface impl ->
        Impl_checks.check_impl state members impl trait_
    | None, Capability_impl { capability; _ }, Impl_interface impl ->
        Impl_checks.check_impl state [] impl capability
    | None, Constant { name = Member_name (head, _); _ }, _ -> check_method_location state head
    | None, Test { uses; _ }, Test_interface _ ->
        check_real_implementations state resolved ~recipient:Catalog.Interface.Test uses
    | None, _, _ -> ()

let list_diagnostics (elaboration : Lookups.elaboration) key =
  let state =
    {
      Checking.lookups = elaboration.interface;
      elaboration;
      key;
      definition = elaboration.names.read_definition key;
      elaborated = elaboration.read_elaborated_interface key;
      diagnostics = ref [];
    }
  in
  (try check state
   with Properties.Recursion_limit diagnostic ->
     state.diagnostics := diagnostic :: !(state.diagnostics));
  List.rev !(state.diagnostics)
