type resolved_method =
  | Type_method of Path.t
  | List_method of Path.t
  | Trait_method of Types.trait_reference * Types.trait_method

let make_method_owner state type_ : Catalog.Inference.method_owner =
  Type_owner
    {
      type_ = State.normalize_known state type_;
      list =
        Option.map (State.normalize_known state)
          (Types.find_list_of_array (State.normalize state type_));
    }

let rec check_name (state : State.state) (env : State.env) (value : Syntax.expression)
    ({ name; target; type_arguments } : Resolve.head) =
  let text = name.text in
  match target with
  | Local id -> (
      state.locals_read <- id :: state.locals_read;
      state.tables.resolutions.(value.id) <- Some (Local_value id);
      match Hashtbl.find_opt state.locals id with
      | Some local -> local.type_
      | None -> State.raise_bug "the local `%s` has no type" text)
  | Law_parameter index -> (
      match List.nth_opt state.law_parameters index with
      | Some (_, type_) -> type_
      | None -> State.raise_bug "the law has no parameter `%s`" text)
  | Value_parameter parameter ->
      state.tables.resolutions.(value.id) <- Some (Value_parameter parameter);
      Types.make_builtin UInt64
  | Type_parameter _ | Capability_parameter _ ->
      State.make_error_type state (Type_parameter_as_value { at = Written value.id; name = text })
  | Definition (Theorem, _) ->
      State.make_error_type state (Theorem_as_value { at = Written value.id; name = text })
  | Definition (Function, path) -> (
      match Instantiation.find_function_signature state.signatures state.lookups path with
      | Some signature -> (
          let instance =
            Instantiation.instantiate state ~written:value.id ~declared_on:path signature
          in
          match
            match type_arguments with
            | Some items -> check_explicit_type_arguments state value instance items
            | None -> Ok ()
          with
          | Error error -> error
          | Ok () ->
              state.tables.resolutions.(value.id) <-
                Some (Global { path; instantiation = instance.instantiation });
              check_function_value state value instance)
      | None -> State.raise_bug "`%s` has no signature" (Path.show path))
  | Definition (Constant, path) ->
      state.tables.resolutions.(value.id) <-
        Some (Global { path; instantiation = Types.no_instantiation });
      Interface.Definition.read_constant_type state.lookups.interface path
  | Definition (Type, path) ->
      if Well_known.find_builtin_type path = Some Unit then begin
        state.tables.resolutions.(value.id) <-
          Some (Variant_value { type_ = Types.unit; variant = Language.Builtin_type.show Unit });
        Types.unit
      end
      else State.make_error_type state (Type_as_value { at = Written value.id; name = text })
  | Definition ((Trait | Capability), _) ->
      State.make_error_type state (Trait_as_value { at = Written value.id; name = text })
  | Variant (type_path, variant) ->
      check_variant_value state value type_path variant
        ~arguments:(Instantiation.instantiate_type state ~written:value.id type_path)
  | Field field -> (
      match env.self with
      | Some (Types.Named { path = self_path; arguments }) -> (
          match Members.find_fields state.lookups self_path arguments with
          | Some fields -> (
              match
                List.find_opt (fun (written : Types.field) -> written.field_name = field) fields
              with
              | Some written -> written.field_type
              | None -> State.raise_bug "the field `%s` is not in its record" field)
          | None -> State.raise_bug "the field `%s` is not in a record" field)
      | _ -> State.raise_bug "the field `%s` is named outside its type" field)
  | Result_value -> (
      state.tables.resolutions.(value.id) <- Some Specification_value;
      match env.output with
      | Some output -> Types.extract_result_type output
      | None -> State.raise_bug "`result` is named where nothing is returned")
  | Old | Identical | Final | Specification_function _ ->
      state.tables.resolutions.(value.id) <- Some Specification_value;
      State.make_error_type state
        (Specification_function_as_value { at = Written value.id; name = text })
  | Visited -> (
      state.tables.resolutions.(value.id) <- Some Specification_value;
      match env.loop_element with
      | Some element ->
          Types.Named { path = Well_known.make_path Sequence; arguments = [ Types.Type element ] }
      | None -> State.raise_bug "`visited` is named outside a loop's clauses")
  | Binding | Module _ -> State.raise_bug "the name `%s` is not resolved" text

and check_variant_value state (value : Syntax.expression) type_path variant ~arguments =
  let type_ = Types.Named { path = type_path; arguments } in
  state.tables.resolutions.(value.id) <- Some (Variant_value { type_; variant });
  match Members.find_variants state.lookups type_path arguments with
  | Some variants -> (
      match
        List.find_opt (fun (written : Types.variant) -> written.variant_name = variant) variants
      with
      | Some { fields = None; _ } -> type_
      | Some { fields = Some [ field ]; _ } ->
          Solver.flatten state
            (Bound { at = Written value.id; of_type = None })
            (Types.Function
               {
                 inputs = [ (Language.Mode.Own, field.field_type) ];
                 output = type_;
                 uses = Types.no_capabilities;
                 costs =
                   [
                     {
                       amortized = false;
                       expected = false;
                       resource = Metric Time;
                       bound = Order_of;
                     };
                   ];
                 modifies = [];
                 may_modify_captures = false;
               })
      | Some { fields = Some fields; _ } ->
          State.make_error_type state
            (Variant_with_fields_as_function
               {
                 at = Written value.id;
                 variant;
                 fields = List.map (fun (field : Types.field) -> field.field_name) fields;
               })
      | None ->
          State.make_error_type state (Unknown_variant { at = Written value.id; type_; variant }))
  | None -> State.make_error_type state (No_variants { at = Written value.id; type_ })

and check_field state (value : Syntax.expression) base_type (member : Syntax.name) =
  let report_unknown () =
    State.make_error_type state
      (Unknown_field
         { at = Written member.id; base = State.make_shown state base_type; name = member.text })
  in
  let base_type = Types.strip_view base_type in
  match base_type with
  | Types.Named { path; arguments } -> (
      match Members.find_fields state.lookups path arguments with
      | Some fields -> (
          match
            List.find_opt (fun (written : Types.field) -> written.field_name = member.text) fields
          with
          | Some written -> (
              match Members.find_hidden_field_boundary state path with
              | Some boundary ->
                  State.make_error_type state
                    (Opaque_field_read
                       {
                         at = Written member.id;
                         type_ = State.normalize_known state base_type;
                         boundary;
                       })
              | None ->
                  state.tables.resolutions.(value.id) <-
                    Some (Field_access { type_ = base_type; field = member.text });
                  Solver.flatten state
                    (Bound { at = Written member.id; of_type = None })
                    written.field_type)
          | None ->
              if Members.has_visible_method state path member.text then begin
                State.make_error_type state
                  (Method_as_field { at = Written member.id; name = member.text })
              end
              else report_unknown ())
      | None ->
          if Members.has_visible_method state path member.text then
            State.make_error_type state
              (Method_as_field { at = Written member.id; name = member.text })
          else report_unknown ())
  | _ -> report_unknown ()

and check_function_value state (value : Syntax.expression) (instance : Instantiation.instance) =
  match Types.make_function_type instance.signature with
  | Some function_type -> instance.flatten (Types.Function function_type)
  | None -> State.make_error_type state (Lending_function_value { at = Written value.id })

and check_static_member state (value : Syntax.expression) type_ (member : Syntax.name) =
  let report_no_member list =
    State.make_error_type state
      (No_member
         {
           at = Written member.id;
           type_ = State.normalize_known state type_;
           name = member.text;
           list;
         })
  in
  match type_ with
  | Types.Named { path; arguments } when member.case = Upper ->
      check_variant_value state value path member.text ~arguments
  | Types.Named _ | Types.Parameter _ | Types.Projection _ -> (
      let constant =
        match type_ with
        | Types.Named { path; _ } ->
            Members.lookup_member state (Member_constant { owner = path; name = member.text })
        | _ -> Absent
      in
      match (constant, resolve_method state type_ member.text) with
      | Visible constant, _ ->
          state.tables.resolutions.(value.id) <-
            Some (Global { path = constant; instantiation = Types.no_instantiation });
          Interface.Definition.read_constant_type state.lookups.interface constant
      | _, Error traits ->
          State.make_error_type state
            (Ambiguous_static_method
               {
                 at = Written member.id;
                 type_ = State.normalize_known state type_;
                 name = member.text;
                 traits;
               })
      | _, Ok (Names.Visible (Type_method method_path)) -> (
          match
            Instantiation.find_function_signature state.signatures state.lookups method_path
          with
          | Some signature ->
              let instance =
                Instantiation.instantiate state ~written:value.id ~declared_on:method_path signature
              in
              (match instance.signature.receiver with
              | Some (_, receiver) -> ignore (State.unify state receiver type_)
              | None -> ());
              state.tables.resolutions.(value.id) <-
                Some (Global { path = method_path; instantiation = instance.instantiation });
              check_function_value state value instance
          | None -> State.raise_bug "the method `%s` has no signature" (Path.show method_path))
      | _, Ok (Visible (Trait_method (trait, method_))) ->
          check_trait_method_value state value ~self_type:type_ trait method_
      | _, Ok (Visible (List_method (Method { owner = Top { name; _ }; _ }))) ->
          report_no_member (Some name)
      | _, Ok (Visible (List_method _)) -> report_no_member None
      | Hidden hidden, _ | _, Ok (Hidden hidden) ->
          Members.make_hidden_error state (Written member.id) hidden
      | Absent, Ok Absent -> report_no_member None)
  | Types.Error _ | Types.Hole -> type_
  | _ -> report_no_member None

and check_trait_value_in_full state (value : Syntax.expression) trait ~trait_arguments
    (member : Syntax.name) =
  let fresh = Instantiation.make_fresh_trait_reference state trait in
  let reference =
    match trait_arguments with
    | Some trait_arguments -> { fresh with trait_arguments }
    | None -> fresh
  in
  match Interface.Definition.find_trait_method state.lookups.interface trait ~name:member.text with
  | None ->
      State.make_error_type state
        (No_method { at = Written member.id; owner = Path_owner trait; name = member.text })
  | Some method_ ->
      check_trait_method_value state value
        ~self_type:(Unify.make_fresh_type state.unifier)
        reference method_

and check_trait_method_value state (value : Syntax.expression) ~self_type trait method_ =
  let instance, trait_method =
    instantiate_trait_method state ~written:value.id ~self_type trait method_
  in
  Solver.require state (Method_call (Written value.id)) self_type trait;
  state.tables.resolutions.(value.id) <- Some (Trait_method_value trait_method);
  check_function_value state value instance

and check_explicit_type_arguments ?(head = 0) state (value : Syntax.expression) instance items :
    (unit, Types.ty) result =
  if items = [] then Ok ()
  else
    match Instantiation.check_written_arguments state items with
    | Error error -> Error error
    | Ok written -> (
        let own = List.drop head instance.instantiation.type_arguments in
        if List.length written <> List.length own then
          Error
            (State.make_error_type state
               (Type_argument_count
                  { at = Written value.id; expected = List.length own; given = List.length written }))
        else
          let errors =
            List.concat
              (List.map2
                 (fun written own ->
                   match (written, own) with
                   | Types.Type written, Types.Type own ->
                       ignore (State.unify state written own);
                       []
                   | Types.Value written, Types.Value own ->
                       ignore (Unify.unify_value state.unifier written own);
                       []
                   | Types.Type (Types.Error _ as reported), Types.Value _ -> [ reported ]
                   | Types.Type _, Types.Value _ ->
                       [
                         State.make_error_type state
                           (Type_for_value_argument { at = Written value.id });
                       ]
                   | Types.Value _, Types.Type _ ->
                       [
                         State.make_error_type state
                           (Value_for_type_argument { at = Written value.id });
                       ])
                 written own)
          in
          match errors with [] -> Ok () | error :: _ -> Error error)

and finish_call (state : State.state) env (value : Syntax.expression) path callee
    (instance : Instantiation.instance) arguments left_out =
  let result = Types.extract_result_type instance.signature.output in
  State.elaborate state value.id
    (Call
       {
         callee;
         arguments;
         omitted_defaults = left_out;
         callee_result = result;
         is_lending = Types.is_lending instance.signature.output;
       });
  Option.value (reject_specification_call state env value path instance.signature) ~default:result

and reject_specification_call state (env : State.env) (value : Syntax.expression) (path : Path.t)
    (signature : Types.signature) =
  if (not signature.specification_only) || env.specification then None
  else
    let specification_type =
      List.find_map Types.find_specification_only_type
        (Types.extract_result_type signature.output
        :: List.map (fun (parameter : Types.parameter_info) -> parameter.type_) signature.parameters
        )
    in
    Some
      (Types.Error
         (State.report_specification_only state
            (Specification_call_in_code
               {
                 at = Written value.id;
                 callee = path;
                 call =
                   (match
                      ( Interface.Definition.find_interface state.lookups.interface path,
                        specification_type )
                    with
                   | Some (Theorem_interface _), _ -> Theorem_call
                   | _, Some specification_type -> Mentions specification_type
                   | _, None -> Specification_function_call);
               })))

and list_implemented_trait_lookups ?checks_conditions (state : State.state) self_type name =
  List.filter_map
    (fun (lookup : Path.t Names.lookup) ->
      match lookup with
      | Visible trait | Hidden (trait, _) ->
          let reference = Instantiation.make_fresh_trait_reference state trait in
          if Option.is_some (State.find_evidence ?checks_conditions state self_type reference) then
            Some (Names.map_visible (fun _ -> reference) lookup)
          else None
      | Absent -> None)
    (Names.list_declaring_trait_lookups state.lookups.names
       ~visible_packages:(Lazy.force state.visible_packages)
       ~from:state.key.module_ name)

and lookup_trait_method (state : State.state) name (candidate : Types.trait_reference Names.lookup)
    : (Types.trait_reference * Types.trait_method) Names.lookup =
  match candidate with
  | Visible trait -> (
      match Interface.Definition.find_trait_method state.lookups.interface trait.trait ~name with
      | Some method_ -> Visible (trait, method_)
      | None -> Absent)
  | Hidden (trait, visibility) -> (
      match Interface.Definition.find_trait_method state.lookups.interface trait ~name with
      | Some _ -> Hidden (Method { owner = trait; name }, visibility)
      | None -> Absent)
  | Absent -> Absent

and find_method_of_an_unmet_impl state receiver_type name =
  match
    List.filter_map
      (function Names.Visible candidate -> Some candidate | Hidden _ | Absent -> None)
      (List.map (lookup_trait_method state name)
         (list_implemented_trait_lookups ~checks_conditions:false state receiver_type name))
  with
  | [ candidate ] -> Some candidate
  | _ -> None

and list_trait_candidates (state : State.state) self_type name =
  let list_bound_candidates bounds =
    List.map (fun bound -> Names.Visible bound) (merge_bounds_by_trait state bounds)
  in
  match (self_type, list_meeting_closures state self_type) with
  | (Types.Parameter _ | Types.Projection _), _ ->
      list_bound_candidates
        (Interface.Properties.list_known_bounds state.lookups.interface
           ~list_bounds:(State.lookup_bounds state) self_type)
  | _, (_ :: _ as closures) -> list_bound_candidates (List.concat_map snd closures)
  | _, [] -> list_implemented_trait_lookups state self_type name

and list_meeting_closures (state : State.state) receiver_type =
  match State.find_domain state receiver_type with
  | Some domain ->
      Solver.list_sealed_closures state receiver_type
        ~includes:(List.exists (fun member -> List.mem member domain))
  | None -> []

and find_sealed_provider state receiver_type (trait : Types.trait_reference) =
  List.find_map
    (fun (sealed, closure) ->
      if
        List.exists
          (fun (bound : Types.trait_reference) -> Path.equal bound.trait trait.trait)
          closure
      then Some sealed
      else None)
    (list_meeting_closures state receiver_type)

and has_sealed_method state receiver_type name =
  Option.is_some (State.find_domain state receiver_type)
  &&
  match resolve_method state receiver_type name with
  | Ok (Visible _) -> true
  | Ok (Hidden _ | Absent) | Error _ -> false

and merge_bounds_by_trait state = function
  | [] -> []
  | (bound : Types.trait_reference) :: rest ->
      let same_trait, other_traits =
        List.partition
          (fun (other : Types.trait_reference) -> Path.equal other.trait bound.trait)
          rest
      in
      (if
         List.for_all
           (fun (other : Types.trait_reference) -> other.trait_arguments = bound.trait_arguments)
           same_trait
       then bound
       else Instantiation.make_fresh_trait_reference state bound.trait)
      :: merge_bounds_by_trait state other_traits

and resolve_method ?(dot = false) state self_type name :
    (resolved_method Names.lookup, Types.trait_reference list) Result.t =
  let inherent =
    match self_type with
    | Types.Named { path; _ } ->
        Names.map_visible
          (fun method_path -> Type_method method_path)
          (Members.lookup_method state path name)
    | _ -> Absent
  in
  let trait_lookups =
    List.map (lookup_trait_method state name) (list_trait_candidates state self_type name)
  in
  let visible_traits =
    let all =
      List.filter_map
        (function Names.Visible candidate -> Some candidate | _ -> None)
        trait_lookups
    in
    if not dot then all
    else
      match
        List.filter
          (fun (_, (method_ : Types.trait_method)) -> Option.is_some method_.method_receiver)
          all
      with
      | _ :: _ as instance -> instance
      | [] -> all
  in
  match (inherent, visible_traits) with
  | Visible method_, _ -> Ok (Visible method_)
  | _, _ :: _ :: _ -> Error (List.map fst visible_traits)
  | _, [ (trait, method_) ] -> Ok (Visible (Trait_method (trait, method_)))
  | (Hidden _ | Absent), [] -> (
      let forwarded =
        match Types.find_list_of_array self_type with
        | Some (Types.Named { path = list_path; _ }) -> (
            match Members.lookup_method state list_path name with
            | Visible method_path -> (
                match
                  Instantiation.find_function_signature state.signatures state.lookups method_path
                with
                | Some { receiver = Some ((Read | Mut), _); _ } ->
                    Names.Visible (List_method method_path)
                | Some _ | None -> Absent)
            | Hidden hidden -> Hidden hidden
            | Absent -> Absent)
        | _ -> Absent
      in
      match forwarded with
      | Visible _ -> Ok forwarded
      | Hidden _ | Absent ->
          let hidden =
            match inherent with
            | Hidden hidden -> Some hidden
            | Visible _ | Absent -> (
                match
                  List.find_map
                    (function Names.Hidden hidden -> Some hidden | Visible _ | Absent -> None)
                    trait_lookups
                with
                | Some hidden -> Some hidden
                | None -> (
                    match forwarded with Hidden hidden -> Some hidden | Visible _ | Absent -> None))
          in
          Ok (match hidden with Some hidden -> Hidden hidden | None -> Absent))

and instantiate_trait_method state ~written ~self_type (trait : Types.trait_reference)
    (method_ : Types.trait_method) =
  let instance =
    Instantiation.instantiate state ~written
      ~declared_on:(Method { owner = trait.trait; name = method_.method_name })
      ~extra:
        (Types.make_trait_substitution
           (Members.list_trait_generics state.lookups trait.trait)
           ~self:self_type trait)
      (Members.read_method_signature state.signatures state.lookups trait.trait method_.method_name)
  in
  ( instance,
    { Tables.trait; name = method_.method_name; self_type; instantiation = instance.instantiation }
  )
