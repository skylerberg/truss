let has_todo (tree : Mir.t) =
  let has_todo = ref false in
  Mir.iter_code
    (fun (statement : Mir.statement) ->
      match statement.kind with Jump Todo -> has_todo := true | _ -> ())
    tree;
  !has_todo

let is_trait_method (interface : Interface.Lookups.t) key =
  match interface.find_container key with
  | Some container ->
      Option.is_some (Interface.Definition.find_trait_interface interface container.path)
  | None -> false

let check_body (context : Context.context) ~function_ ~(modifies : Types.modified list)
    ~parameter_type ~parameter_name ~modifies_entries (body : Mir.body) =
  let interface = context.lookups.interface in
  let has_valid_parts position =
    List.for_all
      (fun (part : Types.modified) ->
        part.position <> position
        ||
        match
          Interface.Definition.find_field_path_type interface ~from:context.module_
            (parameter_type position) part.field_path
        with
        | Ok _ | Error (Hidden_fields _) -> true
        | Error (Broken_type | No_fields _ | Variant_fields _ | Unknown_field _) -> false)
      modifies
  in
  let framed =
    List.filter has_valid_parts
      (List.sort_uniq compare (List.map (fun (part : Types.modified) -> part.position) modifies))
  in
  match framed with
  | [] -> ()
  | _ :: _ -> (
      let find_storage_field (container : Types.modified) =
        match
          Interface.Definition.find_field_path_type interface ~from:context.module_
            (parameter_type container.position)
            container.field_path
        with
        | Ok (Named { path; arguments }) -> (
            match
              Option.bind (Interface.Definition.find_type_interface interface path)
                (fun type_interface -> Types.instantiate_fields type_interface arguments)
            with
            | Some [ field ] when Types.is_builtin Storage field.field_type -> Some field.field_name
            | _ -> None)
        | Ok _ | Error _ -> None
      in
      let is_named_by (container : Types.modified) (part : Types.modified) =
        Types.is_part_within ~container part
        || container.is_elements && part.is_elements
           &&
           match find_storage_field container with
           | Some storage -> part.field_path = container.field_path @ [ storage ]
           | None -> false
      in
      let changes =
        List.filter_map
          (fun (changed : Mir.changed) ->
            match changed.place.root with
            | Local local ->
                Option.map
                  (fun position ->
                    let field_path, is_elements = Mir.classify_changed_part changed in
                    (changed.origin, { Types.position; field_path; is_elements }))
                  (List.find_index (Int.equal local) body.parameters)
            | Constant _ | Literal _ -> None)
          (Mir.list_changed_places
             ~list_modified:
               (Call_edges.list_callee_modified_parts
                  ~read_signature:(Interface.Impls.read_signature interface)
                  interface Types.no_substitution)
             [ body.code ])
      in
      let reported = ref [] in
      List.iter
        (fun (origin, (part : Types.modified)) ->
          let allowed =
            List.filter
              (fun (allowed : Types.modified) -> allowed.position = part.position)
              modifies
          in
          if
            List.mem part.position framed
            && not
                 (List.exists (fun container -> is_named_by container part) allowed
                 || List.mem part !reported)
          then begin
            reported := part :: !reported;
            Context.report context
              (Undeclared_change
                 { at = origin; function_; parameter = parameter_name part.position; part })
          end)
        changes;
      match function_ with
      | Some function_ ->
          let is_changed (written : Types.modified) =
            List.exists
              (fun (_, (changed : Types.modified)) ->
                changed.position = written.position
                && (Types.is_field_path_prefix written.field_path changed.field_path
                   || Types.is_field_path_prefix changed.field_path written.field_path))
              changes
          in
          List.iter
            (fun ({ origin; part } : Interface.Environment.modifies_entry) ->
              if List.mem part.position framed && not (is_changed part) then
                let is_parameter_changed =
                  List.exists
                    (fun (_, (changed : Types.modified)) -> changed.position = part.position)
                    changes
                in
                context.diagnostics <-
                  Catalog.Ownership
                    (Unmodified_part
                       {
                         entry = origin;
                         function_;
                         parameter = parameter_name part.position;
                         part;
                         is_parameter_changed;
                       })
                  :: context.diagnostics)
            modifies_entries
      | None -> ())

let name_lambda_parameter (body : Mir.body) position =
  match List.nth_opt body.parameters position with
  | Some local -> (
      match body.locals.(local).kind with
      | Source { local; _ } ->
          Option.value (Mir.find_local_name local) ~default:(Printf.sprintf "input%d" position)
      | Temporary | Lent _ -> Printf.sprintf "input%d" position)
  | None -> Printf.sprintf "input%d" position

let check (context : Context.context) (key : Path.key) (tree : Mir.t) =
  let interface = context.lookups.interface in
  Option.iter
    (fun (signature : Types.signature) ->
      check_body context ~function_:(Some key.path) ~modifies:signature.modifies
        ~parameter_type:(fun position -> (Types.read_parameter_at signature position).type_)
        ~parameter_name:(fun position -> (Types.read_parameter_at signature position).name)
        ~modifies_entries:
          (if is_trait_method interface key || has_todo tree then []
           else context.lookups.list_modifies_entries key)
        tree.body)
    (Interface.Impls.read_signature interface key.path);
  Array.iter
    (fun (lambda : Mir.body) ->
      if lambda.modifies <> [] then
        check_body context ~function_:None ~modifies:lambda.modifies
          ~parameter_type:(fun position ->
            lambda.locals.(List.nth lambda.parameters position).type_)
          ~parameter_name:(name_lambda_parameter lambda) ~modifies_entries:[] lambda)
    tree.lambdas

let check_ranges (context : Context.context) (tree : Mir.t) =
  let interface = context.lookups.interface in
  let list_modified =
    Call_edges.list_callee_modified_parts
      ~read_signature:(Interface.Impls.read_signature interface)
      interface Types.no_substitution
  in
  let keeps_length callee position =
    match list_modified callee position with
    | Some parts ->
        List.for_all (fun (part : Types.modified) -> part.field_path = [] && part.is_elements) parts
    | None -> false
  in
  let check_call (call : Mir.call) =
    List.iteri
      (fun position (argument : Mir.argument) ->
        match argument with
        | { mode = Mut; value = Borrow { place; origin; _ } | Use { place; origin; _ }; _ } -> (
            match List.rev place.projections with
            | Range _ :: _ when not (keeps_length call.callee position) ->
                Context.report context (Resized_range { at = origin; call = call.origin })
            | _ -> ())
        | _ -> ())
      call.arguments
  in
  Mir.iter_code
    (fun (statement : Mir.statement) ->
      match statement.kind with
      | Basic (Call { call; _ } | Lend { call; _ }) -> check_call call
      | _ -> ())
    tree
