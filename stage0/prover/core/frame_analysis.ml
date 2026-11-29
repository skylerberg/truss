let rec is_prefix_of prefix full =
  match (prefix, full) with
  | [], _ -> true
  | x :: xs, y :: ys -> x = y && is_prefix_of xs ys
  | _ :: _, [] -> false

let collapse_modified_parts parts =
  let grouped =
    List.fold_left
      (fun acc (key, fields) ->
        match List.assoc_opt key acc with
        | Some existing -> (key, fields :: existing) :: List.remove_assoc key acc
        | None -> (key, [ fields ]) :: acc)
      [] parts
  in
  List.concat_map
    (fun (key, field_lists) ->
      let unique = List.sort_uniq compare field_lists in
      List.filter_map
        (fun candidate ->
          if List.exists (fun other -> other <> candidate && is_prefix_of other candidate) unique
          then None
          else Some (key, candidate))
        unique)
    (List.rev grouped)

let collect_modified_parts (ctx : Places.context) (store : Store.t) (blocks : Mir.block list) =
  let env = ctx.runner.env in
  let local_aliases = ref store.aliases in
  let add_alias key place =
    let existing = Option.value (Locals.find_opt key !local_aliases) ~default:[] in
    if not (List.exists (fun (_, p) -> p = place) existing) then
      local_aliases := Locals.add key ((Logic.Boolean true, place) :: existing) !local_aliases
  in
  List.iter
    (fun (lend : Store.active_lend) ->
      match lend.target with
      | Storage_element { storage_place; _ } -> add_alias lend.part_key storage_place
      | Contract_call { passed_args; _ } ->
          List.iter
            (fun (arg : Store.passed_arg) ->
              if arg.mode = Language.Mode.Mut then Option.iter (add_alias lend.part_key) arg.place)
            passed_args)
    store.active_lends;
  let uses_provided_mut = ref false in
  List.iter
    (Mir.iter_run_block (fun (stmt : Mir.statement) ->
         match stmt.kind with
         | Basic
             (Assign
                {
                  target = { root = Local local; projections = [] };
                  value = Operand (Borrow { place; mode = Mut; _ });
                }) ->
             add_alias (Locals.make_key ctx.infos local) place
         | Basic (Lend { part; call }) ->
             if call.callee.uses <> Types.no_capabilities then uses_provided_mut := true;
             let part_key = Locals.make_key ctx.infos part in
             List.iter
               (fun (arg : Mir.argument) ->
                 if arg.mode = Language.Mode.Mut then
                   match arg.value with
                   | Borrow { place; _ } | Use { place; _ } | Take { place; _ } ->
                       add_alias part_key place
                   | Immediate _ -> ())
               call.arguments
         | Basic (Call { call; _ }) when call.callee.uses <> Types.no_capabilities ->
             uses_provided_mut := true
         | Fork _ -> uses_provided_mut := true
         | _ -> ()))
    blocks;
  let alias_store = { store with aliases = !local_aliases } in
  let parts = ref [] in
  let add_part key fields =
    if not (List.mem (key, fields) !parts) then parts := (key, fields) :: !parts
  in
  let add_place (place : Mir.place) =
    List.iter
      (fun (_, (resolved : Mir.place)) ->
        match resolved.root with
        | Local root ->
            add_part (Locals.make_key ctx.infos root) (Mir.list_leading_fields resolved.projections)
        | Constant _ | Literal _ -> ())
      (Places.resolve_aliases ctx alias_store place);
    match place.root with
    | Local local ->
        add_part (Locals.make_key ctx.infos local) (Mir.list_leading_fields place.projections)
    | Constant _ | Literal _ -> ()
  in
  let list_modified =
    Mir.list_callee_modified_parts ~read_signature:(Env.read_signature env) env.lookups.interface
      ctx.substitution
  in
  List.iter
    (fun (changed : Mir.changed) -> add_place changed.place)
    (Mir.list_changed_places ~include_borrows:false ~list_modified blocks);
  if !uses_provided_mut then List.iter add_place ctx.provided_mut;
  collapse_modified_parts (List.rev !parts)

let describe_key : Locals.local -> Catalog.Prover.value = function
  | Core_local Self -> Self_value
  | Core_local local -> (
      match Mir.find_local_name local with Some name -> Named name | None -> Temporary)
  | Mir_local _ -> Temporary

let build_changed_parts (ctx : Places.context) (store : Store.t) parts =
  let env = ctx.runner.env in
  List.filter_map
    (fun (key, fields) ->
      let info_opt =
        Array.find_map
          (fun (info : Mir.local_info) ->
            match (key, info.kind) with
            | Locals.Core_local expected, Source { local; _ } when expected = local -> Some info
            | _ -> None)
          ctx.infos
      in
      let declared_opt =
        match (info_opt, Locals.find_opt key store.types) with
        | Some info, _ -> Some (Encoding.substitute_declared_type env ctx.substitution info.type_)
        | None, Some ty -> Some ty
        | None, None -> None
      in
      Option.map
        (fun declared_root_type ->
          {
            Loop_costs.root_key = key;
            declared_root_type;
            root_description = describe_key key;
            fields;
          })
        declared_opt)
    parts

let collect_preserved_invariants (ctx : Places.context) (entry_store : Store.t) parts =
  let env = ctx.runner.env in
  List.filter_map
    (fun key ->
      match (Locals.find_opt key entry_store.locals, Locals.find_opt key entry_store.types) with
      | Some term, Some ty ->
          let valid = Validity_theory.make_valid_term env ty term in
          if valid = Logic.Boolean true then None
          else
            let valid_on_entry =
              if Store.is_known_valid entry_store ty term then Logic.Boolean true else valid
            in
            Some (key, ty, describe_key key, valid_on_entry)
      | _ -> None)
    (List.sort_uniq compare (List.map fst parts))

let assume_preserved_invariants vc (ctx : Places.context) (head_store : Store.t) preserved =
  List.iter
    (fun (key, ty, _, valid_on_entry) ->
      Option.iter
        (fun term ->
          let goal, assumptions =
            Places.expand_validity vc ctx.runner ~includes_ranges:false ~deep:true ty term
          in
          if goal <> Logic.Boolean true then (
            Vc.emit_assumes vc assumptions;
            Vc.emit_assume vc (Logic.( ==> ) valid_on_entry goal)))
        (Locals.find_opt key head_store.locals))
    preserved

let assert_preserved_invariants vc (ctx : Places.context) location (next_store : Store.t) preserved
    =
  List.iter
    (fun (key, ty, description, valid_on_entry) ->
      match Locals.find_opt key next_store.locals with
      | Some term when not (Store.is_known_valid next_store ty term) ->
          let goal, assumptions =
            Places.expand_validity vc ctx.runner ~includes_ranges:false ~deep:true ty term
          in
          if goal <> Logic.Boolean true then (
            Vc.emit_assumes vc assumptions;
            Vc.emit_assert vc
              (Vc.make_check location
                 (Preserved_invariant { type_ = ty; value = description })
                 (Logic.( ==> ) valid_on_entry goal)))
      | _ -> ())
    preserved
