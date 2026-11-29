let havoc_places vc (ctx : Places.context) (store : Store.t) places =
  let env = ctx.runner.env and symbols = ctx.runner.symbols in
  List.fold_left
    (fun store place ->
      let ty = Encoding.compute_place_type env ctx.substitution ctx.infos place in
      let fresh = Symbols.fresh symbols "provided.mut" (Encoding.sort_of ty) in
      Vc.emit_assume vc (Validity_theory.make_valid_term env ty fresh);
      Store.note_valid (Places.write_place vc ctx store place fresh) ty fresh)
    store places

let havoc_provided_mut vc (ctx : Places.context) (store : Store.t) =
  havoc_places vc ctx store ctx.provided_mut

let lower_provide ~lower_block vc (ctx : Places.context) (store : Store.t) ~target ~provided ~body :
    Places.outcome =
  let env = ctx.runner.env and symbols = ctx.runner.symbols in
  let provider_potential =
    lazy
      (List.fold_left
         (fun total (item : Mir.provided) ->
           let term =
             snd
               (Vc.build (fun builder ->
                    Places.read_operand builder { ctx with is_ghost = true } store item.value))
           in
           Logic.add total
             (Potentials.compute_potential env symbols
                (Encoding.substitute_type env ctx.substitution item.type_)
                term))
         Costs.zero provided)
  in
  let provided_mut =
    List.filter_map
      (fun (item : Mir.provided) ->
        if item.mode = Mut then
          match item.value with
          | Borrow { place; _ } | Use { place; _ } | Take { place; _ } ->
              Some { place with Mir.projections = [] }
          | Immediate _ -> None
        else None)
      provided
  in
  let refresh next_store =
    let refreshed =
      Charges.spend_provided (havoc_places vc ctx next_store provided_mut) provider_potential
    in
    { refreshed with provided_blocks = store.provided_blocks }
  in
  let body_vc, (out : Places.block_outcome) =
    Vc.build (fun builder ->
        lower_block builder
          { ctx with provided_mut = provided_mut @ ctx.provided_mut }
          (Store.push_provided store provided)
          body)
  in
  Vc.emit_block vc (Vc.isolate_guards body_vc);
  let exits = Places.map_exit_stores refresh out.exits in
  match out.value with
  | None -> { Places.terminated with exits }
  | Some (next_store, term) ->
      Vc.emit_guard vc (Vc.top_guards body_vc);
      let next_store = Places.write_place vc ctx (refresh next_store) target term in
      { fallthrough = Some next_store; exits }

let lower_resume ~lower_statements vc (ctx : Places.context) (store : Store.t) ~winner ~exits :
    Places.outcome =
  let env = ctx.runner.env and symbols = ctx.runner.symbols in
  let winner_term = Places.read_place vc ctx store { root = Local winner; projections = [] } in
  let arm_results =
    List.mapi
      (fun index (exit : Mir.early_exit) ->
        let guard = Logic.equal winner_term (Logic.int (index + 1)) in
        let body, out =
          Vc.build (fun builder ->
              let arm_store =
                match exit.returned with
                | Some ret_local ->
                    let key = Locals.make_key ctx.infos ret_local in
                    if Locals.mem key store.locals then store
                    else
                      let ty =
                        Encoding.substitute_type env ctx.substitution ctx.infos.(ret_local).type_
                      in
                      let fresh = Symbols.fresh symbols "resume.ret" (Encoding.sort_of ty) in
                      Vc.emit_assume builder (Encoding.make_in_range ty fresh);
                      Vc.emit_assume builder (Validity_theory.make_valid_term env ty fresh);
                      Store.note_valid (Store.bind store key ty fresh) ty fresh
                | None -> store
              in
              lower_statements builder ctx arm_store exit.resumed.statements)
        in
        (guard, body, out))
      exits
  in
  Vc.emit_branch vc (List.map (fun (guard, body, _) -> ({ guard; body } : Vc.arm)) arm_results);
  let normal_guard = Logic.equal winner_term (Logic.int 0) in
  let live_arms =
    List.filter_map
      (fun (guard, body, (out : Places.outcome)) ->
        Option.map (fun s -> (Logic.( &&& ) guard (Vc.top_guards body), s)) out.fallthrough)
      arm_results
  in
  Vc.emit_guard vc (Logic.disjunction (normal_guard :: List.map fst live_arms));
  let exits =
    List.fold_left
      (fun acc (guard, _, (o : Places.outcome)) ->
        Places.append_exits acc (Places.guard_exits guard o.exits))
      Places.empty_exits arm_results
  in
  let post_store =
    List.fold_left
      (fun acc (cond, arm_store) ->
        if ctx.bound_vars = [] then Store.merge ~vc ~symbols ~condition:cond arm_store acc
        else Store.merge ~condition:cond arm_store acc)
      store live_arms
  in
  { fallthrough = Some post_store; exits }

let rec is_field_prefix prefix full =
  match (prefix, full) with
  | [], _ -> true
  | x :: xs, y :: ys -> x = y && is_field_prefix xs ys
  | _ :: _, [] -> false

let rec copy_field_path env ty base source = function
  | [] -> source
  | field :: rest ->
      let field_ty =
        Option.value (Encoding.find_field_type env ty None field) ~default:Types.unit
      in
      let next_base = Encoding.select_field env ty None field base in
      let next_source = Encoding.select_field env ty None field source in
      Encoding.replace_field env ty None field base
        (copy_field_path env field_ty next_base next_source rest)

let list_outcome_edges (out : Places.outcome) =
  out.exits.breaks @ out.exits.continues
  @ List.map (fun (r : Places.return_exit) -> r.edge) out.exits.returns
  @ List.map (fun (y : Places.yield_exit) -> y.edge) out.exits.yields
  @ List.map (fun (c : Places.cancel_exit) -> c.edge) out.exits.cancels

let lower_fork ~lower_statements vc (ctx : Places.context) (store : Store.t) ~concurrent ~branches
    ~exits : Places.outcome =
  let env = ctx.runner.env and symbols = ctx.runner.symbols in
  let own_winner = if concurrent then Option.map fst exits else None in
  let is_own (exit_ : Places.cancel_exit) = own_winner = Some exit_.winner in
  let branch_results =
    List.mapi
      (fun index (branch : Mir.block) ->
        let body, out =
          Vc.build (fun b ->
              lower_statements b ctx { store with element_accesses = [] } branch.statements)
        in
        let modified_parts = Frame_analysis.collect_modified_parts ctx store [ branch ] in
        (index, body, out, modified_parts))
      branches
  in
  List.iter
    (fun (_, body, _, _) -> Vc.emit_scope vc (fun inner -> Vc.emit_block inner body))
    branch_results;
  let branch_assumes =
    Array.of_list
      (List.map
         (fun (_, body, _, _) -> Vc.export_assumptions ~include_asserts:true body)
         branch_results)
  in
  let emit_branch_assumes guard branch_idx =
    List.iter (fun fact -> Vc.emit_assume vc (Logic.( ==> ) guard fact)) branch_assumes.(branch_idx)
  in
  let all_accesses =
    List.concat_map
      (fun (_, _, (out : Places.outcome), _) ->
        let ft = Option.fold ~none:[] ~some:(fun s -> s.Store.element_accesses) out.fallthrough in
        let exit_accesses =
          List.concat_map
            (fun (edge : Places.exit_edge) ->
              let path_guard = Logic.conjunction edge.path in
              List.map
                (fun (a : Store.element_access) ->
                  { a with guard = Logic.( &&& ) path_guard a.guard })
                edge.store.element_accesses)
            (list_outcome_edges out)
        in
        ft @ exit_accesses)
      branch_results
  in
  let checked_access_store =
    List.fold_left
      (fun s (access : Store.element_access) ->
        Places.note_element_access vc ctx s ~node:access.node ~origin:access.origin
          ~guard:access.guard access.region)
      store (List.rev all_accesses)
  in
  let max_branch_spend counter (out : Places.outcome) =
    let stores =
      Option.to_list out.fallthrough
      @ List.map (fun (e : Places.exit_edge) -> e.store) (list_outcome_edges out)
    in
    match stores with
    | [] -> None
    | first :: rest ->
        let start = Store.lookup_spent store counter in
        let delta s = Costs.since ~start (Store.lookup_spent s counter) in
        Some (List.fold_left (fun acc s -> Logic.larger acc (delta s)) (delta first) rest)
  in
  let havoc_and_charge_siblings ~branch_idx ~is_excluded exit_store =
    let sibling_parts =
      List.concat_map
        (fun (other_idx, _, _, other_parts) ->
          if other_idx = branch_idx then []
          else List.filter (fun (key, _) -> not (is_excluded key)) other_parts)
        branch_results
    in
    let h_store = Store.havoc_parts vc env symbols exit_store sibling_parts in
    let h_store =
      match ctx.charges with
      | Some tracker when not ctx.is_ghost ->
          let sibling_typed =
            List.filter_map
              (fun key -> Option.map (fun ty -> (key, ty)) (Locals.find_opt key store.types))
              (List.sort_uniq compare (List.map fst sibling_parts))
          in
          Charges.spend_forgotten tracker sibling_typed ~before:store ~after:h_store
      | _ -> h_store
    in
    if ctx.is_ghost || h_store.costs.spent = [] then h_store
    else
      List.fold_left
        (fun acc (other_idx, _, other_out, _) ->
          if other_idx = branch_idx then acc
          else
            Store.spend acc (fun counter ->
                match max_branch_spend counter other_out with
                | Some amount when amount = Costs.zero -> Costs.zero
                | Some amount ->
                    if counter.counting = Exactly then
                      Charges.declare_bounded_amount vc symbols amount
                    else amount
                | None -> Charges.declare_unknown_amount vc symbols counter))
        h_store branch_results
  in
  let indexed_cancels =
    List.concat_map
      (fun (idx, _, (out : Places.outcome), _) ->
        List.filter_map (fun c -> if is_own c then Some (idx, c) else None) out.exits.cancels)
      branch_results
  and outer_exits =
    List.fold_left
      (fun acc (idx, _, (out : Places.outcome), _) ->
        let branch_outer =
          { out.exits with cancels = List.filter (fun c -> not (is_own c)) out.exits.cancels }
        in
        if not (Places.has_exits branch_outer) then acc
        else (
          List.iter
            (fun (e : Places.exit_edge) -> emit_branch_assumes (Logic.conjunction e.path) idx)
            (list_outcome_edges { fallthrough = None; exits = branch_outer });
          let adjusted =
            Places.map_exit_stores
              (havoc_and_charge_siblings ~branch_idx:idx ~is_excluded:(fun _ -> false))
              branch_outer
          in
          Places.append_exits acc adjusted))
      Places.empty_exits branch_results
  in
  let normal_store_opt =
    if
      not
        (List.for_all
           (fun (_, _, (out : Places.outcome), _) -> Option.is_some out.fallthrough)
           branch_results)
    then None
    else
      let writers_by_key =
        List.fold_left
          (fun acc (idx, _, (out : Places.outcome), parts) ->
            let b_store = Option.get out.fallthrough in
            let grouped =
              List.fold_left
                (fun g (key, fields) ->
                  match List.assoc_opt key g with
                  | Some fs -> (key, fields :: fs) :: List.remove_assoc key g
                  | None -> (key, [ fields ]) :: g)
                [] parts
            in
            List.fold_left
              (fun acc (key, fs) ->
                let entry = (idx, fs, b_store) in
                match List.assoc_opt key acc with
                | Some existing -> (key, entry :: existing) :: List.remove_assoc key acc
                | None -> (key, [ entry ]) :: acc)
              acc grouped)
          [] branch_results
      in
      let merged =
        List.fold_left
          (fun acc (key, writers) ->
            match writers with
            | [ (_, _, (b_store : Store.t)) ] -> (
                match (Locals.find_opt key b_store.locals, Locals.find_opt key b_store.types) with
                | Some term, Some ty ->
                    let s = Store.bind acc key ty term in
                    if Store.is_known_valid b_store ty term then Store.note_valid s ty term else s
                | _ -> acc)
            | many ->
                let all_field_paths =
                  List.for_all (fun (_, fs, _) -> fs <> [] && not (List.mem [] fs)) many
                in
                let disjoint_fields =
                  all_field_paths
                  && List.for_all
                       (fun (i1, fs1, _) ->
                         List.for_all
                           (fun (i2, fs2, _) ->
                             i1 = i2
                             || List.for_all
                                  (fun p1 ->
                                    List.for_all
                                      (fun p2 ->
                                        (not (is_field_prefix p1 p2)) && not (is_field_prefix p2 p1))
                                      fs2)
                                  fs1)
                           many)
                       many
                in
                if disjoint_fields then
                  match (Locals.find_opt key acc.locals, Locals.find_opt key acc.types) with
                  | Some base_term, Some root_ty ->
                      let updated =
                        List.fold_left
                          (fun cur (_, fs, (b_store : Store.t)) ->
                            match Locals.find_opt key b_store.locals with
                            | Some src ->
                                List.fold_left
                                  (fun term path -> copy_field_path env root_ty term src path)
                                  cur fs
                            | None -> cur)
                          base_term many
                      in
                      Store.bind acc key root_ty updated
                  | _ -> acc
                else
                  let havoced = Store.havoc_parts vc env symbols acc [ (key, []) ] in
                  (match
                     ( Locals.find_opt key store.locals,
                       Locals.find_opt key havoced.locals,
                       Locals.find_opt key store.types )
                   with
                  | Some before_term, Some after_term, Some root_ty -> (
                      match
                        ( Sequences.model_of env root_ty before_term,
                          Sequences.model_of env root_ty after_term )
                      with
                      | Some (elem, before_model), Some (_, after_model) ->
                          let before_len = Sequences.make_length elem before_model in
                          let writer_preserves =
                            List.filter_map
                              (fun (_, _, (b_store : Store.t)) ->
                                Option.bind (Locals.find_opt key b_store.locals) (fun t ->
                                    Option.map
                                      (fun (_, m) ->
                                        Logic.equal (Sequences.make_length elem m) before_len)
                                      (Sequences.model_of env root_ty t)))
                              many
                          in
                          if List.length writer_preserves = List.length many then
                            Vc.emit_assume vc
                              (Logic.( ==> )
                                 (Logic.conjunction writer_preserves)
                                 (Logic.equal (Sequences.make_length elem after_model) before_len))
                      | _ -> ())
                  | _ -> ());
                  havoced)
          store writers_by_key
      in
      Some
        (List.fold_left
           (fun acc (_, _, (out : Places.outcome), _) ->
             let b_store = Option.get out.fallthrough in
             Store.spend acc (fun counter ->
                 Costs.since
                   ~start:(Store.lookup_spent store counter)
                   (Store.lookup_spent b_store counter)))
           merged branch_results)
  in
  let outcome_store_opt =
    match indexed_cancels with
    | [] ->
        Option.iter
          (fun _ ->
            List.iter
              (fun (idx, _, _, _) -> emit_branch_assumes (Logic.Boolean true) idx)
              branch_results)
          normal_store_opt;
        normal_store_opt
    | (_, ({ winner = winner_local; _ } : Places.cancel_exit)) :: _ ->
        let winner_key = Locals.make_key ctx.infos winner_local in
        let winner_ty =
          Encoding.substitute_type env ctx.substitution ctx.infos.(winner_local).type_
        in
        let winner_sym = Symbols.fresh symbols "fork.winner" (Encoding.sort_of winner_ty) in
        let cancel_outcomes =
          List.map
            (fun ( branch_idx,
                   ({ edge = { path; store = c_store }; number; returned_key; _ } :
                     Places.cancel_exit) ) ->
              let is_excluded key =
                key = winner_key || Option.fold ~none:false ~some:(( = ) key) returned_key
              in
              let h_store = havoc_and_charge_siblings ~branch_idx ~is_excluded c_store in
              let cond = Logic.conjunction (Logic.equal winner_sym (Logic.int number) :: path) in
              emit_branch_assumes cond branch_idx;
              (number, path, cond, Store.bind h_store winner_key winner_ty winner_sym))
            indexed_cancels
        in
        let paths_by_number =
          List.fold_left
            (fun acc (number, path, _, _) ->
              let path_term = Logic.conjunction path in
              match List.assoc_opt number acc with
              | Some existing -> (number, path_term :: existing) :: List.remove_assoc number acc
              | None -> (number, [ path_term ]) :: acc)
            [] cancel_outcomes
        in
        List.iter
          (fun (number, paths) ->
            Vc.emit_assume vc
              (Logic.( ==> ) (Logic.equal winner_sym (Logic.int number)) (Logic.disjunction paths)))
          paths_by_number;
        let all_outcomes =
          let cancels = List.map (fun (_, _, cond, s) -> (cond, s)) cancel_outcomes in
          match normal_store_opt with
          | Some n_store ->
              let normal_guard = Logic.equal winner_sym (Logic.int 0) in
              List.iter (fun (idx, _, _, _) -> emit_branch_assumes normal_guard idx) branch_results;
              (normal_guard, Store.bind n_store winner_key winner_ty winner_sym) :: cancels
          | None ->
              Vc.emit_assume vc
                (Logic.disjunction
                   (List.map
                      (fun (number, _) -> Logic.equal winner_sym (Logic.int number))
                      paths_by_number));
              cancels
        in
        Places.merge_exit_stores all_outcomes
  in
  match outcome_store_opt with
  | None -> { Places.terminated with exits = outer_exits }
  | Some joined -> (
      let joined = { joined with element_accesses = checked_access_store.element_accesses } in
      let joined =
        match (concurrent, ctx.charges) with
        | true, Some tracker when not ctx.is_ghost -> Charges.spend_wait_for_tasks vc tracker joined
        | _ -> joined
      in
      let joined = if ctx.provided_mut <> [] then havoc_provided_mut vc ctx joined else joined in
      match exits with
      | Some (winner, resume_exits) ->
          let res = lower_resume ~lower_statements vc ctx joined ~winner ~exits:resume_exits in
          { res with exits = Places.append_exits outer_exits res.exits }
      | None -> { Places.fallthrough = Some joined; exits = outer_exits })

let lower_cancel vc (ctx : Places.context) (store : Store.t) ~winner ~number ~returned :
    Places.outcome =
  let env = ctx.runner.env in
  let returned_key, cancel_store =
    match returned with
    | Some (op, target_local) ->
        let term = Places.read_operand vc ctx store op in
        let ty = Encoding.substitute_type env ctx.substitution ctx.infos.(target_local).type_ in
        let key = Locals.make_key ctx.infos target_local in
        let bound = Store.bind store key ty term in
        let bound =
          if Store.is_known_valid store ty term then Store.note_valid bound ty term else bound
        in
        (Some key, bound)
    | None -> (None, store)
  in
  let winner_ty = Encoding.substitute_type env ctx.substitution ctx.infos.(winner).type_ in
  let cancel_store =
    havoc_provided_mut vc ctx
      (Store.bind cancel_store (Locals.make_key ctx.infos winner) winner_ty (Logic.int number))
  in
  {
    Places.terminated with
    exits =
      {
        Places.empty_exits with
        cancels = [ { edge = { path = []; store = cancel_store }; winner; number; returned_key } ];
      };
  }
