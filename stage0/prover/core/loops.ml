type measure_kind =
  | Explicit of Mir.formula list * Logic.term list
  | Compared of Mir.compared * Logic.term
  | Terminating
  | Unmeasured

type leave_mode =
  | Uncounted
  | Counted of { total_count : Logic.term; head_count : Logic.term; loop_facts : Logic.term list }

type 'extra started_loop = {
  loop_costs_opt : (Charges.tracker * Loop_costs.t) option;
  preserved : (Locals.local * Types.ty * Catalog.Prover.value * Logic.term) list;
  head_store : Store.t;
  head_clause_store : Store.t;
  iterations : Logic.term option;
  before_head_defs_vc : Vc.block;
  after_head_defs_vc : Vc.block;
  extra : 'extra;
}

let allows_run_forever (ctx : Places.context) =
  match ctx.termination with
  | Some term -> Termination.allows_run_forever term
  | None -> not ctx.runner.env.terminates

let is_active_formula vc (ctx : Places.context) (formula : Mir.formula) =
  match Conditions.decide ctx.runner.env ~substitution:ctx.substitution formula.holds_when with
  | Always | In_run _ -> true
  | Elsewhere (Some undecided) ->
      Vc.emit_note vc (Undecided undecided);
      false
  | Elsewhere None -> false

let extract_clauses vc (ctx : Places.context) (loop : Mir.loop) =
  let invariants =
    List.filter_map
      (function
        | Mir.Invariant formula when is_active_formula vc ctx formula -> Some formula | _ -> None)
      loop.clauses
  in
  let decreases =
    List.find_map
      (function
        | Mir.Decreases formulas -> (
            match List.filter (is_active_formula vc ctx) formulas with
            | [] -> None
            | active -> Some active)
        | Mir.Invariant _ | Cost _ -> None)
      loop.clauses
  in
  (invariants, decreases)

let eval_loop_formula (ctx : Places.context) (store : Store.t) (formula : Mir.formula) =
  Spec.eval
    (Store.to_spec_context ctx.runner ~source:ctx.source ~substitution:ctx.substitution
       ~holds_when:formula.holds_when store)
    formula

let assert_invariants vc (ctx : Places.context) (store : Store.t) moment invariants =
  List.iter
    (fun (inv : Mir.formula) ->
      let ev = eval_loop_formula ctx store inv in
      Vc.emit_evaluated vc ev;
      Vc.emit_assert vc
        (Vc.make_check ~holds_when:inv.holds_when
           (Env.locate ctx.runner.env ctx.source inv.origin)
           (Loop_invariant { clause = Env.quote ctx.source inv.origin; moment })
           ev.term))
    invariants

let assume_invariants vc (ctx : Places.context) (store : Store.t) invariants =
  List.iter
    (fun (inv : Mir.formula) ->
      let ev = eval_loop_formula ctx store inv in
      Vc.emit_notes vc ev.notes;
      Vc.emit_assumes vc ev.assumptions;
      Vc.emit_assume vc ev.term)
    invariants

let eval_measures vc (ctx : Places.context) (store : Store.t) formulas =
  List.map
    (fun (formula : Mir.formula) ->
      let ev = eval_loop_formula ctx store formula in
      Vc.emit_evaluated vc ev;
      Encoding.make_rank_term
        (Encoding.substitute_type ctx.runner.env ctx.substitution formula.type_)
        ev.term)
    formulas

let eval_compared ~lower_statements (ctx : Places.context) (store : Store.t)
    (compared : Mir.compared) =
  let _, (out : Places.outcome) =
    Vc.build (fun builder -> lower_statements builder ctx store compared.statements)
  in
  Option.bind out.fallthrough (fun prep_store ->
      let _, (left, right) =
        Vc.build (fun builder ->
            ( Places.read_operand builder ctx prep_store compared.left,
              Places.read_operand builder ctx prep_store compared.right ))
      in
      Termination.make_compared_measure compared.comparison left right)

let compute_measure_bounds vc ~lower_statements (ctx : Places.context) ~entry_store ~iterations
    measure =
  let relate ~on_entry ~at_head =
    Option.iter
      (fun iters ->
        let last = Symbols.fresh ctx.runner.symbols "last" Logic.Int in
        Vc.emit_assume vc
          Logic.(
            equal iters (int 0)
            ==> less_equal at_head on_entry
            &&& (greater_equal iters (int 1)
                ==> (less_equal (int 0) last
                    &&& less_equal (add (subtract iters (int 1)) last) on_entry
                    &&& less at_head last))))
      iterations;
    [ Logic.add on_entry (Logic.int 1) ]
  in
  match measure with
  | Explicit ([ formula ], [ at_head ]) -> (
      match snd (Vc.build (fun builder -> eval_measures builder ctx entry_store [ formula ])) with
      | [ on_entry ] -> relate ~on_entry ~at_head
      | _ -> [])
  | Compared (compared, at_head) -> (
      match eval_compared ~lower_statements ctx entry_store compared with
      | Some on_entry -> relate ~on_entry ~at_head
      | None -> [])
  | Explicit _ | Terminating | Unmeasured -> []

let check_termination_step vc ~lower_statements (ctx : Places.context) ~loop_location
    ~allows_forever ~advance_for_decreases measure next_store =
  match measure with
  | Explicit (formulas, before_terms) ->
      let step_guard, dec_store = advance_for_decreases next_store in
      Vc.emit_scope vc (fun inner ->
          Vc.emit_guard inner step_guard;
          let after_terms = eval_measures inner ctx dec_store formulas in
          Vc.emit_assert inner
            (Capabilities.make_termination_check loop_location Loop_measure_may_not_decrease
               (Logic.decreases_lexicographically before_terms after_terms)))
  | Compared (compared, before) -> (
      match eval_compared ~lower_statements ctx next_store compared with
      | Some after ->
          Vc.emit_assert vc
            (Capabilities.make_termination_check loop_location Loop_measure_may_not_decrease
               Logic.(less_equal (int 0) before &&& less after before))
      | None when not allows_forever ->
          Vc.emit_assert vc
            (Capabilities.make_termination_check loop_location Loop_measure_may_not_decrease
               (Logic.Boolean false))
      | None -> ())
  | Terminating -> ()
  | Unmeasured ->
      if not allows_forever then Capabilities.check_unmeasured_loop vc ctx.runner.env loop_location

let make_prefix_equal_axiom label ?(guard = Logic.Boolean true) ~trigger elem seq bound rhs =
  let idx_var = Symbols.make_variable label in
  let idx = Logic.Symbol idx_var in
  Logic.forall
    ~trigger:[ Sequences.make_at elem trigger idx ]
    ( [ (idx_var, Logic.Int) ],
      Logic.(
        guard
        &&& less_equal (int 0) idx
        &&& less idx bound
        ==> equal (Sequences.make_at elem seq idx) (rhs idx)) )

let lift_bound_assumptions bound_var ~in_bounds ~nonempty assumptions =
  List.map
    (fun fact ->
      if not (Logic.mentions [ bound_var ] fact) then Logic.(nonempty ==> fact)
      else
        let trigger =
          match fact with
          | Logic.Apply (Logic.Symbol.Can_call { callee; type_arguments }, args) ->
              [ Logic.Apply (Logic.Symbol.Function { callee; type_arguments }, args) ]
          | _ -> []
        in
        Logic.forall ~trigger ([ (bound_var, Logic.Int) ], Logic.( ==> ) in_bounds fact))
    assumptions

let start_loop ?holds_parts (ctx : Places.context) ~cost_store ~entry_store ~(loop : Mir.loop)
    ~invariants ~modified_parts ~extra_before_vc ~prepare_head =
  let holds_parts = Option.value holds_parts ~default:modified_parts in
  let preserved = Frame_analysis.collect_preserved_invariants ctx cost_store modified_parts in
  let before_vc, (loop_costs_opt, havoced_store) =
    Vc.build (fun builder ->
        assert_invariants builder ctx entry_store On_entry invariants;
        let loop_costs =
          match ctx.charges with
          | Some tracker when (not ctx.is_ghost) && cost_store.Store.costs.spent <> [] ->
              let changed = Frame_analysis.build_changed_parts ctx cost_store modified_parts in
              let holds =
                Frame_analysis.build_changed_parts ctx cost_store
                  (List.sort_uniq compare (List.map (fun (key, _) -> (key, [])) holds_parts))
              in
              Some
                ( tracker,
                  Loop_costs.enter builder tracker ~source:ctx.source ~substitution:ctx.substitution
                    cost_store ~entry:entry_store loop.clauses ~holds ~changed )
          | _ -> None
        in
        let havoced =
          Store.havoc_parts builder ctx.runner.env ctx.runner.symbols cost_store modified_parts
        in
        Frame_analysis.assume_preserved_invariants builder ctx havoced preserved;
        (loop_costs, havoced))
  in
  let prep_before_vc, (head_store, head_clause_store, iterations, prep_after_vc, extra) =
    Vc.build (fun builder -> prepare_head builder havoced_store loop_costs_opt)
  in
  let head_cost_vc, head_clause_store =
    Vc.build (fun builder ->
        match loop_costs_opt with
        | Some (_, loop_costs) ->
            Loop_costs.enter_head builder ctx.runner ~source:ctx.source
              ~substitution:ctx.substitution head_clause_store loop_costs ~iterations
        | None -> head_clause_store)
  in
  let head_store = Store.set_spent head_store head_clause_store.costs.spent in
  let assume_inv_vc =
    Vc.build_block (fun builder -> assume_invariants builder ctx head_clause_store invariants)
  in
  {
    loop_costs_opt;
    preserved;
    head_store;
    head_clause_store;
    iterations;
    before_head_defs_vc = extra_before_vc @ before_vc @ prep_before_vc;
    after_head_defs_vc = head_cost_vc @ prep_after_vc @ assume_inv_vc;
    extra;
  }

let finish_loop ?(failed_exits = Places.empty_exits) vc (ctx : Places.context) ~(loop : Mir.loop)
    (started : _ started_loop) ~extra_after_head_vc ~iteration_bounds ~leave_mode ~has_more
    ~iter_prefix_vc ~body_vc ~fallthrough_guard ~(body_out : Places.outcome) ~step_cost_vc
    ~back_edge_vc ~failed_vc ~normal_exit ~advance_for_cost ~restore_visited : Places.outcome =
  let after_head_defs_vc = started.after_head_defs_vc @ extra_after_head_vc in
  let body_leaving_exits = { body_out.exits with breaks = []; continues = [] } in
  let leave_edges =
    body_out.exits.breaks
    @ List.map (fun (r : Places.return_exit) -> r.edge) body_out.exits.returns
    @ List.map (fun (y : Places.yield_exit) -> y.edge) body_out.exits.yields
    @ List.map (fun (c : Places.cancel_exit) -> c.edge) body_out.exits.cancels
  in
  let head_defs_vc, (cost_check_vc, resolved_opt) =
    match started.loop_costs_opt with
    | None -> ([], ([], None))
    | Some (tracker, loop_costs) ->
        let ends =
          Option.fold ~none:[]
            ~some:(fun store ->
              [ (Logic.( &&& ) has_more fallthrough_guard, advance_for_cost store) ])
            body_out.fallthrough
          @ List.map
              (fun ({ path; store } : Places.exit_edge) ->
                (Logic.conjunction (has_more :: path), advance_for_cost store))
              body_out.exits.continues
        in
        let breaks =
          List.map
            (fun ({ path; store } : Places.exit_edge) ->
              (Logic.conjunction (has_more :: path), advance_for_cost store))
            leave_edges
        in
        let facts =
          has_more
          :: Vc.export_assumptions ~include_asserts:true
               (started.before_head_defs_vc @ after_head_defs_vc @ iter_prefix_vc @ body_vc
              @ step_cost_vc)
        in
        Vc.build (fun head_vc ->
            let checks, resolved =
              Vc.build (fun checks_vc ->
                  Loop_costs.check_iterations ~head_vc ~checks_vc tracker ~source:ctx.source
                    ~substitution:ctx.substitution loop.origin started.head_clause_store loop_costs
                    ~iterations:started.iterations ~iteration_bounds ~facts ~ends ~breaks)
            in
            (checks, Some (tracker, resolved)))
  in
  let next_iterations =
    Option.map (fun iters -> Logic.add iters (Logic.int 1)) started.iterations
  in
  let leave_vc, (all_exits, propagated_exits) =
    Vc.build (fun leave_builder ->
        let apply_leave ~clause_at ~iters ~is_break store =
          match resolved_opt with
          | None -> store
          | Some (tracker, resolved) -> (
              match leave_mode with
              | Uncounted ->
                  Loop_costs.leave leave_builder tracker ~source:ctx.source
                    ~substitution:ctx.substitution ~clause_at store resolved ~iterations:iters
                    ~most:iteration_bounds
              | Counted { total_count; head_count; loop_facts } ->
                  let count = if is_break then Logic.add head_count (Logic.int 1) else head_count in
                  Loop_costs.leave_counted leave_builder tracker ~source:ctx.source
                    ~substitution:ctx.substitution ~clause_at store resolved ~iterations:iters
                    ~most:[ total_count ] ~count ~facts:loop_facts)
        in
        let leave_iter_store store =
          apply_leave ~clause_at:(advance_for_cost store) ~iters:next_iterations ~is_break:true
            (restore_visited store)
        in
        let leave_normal_store store =
          apply_leave ~clause_at:started.head_clause_store ~iters:started.iterations ~is_break:false
            (restore_visited store)
        in
        let normal_exits =
          Option.fold ~none:[]
            ~some:(fun (guard, exit_store) -> [ (guard, leave_normal_store exit_store) ])
            normal_exit
        in
        let break_exits =
          List.map
            (fun ({ path; store = break_store } : Places.exit_edge) ->
              (Logic.conjunction (has_more :: path), leave_iter_store break_store))
            body_out.exits.breaks
        in
        let outer_from_body =
          Places.guard_exits has_more (Places.map_exit_stores leave_iter_store body_leaving_exits)
        in
        let outer_from_failed =
          Places.guard_exits (Logic.not_ has_more)
            (Places.map_exit_stores leave_normal_store failed_exits)
        in
        (normal_exits @ break_exits, Places.append_exits outer_from_body outer_from_failed))
  in
  Vc.emit_block vc (started.before_head_defs_vc @ head_defs_vc @ after_head_defs_vc);
  let has_leaving_exits = leave_edges <> [] || Places.has_exits failed_exits in
  if not has_leaving_exits then (
    Vc.emit_scope vc (fun inner ->
        Vc.emit_guard inner has_more;
        Vc.emit_block inner (iter_prefix_vc @ body_vc @ step_cost_vc @ back_edge_vc @ cost_check_vc));
    if failed_vc <> [] then
      Vc.emit_scope vc (fun inner ->
          Vc.emit_guard inner (Logic.not_ has_more);
          Vc.emit_block inner failed_vc))
  else
    Vc.emit_branch vc
      [
        {
          guard = has_more;
          body = iter_prefix_vc @ body_vc @ step_cost_vc @ Vc.scope (back_edge_vc @ cost_check_vc);
        };
        { guard = Logic.not_ has_more; body = failed_vc };
      ];
  Vc.emit_block vc leave_vc;
  match Places.merge_exit_stores all_exits with
  | None -> { Places.terminated with exits = propagated_exits }
  | Some post_store ->
      let post_store =
        match (loop.schedule, ctx.charges) with
        | Concurrent, Some tracker when not ctx.is_ghost ->
            Charges.spend_wait_for_tasks vc tracker post_store
        | _ -> post_store
      in
      Vc.emit_guard vc (Logic.disjunction (List.map fst all_exits));
      { fallthrough = Some post_store; exits = propagated_exits }

let run_iteration_body ~lower_statements (ctx : Places.context) iter_store ~prefix_vc
    ?(bindings = []) ~prepare stmts =
  let raw_vc, (body_out, prepared, check_back) =
    Vc.build (fun builder ->
        Vc.emit_block builder prefix_vc;
        let bind_vc, (bind_out : Places.outcome) =
          if bindings = [] then ([], Places.continue_with iter_store)
          else Vc.build (fun b -> lower_statements b ctx iter_store bindings)
        in
        Vc.emit_block builder bind_vc;
        match bind_out.fallthrough with
        | None -> (bind_out, None, fun _ _ -> ())
        | Some after_bind ->
            let prepared, check_back = prepare after_bind in
            let body_out : Places.outcome = lower_statements builder ctx after_bind stmts in
            let bind_guard = Vc.top_guards bind_vc in
            ( {
                Places.fallthrough = body_out.fallthrough;
                exits =
                  Places.append_exits bind_out.exits (Places.guard_exits bind_guard body_out.exits);
              },
              Some prepared,
              check_back ))
  in
  let fallthrough_guard = Vc.top_guards raw_vc in
  let body_vc = Vc.isolate_guards raw_vc in
  let back_edge_vc =
    Vc.build_block (fun builder ->
        Option.iter
          (fun store ->
            Vc.emit_scope builder (fun inner ->
                Vc.emit_guard inner fallthrough_guard;
                check_back inner store))
          body_out.fallthrough;
        List.iter
          (fun ({ path; store } : Places.exit_edge) ->
            Vc.emit_scope builder (fun inner ->
                Vc.emit_guard inner (Logic.conjunction path);
                check_back inner store))
          body_out.exits.continues)
  in
  (body_vc, fallthrough_guard, body_out, prepared, back_edge_vc)

let lower_while ~lower_statements ~lower_block vc (ctx : Places.context) (store : Store.t)
    ~(loop : Mir.loop) ~(condition : Mir.block) ~(body : Mir.block) ~(failed : Mir.statement list)
    ~(compared : Mir.compared option) : Places.outcome =
  let loop_location = Env.locate ctx.runner.env ctx.source loop.origin in
  let invariants, decreases = extract_clauses vc ctx loop in
  let allows_forever = allows_run_forever ctx in
  let modified_parts =
    Frame_analysis.collect_modified_parts ctx store
      [ condition; body; { statements = failed; value = None } ]
  in
  let started =
    start_loop ctx ~cost_store:store ~entry_store:store ~loop ~invariants ~modified_parts
      ~extra_before_vc:[] ~prepare_head:(fun builder havoced loop_costs ->
        ( havoced,
          havoced,
          Option.bind loop_costs (fun (_, lc) ->
              Loop_costs.declare_iterations builder ctx.runner lc),
          [],
          () ))
  in
  let cond_vc, (cond_out : Places.block_outcome) =
    Vc.build (fun builder -> lower_block builder ctx started.head_store condition)
  in
  match cond_out.value with
  | None -> (
      Vc.emit_block vc
        (started.before_head_defs_vc @ started.after_head_defs_vc @ Vc.isolate_guards cond_vc);
      let cond_leaving = { cond_out.exits with breaks = []; continues = [] } in
      let break_pairs =
        List.map
          (fun (e : Places.exit_edge) -> (Logic.conjunction e.path, e.store))
          cond_out.exits.breaks
      in
      match Places.merge_exit_stores break_pairs with
      | None -> { Places.terminated with exits = cond_leaving }
      | Some post_store ->
          Vc.emit_guard vc (Logic.disjunction (List.map fst break_pairs));
          { fallthrough = Some post_store; exits = cond_leaving })
  | Some (after_cond, cond_term) ->
      let head_measure_vc, head_measure =
        Vc.build (fun builder ->
            match decreases with
            | Some formulas ->
                Explicit (formulas, eval_measures builder ctx started.head_store formulas)
            | None when allows_forever -> Unmeasured
            | None -> (
                match
                  Option.bind compared (eval_compared ~lower_statements ctx started.head_store)
                with
                | Some term -> Compared (Option.get compared, term)
                | None -> Unmeasured))
      in
      let iter_bound_vc, iteration_bounds =
        Vc.build (fun builder ->
            compute_measure_bounds builder ~lower_statements ctx ~entry_store:store
              ~iterations:started.iterations head_measure)
      in
      let check_back_edge inner next_store =
        assert_invariants inner ctx next_store After_iteration invariants;
        Frame_analysis.assert_preserved_invariants inner ctx loop_location next_store
          started.preserved;
        check_termination_step inner ~lower_statements ctx ~loop_location ~allows_forever
          ~advance_for_decreases:(fun store -> (Logic.Boolean true, store))
          head_measure next_store
      in
      let body_vc, fallthrough_guard, body_out, _, back_edge_vc =
        run_iteration_body ~lower_statements ctx (Charges.spend_step after_cond) ~prefix_vc:[]
          ~prepare:(fun _ -> ((), check_back_edge))
          body.statements
      in
      let failed_vc, failed_out =
        Vc.build (fun builder -> lower_statements builder ctx after_cond failed)
      in
      let cond_guard = Vc.top_guards cond_vc in
      let body_out =
        {
          body_out with
          exits = Places.append_exits cond_out.exits (Places.guard_exits cond_guard body_out.exits);
        }
      in
      let cond_block_vc =
        if Places.has_exits cond_out.exits then Vc.isolate_guards cond_vc @ [ Vc.Guard cond_guard ]
        else cond_vc
      in
      finish_loop vc ctx ~loop started ~extra_after_head_vc:(iter_bound_vc @ cond_block_vc)
        ~iteration_bounds ~leave_mode:Uncounted ~has_more:cond_term ~iter_prefix_vc:head_measure_vc
        ~body_vc ~fallthrough_guard ~body_out ~step_cost_vc:[] ~back_edge_vc ~failed_vc
        ~failed_exits:(Places.guard_exits cond_guard failed_out.exits)
        ~normal_exit:
          (Option.map (fun store -> (Logic.not_ cond_term, store)) failed_out.fallthrough)
        ~advance_for_cost:Fun.id ~restore_visited:Fun.id
