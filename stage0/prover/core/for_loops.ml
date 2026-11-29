let read_range_bounds ~lower_block vc (ctx : Places.context) (store : Store.t) ~part_ty ~elements
    ~start ~stop ~inclusive =
  let after_count, count_value =
    match elements with
    | Some { Mir.count; _ } -> (
        match (lower_block vc ctx store count : Places.block_outcome).value with
        | Some (after, term) -> (after, Some term)
        | None -> (store, None))
    | None -> (store, None)
  in
  let start_term = Places.read_operand vc ctx after_count start in
  let stop_term = Option.value count_value ~default:(Places.read_operand vc ctx after_count stop) in
  let raw =
    Logic.normalize_linear
      (Encoding.count_values part_ty ~low:start_term ~high:stop_term ~inclusive)
  in
  let total_count =
    match raw with
    | Logic.Integer value -> Logic.Integer (Z.max Z.zero value)
    | _ -> Logic.ite (Logic.less raw (Logic.int 0)) (Logic.int 0) raw
  in
  (after_count, start_term, stop_term, total_count, Encoding.offset_value part_ty ~low:start_term)

let lower_quantified_range ~lower_statements ~lower_block vc (ctx : Places.context)
    (store : Store.t) ~quantifier ~decides ~part_key ~part_ty ~elements ~start ~stop ~inclusive
    ~(bindings : Mir.block) ~(body : Mir.block) : Places.outcome =
  let env = ctx.runner.env and symbols = ctx.runner.symbols in
  let after_count, start_term, stop_term, total_count, _ =
    read_range_bounds ~lower_block vc ctx store ~part_ty ~elements ~start ~stop ~inclusive
  in
  let mark = Symbols.mark symbols in
  let idx_var = Symbols.fresh_constant symbols "q_idx" Logic.Int in
  let idx = Logic.Symbol idx_var in
  let in_bounds = Encoding.make_in_values part_ty idx ~low:start_term ~high:stop_term ~inclusive in
  let q_store = Store.note_valid (Store.bind after_count part_key part_ty idx) part_ty idx in
  let decides_key = Locals.make_key ctx.infos decides in
  let decides_ty = Encoding.substitute_type env ctx.substitution ctx.infos.(decides).type_ in
  let q_ctx = { ctx with bound_vars = idx_var :: ctx.bound_vars } in
  let iter_vc, (holds, q_after_store) =
    Symbols.with_binders symbols
      [ (idx_var, Logic.Int) ]
      (fun () ->
        Vc.build (fun builder ->
            match
              (lower_statements builder q_ctx q_store bindings.statements : Places.outcome)
                .fallthrough
            with
            | Some after_bind -> (
                match
                  (lower_statements builder q_ctx after_bind body.statements : Places.outcome)
                    .fallthrough
                with
                | Some after_body ->
                    ( Option.value
                        (Locals.find_opt decides_key after_body.locals)
                        ~default:(Logic.Boolean (quantifier = Language.Quantifier.Forall)),
                      after_body )
                | None -> (Symbols.fresh symbols "diverged" Logic.Bool, after_bind))
            | None -> (Symbols.fresh symbols "diverged" Logic.Bool, q_store)))
  in
  Vc.emit_scope vc (fun inner ->
      Vc.emit_guard inner in_bounds;
      Vc.emit_assume inner (Encoding.make_in_range part_ty idx);
      Vc.emit_block inner iter_vc);
  let after_count =
    if after_count.costs.spent = [] || ctx.is_ghost then after_count
    else
      Store.spend after_count (fun counter ->
          let spent =
            Costs.since
              ~start:(Store.lookup_spent after_count counter)
              (Store.lookup_spent q_after_store counter)
          in
          if Symbols.mentions_fresh_since mark spent || Logic.mentions [ idx_var ] spent then
            Charges.declare_unknown_amount vc symbols counter
          else
            match counter.counting with
            | Units ->
                Logic.add
                  (Logic.multiply (Logic.at_least_zero total_count) (Logic.add spent (Logic.int 1)))
                  (Logic.int 1)
            | At_most | Exactly ->
                if spent = Costs.zero then Costs.zero
                else Charges.declare_unknown_amount vc symbols counter)
  in
  let iter_assumptions = Vc.export_assumptions ~include_asserts:true iter_vc in
  Vc.emit_assumes vc
    (Loops.lift_bound_assumptions idx_var ~in_bounds
       ~nonempty:(Logic.less (Logic.int 0) total_count)
       iter_assumptions);
  let result_term =
    match quantifier with
    | Language.Quantifier.Forall ->
        Logic.forall ([ (idx_var, Logic.Int) ], Logic.( ==> ) in_bounds holds)
    | Exists -> Logic.Exists ([ (idx_var, Logic.Int) ], Logic.( &&& ) in_bounds holds)
  in
  let scoped_facts = List.filter (fun fact -> Logic.mentions [ idx_var ] fact) iter_assumptions in
  if scoped_facts <> [] then Vc.emit_note vc (Quantifier_facts (result_term, scoped_facts));
  Places.continue_with (Store.bind after_count decides_key decides_ty result_term)

let split_at_lend lent statements =
  let rec scan prefix = function
    | [] -> (List.rev prefix, [])
    | ({ kind = Basic (Lend { part; _ }); _ } as stmt : Mir.statement) :: rest when part = lent ->
        (List.rev (stmt :: prefix), rest)
    | stmt :: rest -> scan (stmt :: prefix) rest
  in
  scan [] statements

let build_range_prefix_facts ~lower_statements builder (ctx : Places.context)
    (frame : Cursor_loops.visited_frame) ~elements ~part_at ~element_prefix head_store =
  let env = ctx.runner.env and symbols = ctx.runner.symbols in
  match elements with
  | None ->
      [
        Loops.make_prefix_equal_axiom "range.visited" ~trigger:frame.head_visited
          frame.visited_elem_ty frame.head_visited frame.head_len part_at;
      ]
  | Some { Mir.collection; element; _ } -> (
      try
        let col_ty = Encoding.compute_place_type env ctx.substitution ctx.infos collection in
        let _, col_term = Vc.build (fun cb -> Places.read_place cb ctx head_store collection) in
        match Sequences.model_of env col_ty col_term with
        | Some (elem, model) ->
            [
              Loops.make_prefix_equal_axiom "range.visited" ~trigger:frame.head_visited elem
                frame.head_visited frame.head_len (Sequences.make_at elem model);
              Sequence_theory.make_extensionality symbols elem frame.head_visited model;
            ]
        | None ->
            let lent_facts =
              match element with
              | Lent_by_call lent when ctx.infos.(lent).kind <> Lent Mut ->
                  let pos_var = Symbols.fresh_name symbols "range.pos" in
                  let pos = Logic.Symbol pos_var in
                  let pos_in_bounds = Logic.(less_equal (int 0) pos &&& less pos frame.head_len) in
                  let pos_part = part_at pos in
                  let pos_store =
                    Store.note_valid
                      (Store.bind head_store frame.part_key frame.part_ty pos_part)
                      frame.part_ty pos_part
                  in
                  let ghost_ctx =
                    {
                      ctx with
                      is_ghost = true;
                      charges = None;
                      bound_vars = pos_var :: ctx.bound_vars;
                    }
                  in
                  let lent_vc, lent_term_opt =
                    Symbols.with_binders symbols
                      [ (pos_var, Logic.Int) ]
                      (fun () ->
                        Vc.build (fun lb ->
                            Option.bind
                              (lower_statements lb ghost_ctx pos_store element_prefix
                                : Places.outcome)
                                .fallthrough (fun after ->
                                Locals.find_opt (Locals.make_key ctx.infos lent) after.locals)))
                  in
                  List.iter (function Vc.Note note -> Vc.emit_note builder note | _ -> ()) lent_vc;
                  let lifted =
                    Loops.lift_bound_assumptions pos_var ~in_bounds:pos_in_bounds
                      ~nonempty:(Logic.less (Logic.int 0) frame.head_len)
                      (Vc.export_assumptions ~include_asserts:false lent_vc)
                  in
                  Option.fold ~none:lifted
                    ~some:(fun lent_term ->
                      Logic.forall
                        ( [ (pos_var, Logic.Int) ],
                          Logic.( ==> ) pos_in_bounds
                            (Logic.equal
                               (Sequences.make_at frame.visited_elem_ty frame.head_visited pos)
                               lent_term) )
                      :: lifted)
                    lent_term_opt
              | _ -> []
            in
            let ext_facts =
              match
                Sequence_theory.find_model_function env symbols col_ty ~model:frame.visited_ty
              with
              | Some model_fn ->
                  [
                    Sequence_theory.make_extensionality symbols frame.visited_elem_ty
                      frame.head_visited (model_fn col_term);
                  ]
              | None -> []
            in
            lent_facts @ ext_facts
      with Env.Unsupported _ -> [])

let lower_range_for ~lower_statements ~lower_block vc (ctx : Places.context) (store : Store.t)
    (frame : Cursor_loops.visited_frame) ~(loop : Mir.loop) ~elements ~(bindings : Mir.block)
    ~(body : Mir.block) ~start ~stop ~inclusive : Places.outcome =
  let bounds_vc, (after_count, _, stop_term, total_count, part_at) =
    Vc.build (fun builder ->
        read_range_bounds ~lower_block builder ctx store ~part_ty:frame.part_ty ~elements ~start
          ~stop ~inclusive)
  in
  let element_prefix, loop_body_stmts =
    match elements with
    | Some { Mir.element = Lent_by_call lent; _ } ->
        let prefix, rest = split_at_lend lent body.statements in
        (bindings.statements @ prefix, rest)
    | _ -> (bindings.statements, body.statements)
  in
  let bind_index base_store idx =
    let part_term = part_at idx in
    let bound =
      Store.note_valid
        (Store.bind base_store frame.part_key frame.part_ty part_term)
        frame.part_ty part_term
    in
    if elements <> None then bound
    else
      Option.value
        (snd (Vc.build (fun builder -> lower_statements builder ctx bound bindings.statements)))
          .Places.fallthrough
        ~default:bound
  in
  let collection_is_modified =
    match elements with
    | Some { Mir.collection; _ } ->
        let roots = List.map fst frame.modified_parts in
        List.exists
          (fun (_, (resolved : Mir.place)) ->
            match resolved.root with
            | Local local -> List.mem (Locals.make_key ctx.infos local) roots
            | _ -> false)
          (Places.resolve_aliases ctx store collection)
    | None -> false
  in
  let started =
    Loops.start_loop ctx ~cost_store:after_count
      ~entry_store:
        (bind_index (Store.with_visited after_count (Some frame.empty_visited)) (Logic.int 0))
      ~loop ~invariants:frame.invariants ~modified_parts:frame.modified_parts
      ~extra_before_vc:(bounds_vc @ frame.entry_visited_vc)
      ~prepare_head:(fun builder havoced loop_costs ->
        let head_store = Store.with_visited havoced (Some frame.head_visited) in
        let col_facts =
          build_range_prefix_facts ~lower_statements builder ctx frame ~elements ~part_at
            ~element_prefix head_store
        in
        let head_count_assumes =
          match elements with
          | Some { count; _ } when collection_is_modified -> (
              let count_vc, count_out = Vc.build (fun cb -> lower_block cb ctx head_store count) in
              match count_out.Places.value with
              | Some (_, head_stop) ->
                  Vc.export_assumptions ~include_asserts:true count_vc
                  @ [ Logic.equal head_stop stop_term ]
              | None -> [])
          | _ -> []
        in
        Vc.emit_assumes builder
          ([
             frame.head_len_fact;
             Logic.(less_equal (int 0) frame.head_len &&& less_equal frame.head_len total_count);
           ]
          @ col_facts @ head_count_assumes);
        ( head_store,
          bind_index head_store frame.head_len,
          Option.map (fun _ -> frame.head_len) loop_costs,
          [],
          () ))
  in
  let current_part = part_at frame.head_len and has_more = Logic.less frame.head_len total_count in
  let iter_store =
    Charges.spend_step
      (Store.note_valid
         (Store.bind started.head_store frame.part_key frame.part_ty current_part)
         frame.part_ty current_part)
  in
  let advance_for_invariants target_store =
    bind_index target_store (Logic.add frame.head_len (Logic.int 1))
  in
  let advance_for_decreases target_store =
    ( Logic.less (Logic.add frame.head_len (Logic.int 1)) total_count,
      advance_for_invariants target_store )
  in
  let count_unchanged_check inner next_store =
    match elements with
    | Some { count; _ } when collection_is_modified ->
        Option.iter
          (fun (_, after_stop) ->
            Vc.emit_assert inner
              (Vc.make_check frame.loop_location Element_count_changes
                 (Logic.equal after_stop stop_term)))
          (lower_block inner ctx next_store count).Places.value
    | _ -> ()
  in
  let body_vc, fallthrough_guard, body_out, prepared_opt, back_edge_vc =
    Loops.run_iteration_body ~lower_statements ctx iter_store ~prefix_vc:[] ~bindings:element_prefix
      ~prepare:(fun after_bind ->
        let appended_item =
          match elements with
          | Some { element = Lent_by_call local; _ } ->
              Locals.find_opt (Locals.make_key ctx.infos local) after_bind.locals
          | Some { element = Sequence_element { place; _ }; _ } ->
              Some (snd (Vc.build (fun builder -> Places.read_place builder ctx after_bind place)))
          | None -> Some current_part
        in
        let measure_vc, measure =
          Vc.build (fun builder ->
              match frame.decreases with
              | Some formulas ->
                  Loops.Explicit (formulas, Loops.eval_measures builder ctx after_bind formulas)
              | None -> Terminating)
        in
        ( (appended_item, measure_vc),
          Cursor_loops.make_back_edge ~lower_statements ctx frame ~preserved:started.preserved
            ~extra_check:count_unchanged_check ~appended_item ~advance_for_invariants
            ~advance_for_decreases measure ))
      loop_body_stmts
  in
  let appended_item, measure_vc = Option.value prepared_opt ~default:(None, []) in
  let step_cost_vc =
    if started.loop_costs_opt = None then []
    else
      Cursor_loops.step_visited_vc ctx.runner.symbols frame
        ~next_visited:frame.next_visited_for_cost appended_item
  in
  let loop_facts =
    Vc.export_assumptions ~include_asserts:true
      (started.before_head_defs_vc @ started.after_head_defs_vc)
  in
  Loops.finish_loop vc ctx ~loop started ~extra_after_head_vc:[] ~iteration_bounds:[ total_count ]
    ~leave_mode:(Counted { total_count; head_count = frame.head_len; loop_facts })
    ~has_more
    ~iter_prefix_vc:(Vc.assume (Encoding.make_in_range frame.part_ty current_part) @ measure_vc)
    ~body_vc ~fallthrough_guard ~body_out ~step_cost_vc ~back_edge_vc ~failed_vc:[]
    ~normal_exit:(Some (Logic.not_ has_more, started.head_store))
    ~advance_for_cost:(fun target_store ->
      advance_for_invariants (Store.with_visited target_store (Some frame.next_visited_for_cost)))
    ~restore_visited:frame.restore_visited

let lower_for ~lower_statements ~lower_block vc (ctx : Places.context) (store : Store.t)
    ~(loop : Mir.loop) ~(iteration : Mir.iteration) ~(part : Mir.local)
    ~(elements : Mir.elements option) ~(bindings : Mir.block) ~(body : Mir.block) : Places.outcome =
  let env = ctx.runner.env and symbols = ctx.runner.symbols in
  let part_ty = Encoding.substitute_type env ctx.substitution ctx.infos.(part).type_ in
  let part_key = Locals.make_key ctx.infos part in
  match (iteration, loop.quantified) with
  | Range { start; stop; inclusive }, Some { quantifier; decides } ->
      lower_quantified_range ~lower_statements ~lower_block vc ctx store ~quantifier ~decides
        ~part_key ~part_ty ~elements ~start ~stop ~inclusive ~bindings ~body
  | _ -> (
      let invariants, decreases = Loops.extract_clauses vc ctx loop in
      let visited_elem_ty =
        match elements with
        | Some { element = Lent_by_call local; _ } ->
            Encoding.substitute_type env ctx.substitution ctx.infos.(local).type_
        | Some { element = Sequence_element { place; _ }; _ } ->
            Encoding.compute_place_type env ctx.substitution ctx.infos place
        | None -> part_ty
      in
      let visited_ty = Encoding.make_sequence_type visited_elem_ty in
      let visited_sort = Encoding.sort_of visited_ty in
      let empty_visited = Symbols.fresh symbols "visited.empty" visited_sort in
      let head_visited = Symbols.fresh symbols "visited.head" visited_sort in
      let head_len = Symbols.fresh symbols "visited.index" Logic.Int in
      let extra_modified =
        match iteration with
        | Pull { cursor; _ } ->
            List.filter_map
              (fun (_, (resolved : Mir.place)) ->
                match resolved.root with
                | Local local ->
                    Some
                      (Locals.make_key ctx.infos local, Mir.list_leading_fields resolved.projections)
                | Constant _ | Literal _ -> None)
              (Places.resolve_aliases ctx store cursor)
        | Range _ -> []
      in
      let frame : Cursor_loops.visited_frame =
        {
          loop_location = Env.locate env ctx.source loop.origin;
          invariants;
          decreases;
          allows_forever = Loops.allows_run_forever ctx;
          part_key;
          part_ty;
          visited_elem_ty;
          visited_ty;
          visited_sort;
          empty_visited;
          entry_visited_vc =
            Vc.assume_all
              [
                Logic.equal (Sequences.make_length visited_elem_ty empty_visited) (Logic.int 0);
                Sequences.make_empty_sum_axiom symbols visited_elem_ty empty_visited;
              ];
          head_visited;
          head_len;
          head_len_fact = Logic.equal (Sequences.make_length visited_elem_ty head_visited) head_len;
          next_visited_for_cost = Symbols.fresh symbols "visited.step" visited_sort;
          modified_parts =
            ((part_key, []) :: extra_modified)
            @ Frame_analysis.collect_modified_parts ctx store [ bindings; body ];
          restore_visited = (fun target_store -> Store.with_visited target_store store.visited);
        }
      in
      match iteration with
      | Range { start; stop; inclusive } ->
          lower_range_for ~lower_statements ~lower_block vc ctx store frame ~loop ~elements
            ~bindings ~body ~start ~stop ~inclusive
      | Pull { cursor; next; next_origin } ->
          Cursor_loops.lower_pull_for ~lower_statements vc ctx store frame ~loop ~bindings ~body
            ~cursor ~next ~next_origin)
