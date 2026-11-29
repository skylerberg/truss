type visited_frame = {
  loop_location : Obligation.location;
  invariants : Mir.formula list;
  decreases : Mir.formula list option;
  allows_forever : bool;
  part_key : Locals.local;
  part_ty : Types.ty;
  visited_elem_ty : Types.ty;
  visited_ty : Types.ty;
  visited_sort : Logic.sort;
  empty_visited : Logic.term;
  entry_visited_vc : Vc.block;
  head_visited : Logic.term;
  head_len : Logic.term;
  head_len_fact : Logic.term;
  next_visited_for_cost : Logic.term;
  modified_parts : (Locals.local * string list) list;
  restore_visited : Store.t -> Store.t;
}

let step_visited_vc symbols frame ~next_visited = function
  | Some item ->
      Vc.assume_all
        (Sequences.make_append_axioms symbols frame.visited_elem_ty frame.head_visited next_visited
           item)
  | None ->
      Vc.assume
        (Logic.equal
           (Sequences.make_length frame.visited_elem_ty next_visited)
           (Logic.add frame.head_len (Logic.int 1)))

let make_back_edge ~lower_statements (ctx : Places.context) frame ~preserved
    ?(extra_check = fun _ _ -> ()) ~appended_item ~advance_for_invariants ~advance_for_decreases
    measure inner next_store =
  let next_visited = Symbols.fresh ctx.runner.symbols "visited.next" frame.visited_sort in
  let next_store = Store.with_visited next_store (Some next_visited) in
  Vc.emit_block inner (step_visited_vc ctx.runner.symbols frame ~next_visited appended_item);
  Loops.assert_invariants inner ctx
    (advance_for_invariants next_store)
    After_iteration frame.invariants;
  Frame_analysis.assert_preserved_invariants inner ctx frame.loop_location next_store preserved;
  extra_check inner next_store;
  Loops.check_termination_step inner ~lower_statements ctx ~loop_location:frame.loop_location
    ~allows_forever:frame.allows_forever ~advance_for_decreases measure next_store

let loop_mentions_visited (loop : Mir.loop) =
  let has_visited (formula : Mir.formula) =
    let seen = ref false in
    Mir.iter_formula
      (fun (stmt : Mir.statement) ->
        match stmt.kind with
        | Basic (Assign { value = Specification Visited; _ }) -> seen := true
        | _ -> ())
      formula;
    !seen
  in
  List.exists
    (function
      | Mir.Invariant formula -> has_visited formula
      | Decreases formulas -> List.exists has_visited formulas
      | Cost { bound = Order_of formula | At_most formula | Exactly formula; _ } ->
          has_visited formula)
    loop.clauses

let make_cursor_model_reader (ctx : Places.context) ~cursor ~cursor_ty ~visited_ty ~next_origin
    (loop : Mir.loop) =
  let env = ctx.runner.env in
  if not (loop_mentions_visited loop) then None
  else
    let model_trait : Types.trait_reference =
      { trait = Well_known.make_path Model; trait_arguments = []; associated = [] }
    in
    Option.map
      (fun _ ->
        let model_callee =
          Callee.resolve env ctx.substitution
            (Core.Trait_method
               {
                 trait = model_trait;
                 name = "model";
                 evidence = Bound;
                 self_type = cursor_ty;
                 instantiation = { type_arguments = []; capability_arguments = [] };
               })
            ~lends:None ~uses:Types.no_capabilities
        in
        fun builder read_store ->
          let arg : Store.passed_arg =
            {
              position = 0;
              mode = Read;
              place = None;
              type_ = cursor_ty;
              declared_type = cursor_ty;
              term = Places.read_place builder ctx read_store cursor;
            }
          in
          snd
            (Calls.apply builder
               { ctx with is_ghost = true; charges = None }
               read_store ~origin:next_origin ~result_type:visited_ty
               ~declared_result_type:visited_ty model_callee [ arg ]))
      (Encoding.find_impl env model_trait cursor_ty)

let states_only_amortized (callee : Callee.t) =
  match callee.target with
  | Definition { contract = Some contract; _ } ->
      let costs =
        List.concat_map
          (fun (clauses : Contracts.clauses) -> clauses.costs)
          (Contracts.list_clause_sets contract)
      in
      List.exists
        (fun (cost : Mir.cost) ->
          cost.amortized
          && not
               (List.exists
                  (fun (other : Mir.cost) ->
                    (not other.amortized) && other.resource = cost.resource)
                  costs))
        costs
  | _ -> false

let lower_pull_for ~lower_statements vc (ctx : Places.context) (store : Store.t) frame
    ~(loop : Mir.loop) ~(bindings : Mir.block) ~(body : Mir.block) ~cursor ~(next : Mir.callee)
    ~next_origin : Places.outcome =
  let env = ctx.runner.env and symbols = ctx.runner.symbols in
  let seq_len term = Sequences.make_length frame.visited_elem_ty term in
  let cursor_ty = Encoding.compute_place_type env ctx.substitution ctx.infos cursor in
  let option_ty =
    Types.Named { path = Well_known.make_path Option; arguments = [ Types.Type frame.part_ty ] }
  in
  let init_model_vc, init_model_opt =
    match
      make_cursor_model_reader ctx ~cursor ~cursor_ty ~visited_ty:frame.visited_ty ~next_origin loop
    with
    | None -> ([], None)
    | Some read_model ->
        let init_vc, init_model = Vc.build (fun builder -> read_model builder store) in
        (init_vc, Some (read_model, init_model))
  in
  let next_callee = Callee.resolve env ctx.substitution next.target ~lends:None ~uses:next.uses in
  let holds_parts =
    if states_only_amortized next_callee then frame.modified_parts
    else Frame_analysis.collect_modified_parts ctx store [ bindings; body ]
  in
  let started =
    Loops.start_loop ctx ~cost_store:store
      ~entry_store:(Store.with_visited store (Some frame.empty_visited))
      ~loop ~invariants:frame.invariants ~modified_parts:frame.modified_parts ~holds_parts
      ~extra_before_vc:(init_model_vc @ frame.entry_visited_vc)
      ~prepare_head:(fun builder havoced loop_costs ->
        let head_store = Store.with_visited havoced (Some frame.head_visited) in
        Vc.emit_assumes builder
          [ frame.head_len_fact; Logic.less_equal (Logic.int 0) frame.head_len ];
        let head_model_vc, head_model_info =
          match init_model_opt with
          | None -> ([], None)
          | Some (read_model, init_model) ->
              let hvc, head_model = Vc.build (fun hb -> read_model hb head_store) in
              let init_len = seq_len init_model and head_m_len = seq_len head_model in
              ( hvc
                @ Vc.assume_all
                    [
                      Logic.(
                        less_equal (int 0) frame.head_len &&& less_equal frame.head_len init_len);
                      Logic.equal (Logic.add frame.head_len head_m_len) init_len;
                      Loops.make_prefix_equal_axiom "cursor.visited" ~trigger:frame.head_visited
                        frame.visited_elem_ty frame.head_visited frame.head_len
                        (Sequences.make_at frame.visited_elem_ty init_model);
                      Loops.make_prefix_equal_axiom "cursor.remaining" ~trigger:head_model
                        frame.visited_elem_ty head_model head_m_len (fun pos ->
                          Sequences.make_at frame.visited_elem_ty init_model
                            (Logic.add frame.head_len pos));
                      Sequence_theory.make_extensionality symbols frame.visited_elem_ty
                        frame.head_visited init_model;
                    ],
                Some (read_model, init_model, head_model) )
        in
        ( head_store,
          head_store,
          Option.map (fun _ -> frame.head_len) loop_costs,
          head_model_vc,
          head_model_info ))
  in
  let pre_next_measure_vc, pre_next_measure =
    Vc.build (fun builder ->
        match frame.decreases with
        | Some formulas ->
            Loops.Explicit (formulas, Loops.eval_measures builder ctx started.head_store formulas)
        | None when Types.may_use (Built_in Run_forever) next_callee.uses -> Unmeasured
        | None -> Terminating)
  in
  let iter_bound_vc, iteration_bounds =
    Vc.build (fun builder ->
        Loops.compute_measure_bounds builder ~lower_statements ctx ~entry_store:store
          ~iterations:started.iterations pre_next_measure)
  in
  let next_vc, (after_next, option_term) =
    Vc.build (fun builder ->
        let cursor_term = Places.read_place builder ctx started.head_store cursor in
        let arg : Store.passed_arg =
          {
            position = 0;
            mode = Mut;
            place = Some cursor;
            type_ = cursor_ty;
            declared_type = cursor_ty;
            term = cursor_term;
          }
        in
        Option.iter
          (fun term ->
            match
              Termination.check_call term ~origin:next_origin next_callee [ (0, cursor_term) ]
            with
            | [] ->
                Vc.emit_block builder
                  (Termination.check_call term ~origin:loop.origin next_callee [ (0, cursor_term) ])
            | term_vc -> Vc.emit_block builder term_vc)
          ctx.termination;
        Calls.apply builder ctx started.head_store ~origin:next_origin ~result_type:option_ty
          ~declared_result_type:option_ty next_callee [ arg ])
  in
  let has_more = Logic.Is (Encoding.make_constructor_symbol option_ty (Some "Some"), option_term) in
  let some_field =
    match Option.bind (Encoding.find_constructors env option_ty) (List.assoc_opt (Some "Some")) with
    | Some ((field, _) :: _) -> field
    | _ -> "value"
  in
  let pulled_part = Encoding.select_field env option_ty (Some "Some") some_field option_term in
  let after_next_model_vc =
    match started.extra with
    | None -> []
    | Some (read_model, init_model, head_model) ->
        Vc.build_block (fun builder ->
            let head_m_len = seq_len head_model in
            let after_model = read_model builder after_next in
            let after_m_len = seq_len after_model in
            let tail_matches =
              Loops.make_prefix_equal_axiom "cursor.order" ~trigger:after_model
                frame.visited_elem_ty after_model after_m_len (fun idx ->
                  Sequences.make_at frame.visited_elem_ty head_model (Logic.add idx (Logic.int 1)))
            in
            let order_holds =
              Logic.(
                has_more
                ==> (less (int 0) head_m_len
                    &&& equal pulled_part
                          (Sequences.make_at frame.visited_elem_ty head_model (int 0))
                    &&& equal (add after_m_len (int 1)) head_m_len
                    &&& tail_matches)
                &&& (not_ has_more ==> equal head_m_len (int 0)))
            in
            Vc.emit_assert builder
              (Vc.make_check frame.loop_location Visited_out_of_order order_holds);
            Vc.emit_assume builder
              (Loops.make_prefix_equal_axiom "cursor.done" ~guard:(Logic.not_ has_more)
                 ~trigger:init_model frame.visited_elem_ty frame.head_visited (seq_len init_model)
                 (Sequences.make_at frame.visited_elem_ty init_model)))
  in
  let pulled_valid_vc =
    Vc.assume (Encoding.make_in_range frame.part_ty pulled_part)
    @ Vc.assume (Validity_theory.make_valid_term env frame.part_ty pulled_part)
  in
  let iter_store =
    Charges.spend_step
      (Store.note_valid
         (Store.bind after_next frame.part_key frame.part_ty pulled_part)
         frame.part_ty pulled_part)
  in
  let body_vc, fallthrough_guard, body_out, _, back_edge_vc =
    Loops.run_iteration_body ~lower_statements ctx iter_store ~prefix_vc:pulled_valid_vc
      ~bindings:bindings.statements
      ~prepare:(fun _ ->
        ( (),
          make_back_edge ~lower_statements ctx frame ~preserved:started.preserved
            ~appended_item:(Some pulled_part) ~advance_for_invariants:Fun.id
            ~advance_for_decreases:(fun target_store -> (Logic.Boolean true, target_store))
            pre_next_measure ))
      body.statements
  in
  let step_cost_vc =
    if started.loop_costs_opt = None then []
    else step_visited_vc symbols frame ~next_visited:frame.next_visited_for_cost (Some pulled_part)
  in
  Loops.finish_loop vc ctx ~loop started
    ~extra_after_head_vc:(iter_bound_vc @ pre_next_measure_vc @ next_vc @ after_next_model_vc)
    ~iteration_bounds ~leave_mode:Uncounted ~has_more ~iter_prefix_vc:[] ~body_vc ~fallthrough_guard
    ~body_out ~step_cost_vc ~back_edge_vc ~failed_vc:[]
    ~normal_exit:(Some (Logic.not_ has_more, after_next))
    ~advance_for_cost:(fun target_store ->
      Store.with_visited target_store (Some frame.next_visited_for_cost))
    ~restore_visited:frame.restore_visited
