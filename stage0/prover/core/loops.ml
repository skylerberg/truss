type loop_start = { costs : Loop_costs.t; preserved : Kernel.preserved_validity }

type while_loop = {
  while_at : Source.origin;
  while_clauses : Mir.loop_clause list;
  changed : State.changed_part list;
  bind_parts : State.symbolic_state -> State.symbolic_state;
  test : State.symbolic_state -> (State.symbolic_state * Logic.term) option;
  run_body : State.symbolic_state -> State.symbolic_state list * State.symbolic_state list;
  on_failure : State.symbolic_state -> State.symbolic_state option;
  measure_operands :
    (Language.Comparison.t * (State.symbolic_state -> Logic.term * Logic.term)) option;
}

type iterable =
  | Over_range of { low : Logic.term; high : Logic.term; inclusive : bool }
  | Over_cursor of {
      cursor : State.passed_place;
      cursor_type : Types.ty;
      next : Callee.t;
      next_origin : Source.origin;
    }

type for_loop = {
  for_at : Source.origin;
  for_clauses : Mir.loop_clause list;
  iterable : iterable;
  element_type : Types.ty;
  lent_element : Types.ty option;
  invariant_count : (State.symbolic_state -> Logic.term) option;
  collection : (State.symbolic_state -> Types.ty * Logic.term) option;
  element_call : (State.symbolic_state -> Logic.term) option;
  bind_element : State.symbolic_state -> Logic.term -> State.symbolic_state;
  compute_changed_in : State.symbolic_state -> State.changed_part list;
  run_body :
    State.symbolic_state -> Logic.term -> State.symbolic_state list * State.symbolic_state list;
  bind_parts : State.symbolic_state -> State.symbolic_state;
}

let is_valid_index index bound = Logic.(less_equal (int 0) index &&& less index bound)

let find_clause_condition : Mir.loop_clause -> Types.condition = function
  | Invariant { clause = invariant; _ } -> invariant.holds_when
  | Decreases (measure :: _) -> measure.holds_when
  | Decreases [] -> []
  | Cost cost -> cost.holds_when

let keep_holding_clauses (environment : State.environment) (query : Query.t)
    (clauses : Mir.loop_clause list) =
  List.filter
    (fun clause -> Conditions.holds_here environment query (find_clause_condition clause))
    clauses

let check_invariant ~moment (symbolic_state : State.symbolic_state) (invariant : Mir.formula) reason
    =
  let _, term =
    Validity.read_specification ~holds_when:invariant.holds_when symbolic_state invariant
  in
  Obligations.oblige_ghost_check ~holds_when:invariant.holds_when symbolic_state reason
    ~moment:(Some moment)
    ~written:
      ( invariant.origin,
        Loop_invariant { clause = Facts.quote symbolic_state.source invariant.origin; moment } )
    term

let check_loop_clauses (symbolic_state : State.symbolic_state) clauses ~moment =
  List.iter
    (fun (clause : Mir.loop_clause) ->
      match clause with
      | Invariant { clause = invariant; reason } ->
          check_invariant symbolic_state invariant reason ~moment
      | Decreases measures ->
          List.iter
            (fun (measure : Mir.formula) ->
              Validity.check_defined symbolic_state ~holds_when:measure.holds_when measure)
            measures
      | Cost _ -> ())
    clauses

let assume_invariants (symbolic_state : State.symbolic_state) clauses =
  List.iter
    (fun (invariant : Mir.formula) ->
      let _, term =
        Validity.read_specification (State.without_obligations symbolic_state) invariant
      in
      Facts.assume symbolic_state term)
    (Validity.list_invariants clauses)

let start_loop (symbolic_state : State.symbolic_state) ~entry clauses ~changed ~bind_parts
    ~prepare_head =
  check_loop_clauses entry clauses ~moment:On_entry;
  let costs = Loop_costs.enter symbolic_state ~entry clauses ~changed in
  let havocked, preserved = Kernel.havoc symbolic_state changed in
  let head, iterations, prepared = prepare_head (bind_parts havocked) costs in
  let head = Loop_costs.enter_head head costs ~iterations in
  assume_invariants head clauses;
  ({ costs; preserved }, head, iterations, prepared)

let finish_loop ?(with_through = Fun.id) ?(check_end = ignore) ?(finish_normal = Option.some)
    ?counted ?(restore_for_scope = false) (symbolic_state : State.symbolic_state) ~at clauses
    measure (start : loop_start) ~head ~(inside : State.symbolic_state) ~iterations
    ~iteration_bounds ~most ~ends ~breaks ~make_normal_exit =
  let location = Facts.locate symbolic_state at in
  Loop_costs.check_iterations at head start.costs ~iterations ~iteration_bounds ~inside
    ~ends:(List.map with_through ends) ~breaks:(List.map with_through breaks);
  List.iter
    (fun (end_ : State.symbolic_state) ->
      let through = with_through end_ in
      check_loop_clauses through clauses ~moment:After_iteration;
      Kernel.check_preserved_validity end_ location start.preserved;
      Termination.check_loop_measure through location measure;
      check_end end_)
    ends;
  let leave ~clause_at exit_state ~iterations ~count =
    match count with
    | Some (since, count) ->
        Loop_costs.leave_counted symbolic_state.query ~clause_at exit_state start.costs ~iterations
          ~most ~count ~since
    | None -> Loop_costs.leave ~clause_at exit_state start.costs ~iterations ~most
  in
  let normal_count = Option.map (fun (since, count, _) -> (since, count)) counted
  and break_count = Option.map (fun (since, _, count) -> (since, count)) counted in
  let normal =
    Option.bind (make_normal_exit ()) (fun exit_state ->
        finish_normal (leave ~clause_at:head exit_state ~iterations ~count:normal_count))
  in
  let next_iterations = Option.map (fun count -> Logic.add count (Logic.int 1)) iterations in
  let left =
    List.map
      (fun exit_state ->
        let left_at = with_through exit_state in
        leave ~clause_at:left_at left_at ~iterations:next_iterations ~count:break_count)
      breaks
  in
  let exits = Option.to_list normal @ left in
  if restore_for_scope then Kernel.leave_loop_scope ~outer:symbolic_state exits
  else Kernel.join_states exits

let assume_measure_progress (head : State.symbolic_state) ~iterations ~on_entry ~at_head =
  let last = Facts.declare_fresh head "last" Logic.Int in
  Facts.assume head
    Logic.(
      equal iterations (int 0)
      ==> less_equal at_head on_entry
      &&& (greater_equal iterations (int 1)
          ==> (less_equal (int 0) last
              &&& less_equal (add (subtract iterations (int 1)) last) on_entry
              &&& less at_head last)))

let declare_visited (symbolic_state : State.symbolic_state) element =
  let visited =
    Facts.declare_fresh symbolic_state "parts"
      (Encoding.sort_of (Encoding.make_sequence_type element))
  in
  Facts.assume symbolic_state
    Logic.(greater_equal (Models.make_sequence_length element visited) (int 0));
  visited

let declare_elements_so_far (head : State.symbolic_state) ~element ~collection ~count visited
    find_element_at =
  let symbol = Query.make_fresh_name head.query "position" in
  let position = Logic.Symbol symbol in
  let premise = is_valid_index position count in
  (match Models.index_sequence head.environment head.query element visited position with
  | Some earlier ->
      let _, same, with_facts =
        Models.run_under_binder (State.without_obligations head) symbol Logic.Int premise
          (fun inner -> Option.map (Logic.equal earlier) (find_element_at inner position))
      in
      Option.iter
        (fun same ->
          Facts.assume head
            (with_facts (Logic.forall ([ (symbol, Logic.Int) ], Logic.( ==> ) premise same))))
        same
  | None -> ());
  match collection with
  | Some read ->
      let collection_type, collected = read head in
      Option.iter
        (Values.assume_extensional head (Encoding.make_sequence_type element) visited)
        (Models.find_model head.environment head.query
           (Encoding.substitute_type head collection_type)
           collected ~element)
  | None -> ()

let names_visited (clauses : Mir.loop_clause list) =
  List.exists
    (function
      | Mir.Invariant { clause = invariant; _ } -> Contracts.mentions_visited invariant
      | Decreases measures -> List.exists Contracts.mentions_visited measures
      | Cost { bound = Order_of bound | At_most bound | Exactly bound; _ } ->
          Contracts.mentions_visited bound)
    clauses

let assume_visited_is_a_prefix (head : State.symbolic_state) ~element ~visited ~entry_model ~model =
  let length = Models.make_sequence_length element in
  let position = Query.make_fresh_name head.query "position" in
  let index = Logic.Symbol position in
  match
    ( Models.index_sequence head.environment head.query element visited index,
      Models.index_sequence head.environment head.query element entry_model index,
      Models.index_sequence head.environment head.query element model index,
      Models.index_sequence head.environment head.query element entry_model
        (Logic.add (length visited) index) )
  with
  | Some visited_value, Some entry_value, Some remaining_value, Some entry_value_ahead ->
      Facts.assume head
        Logic.(
          equal (add (length visited) (length model)) (length entry_model)
          &&& forall
                ( [ (position, Int) ],
                  is_valid_index index (length visited) ==> equal visited_value entry_value )
          &&& forall
                ( [ (position, Int) ],
                  is_valid_index index (length model) ==> equal remaining_value entry_value_ahead ));
      Values.assume_extensional head (Encoding.make_sequence_type element) visited entry_model
  | _ -> ()

let oblige_next_gives_the_model (after : State.symbolic_state) location ~element ~has_another
    ~pulled ~model ~model_after =
  let length = Models.make_sequence_length element in
  let position = Query.make_fresh_name after.query "position" in
  let index = Logic.Symbol position in
  match
    ( Models.index_sequence after.environment after.query element model (Logic.int 0),
      Models.index_sequence after.environment after.query element model_after index,
      Models.index_sequence after.environment after.query element model
        (Logic.add index (Logic.int 1)) )
  with
  | Some first, Some value_after, Some value_ahead ->
      Obligations.oblige after location Visited_out_of_order
        Logic.(
          has_another
          ==> (greater (length model) (int 0)
              &&& equal pulled first
              &&& equal (add (length model_after) (int 1)) (length model)
              &&& forall
                    ( [ (position, Int) ],
                      is_valid_index index (length model_after) ==> equal value_after value_ahead )
              )
          &&& (not_ has_another ==> equal (length model) (int 0)))
  | _ -> ()

let prove_cursor_loop ~(for_loop : for_loop) (symbolic_state : State.symbolic_state)
    (cursor_access : State.passed_place) (next : Callee.t) ~cursor_type ~next_origin =
  let location = Facts.locate symbolic_state for_loop.for_at in
  let clauses = for_loop.for_clauses in
  ignore (cursor_access.read symbolic_state);
  let element_type = Encoding.substitute_type symbolic_state for_loop.element_type in
  let find_model (at : State.symbolic_state) =
    if names_visited clauses then
      Models.find_model symbolic_state.environment symbolic_state.query
        (Encoding.substitute_type symbolic_state cursor_type)
        (cursor_access.read at) ~element:element_type
    else None
  in
  let entry_model = find_model symbolic_state in
  (match next.target with
  | Definition { trait_method = Some _; contract = Some _; _ } -> ()
  | Definition { trait_method = Some _; contract = None; _ } ->
      Facts.raise_unsupported location (Unreadable_cursor cursor_type)
  | Definition _ | Function_value | Intrinsic _ ->
      Facts.raise_bug "a loop over `%s` pulls no `Cursor`" (Types.show cursor_type));
  let option_type =
    Types.Named { path = Well_known.make_path Option; arguments = [ Types.Type element_type ] }
  in
  let pulling : Invocation.site = { origin = next_origin; type_ = option_type } in
  let measures = Termination.find_written_measures clauses in
  Termination.require_measure symbolic_state location ~loop:"a loop over a cursor"
    ~is_measured:(Option.is_some measures);
  let entry =
    State.with_visited symbolic_state
      (Some (Intrinsics.make_empty_sequence symbolic_state element_type))
  in
  let find_measured (at : State.symbolic_state) =
    Option.map (Termination.read_measures at) measures
  in
  let entry_measure =
    match find_measured entry with Some [ measured ] -> Some measured | _ -> None
  in
  let most =
    Option.map
      (fun measured -> Logic.at_least_zero (Logic.add measured (Logic.int 1)))
      entry_measure
    |> Option.to_list
  in
  let start, head, iterations, (before, count) =
    start_loop symbolic_state ~entry clauses ~changed:(for_loop.compute_changed_in symbolic_state)
      ~bind_parts:for_loop.bind_parts ~prepare_head:(fun head _ ->
        let before = declare_visited head element_type in
        let count = Models.make_sequence_length element_type before in
        let with_visited_head = State.with_visited head (Some before) in
        (match (entry_measure, find_measured with_visited_head) with
        | Some on_entry, Some [ at_head ] ->
            assume_measure_progress head ~iterations:count ~on_entry ~at_head
        | _ -> ());
        (match (entry_model, find_model head) with
        | Some entry_model, Some model ->
            assume_visited_is_a_prefix head ~element:element_type ~visited:before ~entry_model
              ~model
        | _ -> ());
        (with_visited_head, Some count, (before, count)))
  in
  let ended_mark = Query.mark symbolic_state.query in
  let cursor = cursor_access.read head in
  let after, pulled =
    match
      Calls.apply_call head pulling next ~through:None
        [
          {
            position = 0;
            mode = Language.Mode.Mut;
            origin = Some next_origin;
            passed_place = Some cursor_access;
            type_ = cursor_type;
            term = cursor;
            is_lent_capture = false;
          };
        ]
    with
    | Some applied -> applied
    | None -> Facts.raise_bug "`Cursor.next` did not return"
  in
  let some_variant = Some (Well_known.show_variant Option_some) in
  let has_another = Logic.Is (Encoding.make_constructor_symbol option_type some_variant, pulled) in
  let inside = State.restrict after has_another in
  let element =
    Values.project_field inside option_type some_variant
      (Well_known.show_field Option_some_value)
      element_type pulled
  in
  (match (find_model head, find_model after) with
  | Some model, Some model_after ->
      oblige_next_gives_the_model after location ~element:element_type ~has_another ~pulled:element
        ~model ~model_after
  | _ -> ());
  Validity.assume_valid inside element_type element;
  let through = Intrinsics.append_element inside element_type before element in
  let advance (target : State.symbolic_state) =
    let now = cursor_access.read after in
    let advanced, end_write = cursor_access.write target now in
    end_write advanced;
    State.copy_costs ~from:after advanced
  in
  let inside =
    State.with_visited
      (Loop_costs.spend_step (advance (State.restrict head has_another)))
      symbolic_state.visited
  in
  let ends, breaks = for_loop.run_body inside element in
  finish_loop symbolic_state ~at:for_loop.for_at clauses
    (Termination.read_loop_measure clauses ~head)
    start ~head ~inside ~iterations ~iteration_bounds:most ~most ~ends ~breaks
    ~with_through:(fun exit_state -> State.with_visited exit_state (Some through))
    ~counted:(ended_mark, count, Models.make_sequence_length element_type through)
    ~restore_for_scope:true
    ~make_normal_exit:(fun () ->
      Some
        (State.with_visited (advance (State.restrict head (Logic.not_ has_another))) (Some before)))

let prove_range_loop (symbolic_state : State.symbolic_state) (for_loop : for_loop) ~low ~high
    ~inclusive =
  let clauses = for_loop.for_clauses in
  let element =
    Encoding.substitute_type symbolic_state
      (Option.value for_loop.lent_element ~default:for_loop.element_type)
  in
  let over_positions = Option.is_some for_loop.lent_element in
  let ranged = if over_positions then Types.Integer else element in
  let find_element_at (at : State.symbolic_state) position =
    Option.map
      (fun element_of -> element_of (for_loop.bind_element at position))
      for_loop.element_call
  in
  let count = Logic.normalize_linear (Encoding.count_values ranged ~low ~high ~inclusive) in
  let entry =
    for_loop.bind_element
      (State.with_visited symbolic_state
         (Some (Intrinsics.make_empty_sequence symbolic_state element)))
      low
  in
  let start, head, iterations, (before, step_count, index) =
    start_loop symbolic_state ~entry clauses ~changed:(for_loop.compute_changed_in symbolic_state)
      ~bind_parts:for_loop.bind_parts ~prepare_head:(fun head _ ->
        let step_count = Facts.declare_fresh head "iterations" Logic.Int in
        Facts.assume head
          Logic.(less_equal (int 0) step_count &&& less_equal step_count (at_least_zero count));
        let before = declare_visited head element in
        Facts.assume head (Logic.equal (Models.make_sequence_length element before) step_count);
        (if not over_positions then
           let position = Query.make_fresh_name symbolic_state.query "index" in
           Option.iter
             (fun visited_index ->
               Facts.assume head
                 (Logic.forall
                    ( [ (position, Logic.Int) ],
                      Logic.(
                        is_valid_index (Symbol position) step_count
                        ==> equal visited_index
                              (Encoding.offset_value ranged ~low (Symbol position))) )))
             (Models.index_sequence symbolic_state.environment symbolic_state.query element before
                (Logic.Symbol position)));
        Option.iter
          (fun _ ->
            declare_elements_so_far head ~element ~collection:for_loop.collection ~count:step_count
              before find_element_at)
          for_loop.element_call;
        let index = Encoding.offset_value ranged ~low step_count in
        ( for_loop.bind_element (State.with_visited head (Some before)) index,
          Some step_count,
          (before, step_count, index) ))
  in
  let make_element_count_invariant (at : State.symbolic_state) =
    Option.map (fun count_of -> Logic.equal (count_of at) high) for_loop.invariant_count
  in
  Option.iter (Facts.assume head) (make_element_count_invariant (State.without_obligations head));
  let inside = State.restrict head (Logic.less step_count count) in
  let through =
    Intrinsics.append_element inside element before
      (if over_positions then
         match find_element_at (State.without_obligations inside) index with
         | Some lent -> lent
         | None -> Encoding.arrive inside "element" element
       else index)
  in
  let inside = Loop_costs.spend_step (State.with_visited inside symbolic_state.visited) in
  let ends, breaks = for_loop.run_body inside index in
  finish_loop symbolic_state ~at:for_loop.for_at clauses
    (Termination.read_loop_measure clauses ~head)
    start ~head ~inside ~iterations ~iteration_bounds:[ count ]
    ~most:[ Logic.at_least_zero count ]
    ~ends ~breaks
    ~with_through:(fun exit_state ->
      for_loop.bind_element
        (State.with_visited exit_state (Some through))
        (Encoding.offset_value ranged ~low (Logic.add step_count (Logic.int 1))))
    ~check_end:(fun end_ ->
      Option.iter
        (Obligations.oblige end_
           (Facts.locate symbolic_state for_loop.for_at)
           Element_count_changes)
        (make_element_count_invariant end_))
    ~restore_for_scope:true
    ~make_normal_exit:(fun () -> Some (State.restrict head (Logic.greater_equal step_count count)))

let run_for_loop (symbolic_state : State.symbolic_state) (for_loop : for_loop) =
  match for_loop.iterable with
  | Over_range { low; high; inclusive } ->
      prove_range_loop symbolic_state for_loop ~low ~high ~inclusive
  | Over_cursor { cursor; cursor_type; next; next_origin } ->
      prove_cursor_loop ~for_loop symbolic_state cursor next ~cursor_type ~next_origin

let run_while_loop (symbolic_state : State.symbolic_state) (loop : while_loop) =
  let clauses = loop.while_clauses in
  let start, head, iterations, () =
    start_loop symbolic_state ~entry:symbolic_state clauses ~changed:loop.changed
      ~bind_parts:loop.bind_parts ~prepare_head:(fun head costs ->
        (head, Loop_costs.declare_iterations head costs, ()))
  in
  let tested = loop.test head in
  let entered =
    Option.map
      (fun (at_condition, holds) -> Loop_costs.spend_step (State.restrict at_condition holds))
      tested
  in
  let ends, breaks =
    match entered with Some entered -> loop.run_body entered | None -> ([], [])
  in
  let inside = Option.value entered ~default:(State.restrict head (Logic.Boolean false)) in
  let measure =
    Termination.read_loop_measure
      ?implicit:(Termination.make_comparison_measure head loop.measure_operands)
      clauses ~head
  in
  Termination.require_measure head (Facts.locate head loop.while_at) ~loop:"a `while` loop"
    ~is_measured:(Option.is_some measure);
  let iteration_bounds =
    match
      ( Option.map
          (fun (measure : Termination.loop_measure) ->
            (measure.at_head, measure.read symbolic_state))
          measure,
        iterations )
    with
    | Some ([ at_head ], [ on_entry ]), Some iterations ->
        assume_measure_progress head ~iterations ~on_entry ~at_head;
        [ Logic.add on_entry (Logic.int 1) ]
    | _ -> []
  in
  finish_loop symbolic_state ~at:loop.while_at clauses measure start ~head ~inside ~iterations
    ~iteration_bounds ~most:(List.map Logic.at_least_zero iteration_bounds)
    ~ends ~breaks ~finish_normal:loop.on_failure ~make_normal_exit:(fun () ->
      Option.map
        (fun (at_condition, holds) -> State.restrict at_condition (Logic.not_ holds))
        tested)
