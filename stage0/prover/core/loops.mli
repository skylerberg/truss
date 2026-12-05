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

val keep_holding_clauses :
  State.environment -> Query.t -> Mir.loop_clause list -> Mir.loop_clause list

val run_while_loop : State.symbolic_state -> while_loop -> State.symbolic_state option
val run_for_loop : State.symbolic_state -> for_loop -> State.symbolic_state option
