type t

val enter :
  State.symbolic_state ->
  entry:State.symbolic_state ->
  Mir.loop_clause list ->
  changed:State.changed_part list ->
  t

val declare_iterations : State.symbolic_state -> t -> Logic.term option
val enter_head : State.symbolic_state -> t -> iterations:Logic.term option -> State.symbolic_state
val spend_step : State.symbolic_state -> State.symbolic_state

val check_iterations :
  Source.origin ->
  State.symbolic_state ->
  t ->
  iterations:Logic.term option ->
  iteration_bounds:Logic.term list ->
  inside:State.symbolic_state ->
  ends:State.symbolic_state list ->
  breaks:State.symbolic_state list ->
  unit

val leave :
  clause_at:State.symbolic_state ->
  State.symbolic_state ->
  t ->
  iterations:Logic.term option ->
  most:Logic.term list ->
  State.symbolic_state

val leave_counted :
  Query.t ->
  clause_at:State.symbolic_state ->
  State.symbolic_state ->
  t ->
  iterations:Logic.term option ->
  most:Logic.term list ->
  count:Logic.term ->
  since:Query.mark ->
  State.symbolic_state
