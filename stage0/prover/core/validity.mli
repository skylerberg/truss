type place_value = One of Logic.term | Run of Logic.term * Logic.term

val note_place :
  State.symbolic_state -> node:Mir.node -> origin:Source.origin -> place_value -> unit

val read_specification :
  ?holds_when:Types.condition ->
  State.symbolic_state ->
  Mir.formula ->
  State.symbolic_state * Logic.term

val check_defined : State.symbolic_state -> holds_when:Types.condition -> Mir.formula -> unit

val make_type_state :
  State.symbolic_state -> State.source -> Types.ty -> Logic.term -> State.symbolic_state

val find_type_clauses : State.environment -> Types.ty -> (State.source * Mir.type_clauses) option
val list_invariants : Mir.loop_clause list -> Mir.formula list
val has_invariants : State.environment -> Types.ty -> bool
val find_invariants : State.environment -> Types.ty -> (State.source * Mir.formula list) option

val make_validity :
  State.symbolic_state ->
  assuming:bool ->
  ?deep:bool ->
  ?includes_ranges:bool ->
  ?includes_part_predicates:bool ->
  Types.ty ->
  Logic.term ->
  Logic.term

val assume_valid :
  ?includes_part_predicates:bool -> State.symbolic_state -> Types.ty -> Logic.term -> unit

val is_known_valid : State.symbolic_state -> Types.ty -> Logic.term -> bool

val assume_valid_part :
  State.symbolic_state ->
  whole_type:Types.ty ->
  variant:string option ->
  whole:Logic.term ->
  Types.ty ->
  Logic.term ->
  unit

val assume_parts_valid : State.symbolic_state -> Types.ty -> Logic.term -> unit

val check_valid :
  State.symbolic_state ->
  Obligation.location ->
  Types.ty ->
  Logic.term ->
  deep:bool ->
  moment:Catalog.Prover.invariant_moment ->
  unit
