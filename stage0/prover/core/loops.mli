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

val allows_run_forever : Places.context -> bool

val extract_clauses :
  Vc.builder -> Places.context -> Mir.loop -> Mir.formula list * Mir.formula list option

val assert_invariants :
  Vc.builder -> Places.context -> Store.t -> Catalog.Prover.moment -> Mir.formula list -> unit

val eval_measures : Vc.builder -> Places.context -> Store.t -> Mir.formula list -> Logic.term list

val compute_measure_bounds :
  Vc.builder ->
  lower_statements:(Vc.builder -> Places.context -> Store.t -> Mir.statement list -> Places.outcome) ->
  Places.context ->
  entry_store:Store.t ->
  iterations:Logic.term option ->
  measure_kind ->
  Logic.term list

val check_termination_step :
  Vc.builder ->
  lower_statements:(Vc.builder -> Places.context -> Store.t -> Mir.statement list -> Places.outcome) ->
  Places.context ->
  loop_location:Obligation.location ->
  allows_forever:bool ->
  advance_for_decreases:(Store.t -> Logic.term * Store.t) ->
  measure_kind ->
  Store.t ->
  unit

val make_prefix_equal_axiom :
  string ->
  ?guard:Logic.term ->
  trigger:Logic.term ->
  Types.ty ->
  Logic.term ->
  Logic.term ->
  (Logic.term -> Logic.term) ->
  Logic.term

val lift_bound_assumptions :
  Logic.symbol -> in_bounds:Logic.term -> nonempty:Logic.term -> Logic.term list -> Logic.term list

val start_loop :
  ?holds_parts:(Locals.local * string list) list ->
  Places.context ->
  cost_store:Store.t ->
  entry_store:Store.t ->
  loop:Mir.loop ->
  invariants:Mir.formula list ->
  modified_parts:(Locals.local * string list) list ->
  extra_before_vc:Vc.block ->
  prepare_head:
    (Vc.builder ->
    Store.t ->
    (Charges.tracker * Loop_costs.t) option ->
    Store.t * Store.t * Logic.term option * Vc.block * 'extra) ->
  'extra started_loop

val run_iteration_body :
  lower_statements:(Vc.builder -> Places.context -> Store.t -> Mir.statement list -> Places.outcome) ->
  Places.context ->
  Store.t ->
  prefix_vc:Vc.block ->
  ?bindings:Mir.statement list ->
  prepare:(Store.t -> 'prepared * (Vc.builder -> Store.t -> unit)) ->
  Mir.statement list ->
  Vc.block * Logic.term * Places.outcome * 'prepared option * Vc.block

val finish_loop :
  ?failed_exits:Places.exits ->
  Vc.builder ->
  Places.context ->
  loop:Mir.loop ->
  'extra started_loop ->
  extra_after_head_vc:Vc.block ->
  iteration_bounds:Logic.term list ->
  leave_mode:leave_mode ->
  has_more:Logic.term ->
  iter_prefix_vc:Vc.block ->
  body_vc:Vc.block ->
  fallthrough_guard:Logic.term ->
  body_out:Places.outcome ->
  step_cost_vc:Vc.block ->
  back_edge_vc:Vc.block ->
  failed_vc:Vc.block ->
  normal_exit:(Logic.term * Store.t) option ->
  advance_for_cost:(Store.t -> Store.t) ->
  restore_visited:(Store.t -> Store.t) ->
  Places.outcome

val lower_while :
  lower_statements:(Vc.builder -> Places.context -> Store.t -> Mir.statement list -> Places.outcome) ->
  lower_block:(Vc.builder -> Places.context -> Store.t -> Mir.block -> Places.block_outcome) ->
  Vc.builder ->
  Places.context ->
  Store.t ->
  loop:Mir.loop ->
  condition:Mir.block ->
  body:Mir.block ->
  failed:Mir.statement list ->
  compared:Mir.compared option ->
  Places.outcome
