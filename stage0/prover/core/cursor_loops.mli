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

val step_visited_vc :
  Symbols.t -> visited_frame -> next_visited:Logic.term -> Logic.term option -> Vc.block

val make_back_edge :
  lower_statements:(Vc.builder -> Places.context -> Store.t -> Mir.statement list -> Places.outcome) ->
  Places.context ->
  visited_frame ->
  preserved:(Locals.local * Types.ty * Catalog.Prover.value * Logic.term) list ->
  ?extra_check:(Vc.builder -> Store.t -> unit) ->
  appended_item:Logic.term option ->
  advance_for_invariants:(Store.t -> Store.t) ->
  advance_for_decreases:(Store.t -> Logic.term * Store.t) ->
  Loops.measure_kind ->
  Vc.builder ->
  Store.t ->
  unit

val lower_pull_for :
  lower_statements:(Vc.builder -> Places.context -> Store.t -> Mir.statement list -> Places.outcome) ->
  Vc.builder ->
  Places.context ->
  Store.t ->
  visited_frame ->
  loop:Mir.loop ->
  bindings:Mir.block ->
  body:Mir.block ->
  cursor:Mir.place ->
  next:Mir.callee ->
  next_origin:Core.origin ->
  Places.outcome
