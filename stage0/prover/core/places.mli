type spec_state = {
  in_axiom : bool;
  result : Logic.term option;
  final_result : Logic.term option;
  binders : (Logic.symbol * Logic.sort * Logic.term) list;
  holds_when : Types.condition;
  evaluating_requires : Path.t list;
  limiting : Logic.symbol list;
  expected_sort : Logic.sort;
}

type context = {
  runner : Spec.runner;
  lambda_costs : Charges.lambda_costs;
  source : Env.source;
  substitution : Types.substitution;
  is_ghost : bool;
  spec : spec_state option;
  lambdas : Mir.body array;
  charges : Charges.tracker option;
  termination : Termination.t option;
  infos : Mir.local_info array;
  provided_mut : Mir.place list;
  bound_vars : Logic.symbol list;
}

type exit_edge = { path : Logic.term list; store : Store.t }
type return_exit = { edge : exit_edge; value : Logic.term option; origin : Core.origin }

type yield_exit = {
  edge : exit_edge;
  mode : Language.Mode.t;
  value : Logic.term;
  yielded : Mir.yielded;
  origin : Core.origin;
}

type cancel_exit = {
  edge : exit_edge;
  winner : Mir.local;
  number : int;
  returned_key : Locals.local option;
}

type exits = {
  breaks : exit_edge list;
  continues : exit_edge list;
  returns : return_exit list;
  yields : yield_exit list;
  cancels : cancel_exit list;
}

type outcome = { fallthrough : Store.t option; exits : exits }
type block_outcome = { value : (Store.t * Logic.term) option; exits : exits }
type pending_write

val make_context :
  ?lambda_costs:Charges.lambda_costs ->
  ?is_ghost:bool ->
  ?spec:spec_state ->
  ?lambdas:Mir.body array ->
  ?charges:Charges.tracker ->
  ?termination:Termination.t ->
  Spec.runner ->
  source:Env.source ->
  substitution:Types.substitution ->
  infos:Mir.local_info array ->
  context

val empty_pending_write : pending_write
val combine_pending_writes : pending_write list -> pending_write
val finalize_write : Vc.builder -> Store.t -> pending_write -> Store.t
val empty_exits : exits
val has_exits : exits -> bool
val continue_with : Store.t -> outcome
val terminated : outcome
val empty_block_outcome : block_outcome
val guard_exits : Logic.term -> exits -> exits
val append_exits : exits -> exits -> exits
val map_exit_stores : (Store.t -> Store.t) -> exits -> exits
val merge_exit_stores : (Logic.term * Store.t) list -> Store.t option
val merge_return_values : return_exit list -> Logic.term option
val resolve_aliases : context -> Store.t -> Mir.place -> (Logic.term * Mir.place) list

val note_element_access :
  Vc.builder ->
  context ->
  Store.t ->
  node:Core.id ->
  origin:Core.origin ->
  ?guard:Logic.term ->
  Store.access_region ->
  Store.t

val find_operand_origin : Mir.operand -> Core.origin option
val read_place : Vc.builder -> context -> Store.t -> Mir.place -> Logic.term
val read_operand : Vc.builder -> context -> Store.t -> Mir.operand -> Logic.term
val read_operand_recording : Vc.builder -> context -> Store.t -> Mir.operand -> Store.t * Logic.term

val write_place_staged :
  Vc.builder -> context -> Store.t -> Mir.place -> Logic.term -> Store.t * pending_write

val write_place : Vc.builder -> context -> Store.t -> Mir.place -> Logic.term -> Store.t
val record_place_accesses : Vc.builder -> context -> Store.t -> Mir.place -> Store.t

val expand_validity :
  Vc.builder ->
  Spec.runner ->
  includes_ranges:bool ->
  deep:bool ->
  Types.ty ->
  Logic.term ->
  Logic.term * Logic.term list
