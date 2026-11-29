type promise = {
  counter : Costs.counter;
  clause : Mir.cost;
  written_in : Env.source;
  inherited : bool;
}

val is_plain : Env.t -> Types.ty -> bool

val list_promises :
  Env.t ->
  Env.source ->
  Logic.term Locals.t ->
  Mir.cost list ->
  inherited:bool ->
  counts_provider_potential:bool ->
  promise list

val list_loop_counters :
  Env.t -> Logic.term Locals.t -> Mir.body -> (Costs.counter * Types.condition) list

val collect_blocked_holders :
  Spec.runner -> Types.substitution -> promise list -> Mir.body option -> string list

val check_promise_amounts :
  Vc.builder ->
  Spec.runner ->
  substitution:Types.substitution ->
  Store.t ->
  promise list ->
  output:Types.ty option ->
  unit

val check_promise :
  ?cited:Resolve.Names.key * Core.origin ->
  Vc.builder ->
  Spec.runner ->
  substitution:Types.substitution ->
  Store.t ->
  promise ->
  at:Store.t ->
  result:Logic.term option ->
  final_result:Logic.term option ->
  location:Obligation.location ->
  unit
