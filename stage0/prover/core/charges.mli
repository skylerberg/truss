type call_amount = {
  call : Catalog.Prover.quoted;
  callee : Path.t;
  states_cost : bool;
  counts_potential : bool;
  counter : Costs.counter;
  amount : Logic.term;
}

type lambda_costs

val create_lambda_costs : unit -> lambda_costs

val note_lambda_cost :
  lambda_costs ->
  Logic.term ->
  captures:Core.local list ->
  assumes_recursive_costs:bool ->
  bounds:(Language.Metric.t * Logic.term) list ->
  unit

val find_lambda_cost : lambda_costs -> Logic.term -> Language.Metric.t -> Logic.term option

type tracker

val create_tracker :
  ?enclosing:tracker ->
  Spec.runner ->
  lambda_costs:lambda_costs ->
  substitution:Types.substitution ->
  promises:Cost_promises.promise list ->
  body:Mir.body option ->
  tracker

val list_call_amounts : tracker -> call_amount list
val record_call_amount : tracker -> call_amount -> unit
val runner : tracker -> Spec.runner
val count_recursive_costs_assumed : tracker -> int
val note_recursive_cost_assumed : tracker -> unit
val is_bounded_counter : tracker -> Costs.counter -> bool
val make_may_be_target : tracker -> Store.t -> Logic.term -> Types.ty -> Logic.term -> Logic.term
val lambda_captures_target : tracker -> Logic.term -> Logic.term -> bool
val passes_recursive_lambda : tracker -> Store.passed_arg list -> bool
val declare_bounded_amount : Vc.builder -> Symbols.t -> Logic.term -> Logic.term
val declare_unknown_amount : Vc.builder -> Symbols.t -> Costs.counter -> Logic.term

val spend_operation :
  Vc.builder ->
  tracker ->
  after:Store.t ->
  ?note:(Costs.counter -> Logic.term -> unit) ->
  potential_change:(unit -> Logic.term) option ->
  (Costs.counter -> Costs.charge) ->
  Store.t

val spend_step : Store.t -> Store.t
val spend_construction : tracker -> Store.t -> Types.ty -> string option -> Store.t
val spend_declared_potential : Vc.builder -> tracker -> Store.t -> Types.ty -> Logic.term -> Store.t

val spend_enclosing_change :
  Vc.builder ->
  tracker ->
  before:Store.t ->
  after:Store.t ->
  (Logic.term * Mir.place) list ->
  place_type:(Store.t -> Mir.place -> Types.ty) ->
  read:(Store.t -> Mir.place -> Logic.term) ->
  Store.t

val spend_forgotten :
  tracker -> (Locals.local * Types.ty) list -> before:Store.t -> after:Store.t -> Store.t

val spend_provided : Store.t -> Logic.term Lazy.t -> Store.t

val spend_copy :
  ?literal:Language.Literal.t ->
  Vc.builder ->
  tracker ->
  Store.t ->
  declared:Types.ty ->
  Logic.term ->
  Store.t

val spend_wait_for_tasks : Vc.builder -> tracker -> Store.t -> Store.t
