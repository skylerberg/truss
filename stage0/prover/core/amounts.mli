type call_amount = {
  call : Catalog.Prover.quoted;
  callee : Path.t;
  states_cost : bool;
  counter : Costs.counter;
  amount : Logic.term;
}

val list_call_amounts : Query.t -> call_amount list
val declare_bounded_amount : State.symbolic_state -> Logic.term -> Logic.term

val make_callback_cost :
  State.symbolic_state -> Language.Metric.t -> Types.ty -> Logic.term -> Logic.term

val compute_construction_amount :
  State.environment -> Types.ty -> string option -> Costs.counter -> Logic.term

val compute_method_cost : State.symbolic_state -> Language.Metric.t -> Callee.t -> Logic.term

val spend_copy :
  ?literal:Language.Literal.t ->
  State.symbolic_state ->
  declared:Types.ty ->
  Logic.term ->
  State.symbolic_state

val spend_wait_for_tasks : State.symbolic_state -> State.symbolic_state

val spend_contract_call :
  State.symbolic_state ->
  Invocation.site ->
  Callee.t ->
  Callee.definition ->
  State.contract ->
  State.passed list ->
  is_recursive:bool ->
  bind_state:(State.clauses -> State.symbolic_state) ->
  State.symbolic_state

val spend_call_without_a_contract :
  State.symbolic_state -> Callee.t -> State.passed list -> State.symbolic_state

val spend_indirect_call :
  after:State.symbolic_state ->
  location:Obligation.location ->
  Types.function_type ->
  Logic.term ->
  State.passed list ->
  State.symbolic_state

val spend_intrinsic :
  State.symbolic_state -> Intrinsic.operation -> State.passed list -> State.symbolic_state
