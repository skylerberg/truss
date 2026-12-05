type lambda_bound

val count_recursive_costs_assumed : Query.t -> int
val note_recursive_cost_assumed : Query.t -> unit
val note_unbounded_method_cost : Query.t -> Logic.symbol -> Path.t -> self_type:Types.ty -> unit
val list_unbounded_method_costs : Query.t -> Logic.term -> (Path.t * Types.ty) list
val find_lambda_captures : Query.t -> Logic.term -> Mir.source_local list option
val assumes_recursive_costs : Query.t -> Logic.term -> bool
val read_lambda_cost : Query.t -> Logic.term -> Language.Metric.t -> Logic.term option
val lookup_spent : State.symbolic_state -> Costs.counter -> Logic.term
val read_condition : State.symbolic_state -> Costs.counter -> Types.condition

val spend :
  State.symbolic_state ->
  ?note:(Costs.counter -> Logic.term -> unit) ->
  (Costs.counter -> Logic.term) ->
  State.symbolic_state

val declare_unknown_amount : State.symbolic_state -> Costs.counter -> Logic.term

val spend_quantifier :
  State.symbolic_state ->
  count:Logic.term ->
  mark:Query.mark ->
  bound:Logic.symbol ->
  before:State.symbolic_state ->
  after:State.symbolic_state ->
  State.symbolic_state

val enter_body :
  State.symbolic_state ->
  (Costs.counter * Types.condition) list ->
  body:Mir.body option ->
  State.symbolic_state

type lambda_counters

val enter_lambda :
  State.symbolic_state -> Types.function_type -> Mir.body -> lambda_counters * State.symbolic_state

val check_lambda_exits :
  Query.t ->
  lambda_counters ->
  State.symbolic_state list ->
  Obligation.location ->
  type_:Types.ty ->
  mark:Query.mark ->
  (Language.Metric.t * lambda_bound) list

val has_another_cost :
  Query.t ->
  Logic.term ->
  captures:Mir.source_local list ->
  bounds:(Language.Metric.t * lambda_bound) list ->
  bool

val note_lambda :
  State.symbolic_state ->
  lambda_counters ->
  Logic.term ->
  captures:Mir.source_local list ->
  bounds:(Language.Metric.t * lambda_bound) list ->
  unit
