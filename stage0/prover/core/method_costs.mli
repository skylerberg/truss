val make_callback_cost : Language.Metric.t -> Types.ty -> Logic.term -> Logic.term

val make_method_cost :
  Language.Metric.t -> Path.t -> trait_arguments:Types.argument list -> Types.ty -> Logic.term

val compute_method_cost : Language.Metric.t -> Callee.t -> Logic.term
val has_method_cost : Env.t -> Callee.definition -> bool

val axioms_for_method_cost :
  Env.t ->
  Symbols.t ->
  eval_formula:Validity_theory.formula_evaluator ->
  eval_body_cost:
    (Language.Metric.t ->
    Path.t ->
    Types.signature ->
    substitution:Types.substitution ->
    self_type:Types.ty ->
    Vc.evaluated option) ->
  Language.Metric.t ->
  Path.t ->
  trait_arguments:Types.argument list ->
  Types.ty ->
  Logic.term list * Vc.note list * bool

val axioms_for_callback_cost :
  Env.t ->
  find_lambda_cost:(Logic.term -> Language.Metric.t -> Logic.term option) ->
  Language.Metric.t ->
  Logic.sort ->
  Logic.term ->
  Logic.term list
