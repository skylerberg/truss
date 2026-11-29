val eval_initializer :
  Spec.runner ->
  source:Env.source ->
  substitution:Types.substitution ->
  Mir.t ->
  Vc.evaluated option

val eval_body_cost :
  Spec.runner ->
  Language.Metric.t ->
  Path.t ->
  Types.signature ->
  substitution:Types.substitution ->
  self_type:Types.ty ->
  Vc.evaluated option
