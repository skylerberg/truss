val eval_call :
  Env.t ->
  Symbols.t ->
  source:Env.source ->
  is_spec:bool ->
  origin:Core.origin ->
  result_type:Types.ty ->
  Intrinsic.operation ->
  type_arguments:Types.argument list ->
  arg_types:Types.ty list ->
  arg_origins:Core.origin option list ->
  arg_terms:Logic.term list ->
  Vc.evaluated

val eval_libc_call :
  Env.t ->
  Symbols.t ->
  source:Env.source ->
  origin:Core.origin ->
  is_ghost:bool ->
  Libc.function_ ->
  Types.ty ->
  Logic.term list ->
  changed:Logic.term list ->
  Vc.evaluated
