val make_float_literal : int * int -> float -> Logic.term
val compare_terms : Types.ty -> Language.Comparison.t -> Logic.term -> Logic.term -> Logic.term

val convert_from_integer :
  ?is_spec:bool ->
  Env.t ->
  source:Env.source ->
  origin:Core.origin ->
  Types.ty ->
  Logic.term ->
  Vc.evaluated

val eval_primitive :
  ?is_spec:bool ->
  Env.t ->
  Symbols.t ->
  source:Env.source ->
  origin:Core.origin ->
  Intrinsic.scalar ->
  Types.ty list ->
  Logic.term list ->
  arguments:Core.origin option list ->
  fallback:(unit -> Logic.term) ->
  Vc.evaluated
