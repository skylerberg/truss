val axioms_for_rank :
  Env.t -> declare:(Logic.declaration -> unit) -> Types.ty -> Types.ty list * Logic.term list

val make_power_facts : Logic.term -> Logic.term -> Logic.term list * (Logic.term * Logic.term)
val make_power_order : Logic.term -> Logic.term -> Logic.term -> Logic.term
val make_log_facts : Logic.term -> halving:bool -> Logic.term list * Logic.term option
val make_log_order : Logic.term -> Logic.term -> Logic.term
val axioms_for_potential_credit : Symbols.t -> Logic.symbol -> Logic.term list

val constant_term :
  Env.t -> Symbols.t -> Path.t -> Types.substitution -> Logic.term * Logic.term list * Vc.note list

val axioms_for_constant :
  Env.t ->
  Symbols.t ->
  eval_initializer:
    (source:Env.source -> substitution:Types.substitution -> Mir.t -> Vc.evaluated option) ->
  path:Path.t ->
  substitution:Types.substitution ->
  try_inline:bool ->
  Logic.symbol ->
  Logic.term list * Vc.note list
