type formula_evaluator =
  source:Env.source ->
  substitution:Types.substitution ->
  self:(Types.ty * Logic.term) option ->
  locals:(Locals.local * Types.ty * Logic.term) list ->
  result:Logic.term option ->
  binders:(Logic.symbol * Logic.sort * Logic.term) list ->
  Mir.formula ->
  Logic.term * Logic.term list

val make_valid_term : Env.t -> Types.ty -> Logic.term -> Logic.term

val expand_validity :
  Env.t ->
  eval_formula:formula_evaluator ->
  validating:Types.ty list ->
  includes_invariants:bool ->
  includes_ranges:bool ->
  deep:bool ->
  binders:(Logic.symbol * Logic.sort * Logic.term) list ->
  Types.ty ->
  Logic.term ->
  Logic.term * Logic.term list

val axioms_for_valid : Env.t -> eval_formula:formula_evaluator -> Types.ty -> Logic.term list
val make_equality : Env.t -> Symbols.t -> Types.ty -> Logic.term -> Logic.term -> Logic.term
