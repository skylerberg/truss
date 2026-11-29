type buffer = {
  kind : Language.Builtin_type.t;
  element : Types.ty;
  model_of : Logic.term -> Logic.term;
}

val find_buffer : Env.t -> Symbols.t -> Types.ty -> buffer option
val find_declared_element : Types.ty -> erased:Types.ty -> Types.ty
val has_declared_potential : Env.t -> Types.ty -> bool
val has_potential : Env.t -> Symbols.t -> ?seen:Types.ty list -> Types.ty -> bool
val may_hold_potential : Env.t -> Symbols.t -> Types.ty -> bool

val compute_declared_potential :
  Env.t ->
  eval_formula:Validity_theory.formula_evaluator ->
  Types.ty ->
  Logic.term ->
  Logic.term * Logic.term list

val compute_potential :
  Env.t -> Symbols.t -> ?seen:Types.ty list -> Types.ty -> Logic.term -> Logic.term

val compute_elements_potential : Env.t -> Symbols.t -> Types.ty -> Logic.term -> Logic.term

val compute_arguments_potential_change :
  Env.t ->
  Symbols.t ->
  (int * Language.Mode.t * Types.ty * Logic.term) list ->
  changed:(int * Logic.term) list ->
  Logic.term

val compute_call_potential_change :
  Env.t ->
  Symbols.t ->
  (int * Language.Mode.t * Types.ty * Logic.term) list ->
  changed:(int * Logic.term) list ->
  result_type:Types.ty ->
  result:Logic.term ->
  Logic.term

val assume_element_potential_change :
  Env.t ->
  Symbols.t ->
  Types.ty ->
  before:Logic.term ->
  after:Logic.term ->
  replaced:Logic.term ->
  written:Logic.term ->
  Vc.block

val axioms_for_potential_measure : Env.t -> Symbols.t -> Types.ty -> Logic.term list

val axioms_for_potential :
  Env.t ->
  Symbols.t ->
  eval_formula:Validity_theory.formula_evaluator ->
  Types.ty ->
  Logic.term ->
  Logic.term list

val keeps_potential : Intrinsic.operation -> bool
