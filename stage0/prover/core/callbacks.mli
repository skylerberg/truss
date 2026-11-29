type expected = Contracts.clauses * Types.substitution * (int * Logic.term) list * Mir.callback

type relation_binders = {
  inputs : (int * Language.Mode.t * Types.ty * Logic.symbol) list;
  muts : (int * (Logic.symbol * Logic.sort)) list;
  result_binder : (Logic.symbol * Logic.sort) option;
  entries : (int * Logic.term) list;
  exits : (int * Logic.term) list;
  result_term : Logic.term;
  all_binders : (Logic.symbol * Logic.sort) list;
}

val is_in_the_logic : Types.function_type -> bool
val apply_function : Types.function_type -> Logic.term -> Logic.term list -> Logic.term
val make_relation_binders : Symbols.t -> string -> Types.function_type -> relation_binders

val make_callback_ensures_term :
  Types.function_type ->
  Logic.term ->
  Logic.sort ->
  (Language.Mode.t * Types.ty * Logic.term * Logic.term option) list ->
  Logic.term ->
  Logic.term

val emit_logic_link :
  Vc.builder -> Symbols.t -> Types.function_type -> Types.ty -> Logic.term -> unit

val bind_expected :
  Spec.runner ->
  ?result:Logic.term ->
  expected ->
  (Types.ty * Logic.term * Logic.term option) list ->
  use_exit:bool ->
  Spec.context

val assume_formulas : Vc.builder -> Spec.context -> Mir.formula list -> unit

val fresh_valid_term :
  Vc.builder -> Env.t -> Symbols.t -> string -> Types.ty -> Types.ty * Logic.term

val check_impl_contract :
  Vc.builder ->
  Spec.runner ->
  source:Env.source ->
  substitution:Types.substitution ->
  store:Store.t ->
  parameter:string ->
  function_type:Types.function_type ->
  own:Mir.callback ->
  trait:(Store.callback_context * Mir.callback) option ->
  unit

val check_escaping_callback :
  Vc.builder -> Places.context -> Store.t -> term:Logic.term -> fn_ty:Types.ty -> unit

val verify_callable_argument :
  Vc.builder ->
  Places.context ->
  Store.t ->
  arg:Store.passed_arg ->
  cb_opt:expected option ->
  origin:Core.origin ->
  unit

val lower_function_value_assign :
  Vc.builder ->
  Places.context ->
  Store.t ->
  target:Mir.place ->
  path:Path.t ->
  instantiation:Types.instantiation ->
  is_argument:bool ->
  rvalue:Mir.rvalue ->
  origin:Core.origin ->
  Places.outcome

val apply_indirect :
  Vc.builder ->
  Places.context ->
  Store.t ->
  callee_term:Logic.term ->
  fn_ty:Types.ty ->
  values:Store.passed_arg list ->
  origin:Core.origin ->
  result_type:Types.ty ->
  declared_result_type:Types.ty ->
  Store.t * Logic.term
