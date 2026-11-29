val entries_of : Store.passed_arg list -> (int * Logic.term) list
val exits_of : (int * Logic.term) list -> (int * Logic.term) list -> (int * Logic.term) list
val register_trait_laws : Vc.builder -> Callee.definition -> unit

val assert_type_invariant :
  ?deep:bool ->
  Vc.builder ->
  Spec.runner ->
  Store.t ->
  location:Obligation.location ->
  moment:Catalog.Prover.invariant_moment ->
  Types.ty ->
  Logic.term ->
  Store.t

val check_argument_invariants :
  Vc.builder ->
  Spec.runner ->
  Store.t ->
  location:Obligation.location ->
  Store.passed_arg list ->
  Store.t

val havoc_term :
  Vc.builder ->
  Env.t ->
  Symbols.t ->
  label:string ->
  Types.modified list option ->
  Types.ty ->
  Logic.term ->
  Logic.term

val havoc_mut :
  Vc.builder ->
  Places.context ->
  Store.t ->
  Store.passed_arg list ->
  list_modified:(int -> Types.modified list option) ->
  Store.t * Places.pending_write * (int * Logic.term) list

val eval_contract_requirements :
  Vc.builder ->
  Spec.runner ->
  location:Obligation.location ->
  callee_path:Path.t ->
  evaluating_requires:Path.t list ->
  spec_binders:(Logic.symbol * Logic.sort * Logic.term) list ->
  filter_capability:(Types.capability -> bool) ->
  Callee.definition ->
  Contracts.contract ->
  (int * Logic.term) list ->
  unit

val assume_contract_ensures :
  Vc.builder ->
  Spec.runner ->
  Callee.definition ->
  Contracts.contract ->
  spec_binders:(Logic.symbol * Logic.sort * Logic.term) list ->
  entries:(int * Logic.term) list ->
  exits:(int * Logic.term) list ->
  result:Logic.term option ->
  ?final_result:Logic.term ->
  ?logic_applied:Logic.symbol * Logic.term ->
  ?predicate:(Mir.formula -> bool) ->
  unit ->
  Logic.term option

val spend_contract_call :
  Vc.builder ->
  Places.context ->
  Store.t ->
  Callee.t ->
  Store.passed_arg list ->
  origin:Core.origin ->
  definition:Callee.definition ->
  contract:Contracts.contract ->
  entries:(int * Logic.term) list ->
  changed:(int * Logic.term) list ->
  result:Logic.term ->
  result_type:Types.ty ->
  final:Logic.term option ->
  is_recursive:bool ->
  Store.t

val apply :
  Vc.builder ->
  Places.context ->
  ?is_recursive:bool ->
  ?arg_origins:Core.origin option list ->
  Store.t ->
  origin:Core.origin ->
  result_type:Types.ty ->
  declared_result_type:Types.ty ->
  Callee.t ->
  Store.passed_arg list ->
  Store.t * Logic.term
