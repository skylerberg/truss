val merge_outcomes : Obligation.outcome list -> Obligation.outcome
val outcome_of_generated : Vc_gen.generated -> Obligation.outcome

val make_clause_context :
  Spec.runner ->
  Contracts.clauses ->
  substitution:Types.substitution ->
  entry_parameters:Mir.parameter list ->
  entry_store:Store.t ->
  exit_store:Store.t ->
  result:Logic.term option ->
  ?final_result:Logic.term ->
  unit ->
  Spec.context

val make_entry_clause_context :
  Spec.runner ->
  Contracts.clauses ->
  substitution:Types.substitution ->
  parameters:Mir.parameter list ->
  entry_store:Store.t ->
  ?evaluating_requires:Path.t list ->
  unit ->
  Spec.context

val list_capability_conditions :
  substitution:Types.substitution ->
  Types.capability ->
  Mir.conditional_use list ->
  Mir.requirement list

val check_preconditions :
  Vc.builder ->
  Spec.runner ->
  source:Env.source ->
  path:Path.t ->
  substitution:Types.substitution ->
  parameters:Mir.parameter list ->
  entry_store:Store.t ->
  own:Contracts.clauses ->
  inherited:(Contracts.clauses * Types.substitution) option ->
  ruled_out:Types.capability option ->
  unit

val check_trait_no_allocation_abort :
  Vc.builder -> Env.t -> condition:Types.condition -> path:Path.t -> unit

val verify_defaults :
  Vc.builder ->
  Spec.runner ->
  lambda_costs:Charges.lambda_costs ->
  source:Env.source ->
  substitution:Types.substitution ->
  path:Path.t ->
  find_type:(variant:string option -> name:string -> Types.ty option) ->
  unit

val verify_constant : Lookups.t -> Env.source -> path:Path.t -> Obligation.outcome
val verify_type : Lookups.t -> Env.source -> path:Path.t -> Obligation.outcome

val verify_impl :
  ?substitution:Types.substitution ->
  Lookups.t ->
  Env.source ->
  path:Path.t ->
  Obligation.outcome option

val verify_law_proof : Lookups.t -> Env.source -> path:Path.t -> Obligation.outcome option
