val make_runner :
  ?induction_bound:Logic.term ->
  ?find_induction_premise:Spec.induction_premise_finder ->
  ?check_spec_call:Spec.spec_call_checker ->
  Env.t ->
  Symbols.t ->
  Spec.runner

val lower_body :
  Vc.builder ->
  Spec.runner ->
  lambda_costs:Charges.lambda_costs ->
  source:Env.source ->
  substitution:Types.substitution ->
  is_ghost:bool ->
  ?lambdas:Mir.body array ->
  ?charges:Charges.tracker ->
  termination:Termination.t option ->
  Store.t ->
  Mir.body ->
  Places.outcome
