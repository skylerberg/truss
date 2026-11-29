type t

val create :
  Spec.runner ->
  source:Env.source ->
  substitution:Types.substitution ->
  parameters:Mir.parameter list ->
  entry_store:Store.t ->
  decreases:Mir.formula list ->
  Vc.block * t * Spec.induction_premise_finder * Spec.spec_call_checker

val allows_run_forever : t -> bool
val check_call : t -> origin:Core.origin -> Callee.t -> (int * Logic.term) list -> Vc.block
val check_body : t -> Mir.t -> Vc.block
val make_compared_measure : Language.Comparison.t -> Logic.term -> Logic.term -> Logic.term option
val find_induction_bound : Env.t -> (Types.ty * Logic.term) list -> Logic.term option
