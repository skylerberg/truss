type generated = {
  obligations : Obligation.t list;
  holes : (Resolve.Names.key * Obligation.location) list;
  evaluated_constants : Path.t list;
  undecided : Types.condition list;
}

val generate :
  ?substitution:Types.substitution ->
  ?only_conditional:bool ->
  Spec.runner ->
  lambda_costs:Charges.lambda_costs ->
  Vc.block ->
  generated
