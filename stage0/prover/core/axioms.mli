type t

val create : Spec.runner -> lambda_costs:Charges.lambda_costs -> t
val register_note : t -> Vc.note -> unit
val close : t -> facts:Logic.term list -> goal:Logic.term -> Logic.term list
val add_quantifier_facts : t -> Logic.term -> Logic.term
val list_holes : t -> (Resolve.Names.key * Obligation.location) list
val list_undecided : t -> Types.condition list
val list_evaluated_constants : t -> Path.t list
val find_withheld : t -> Logic.symbol -> Path.t option
val list_unbounded_method_costs : t -> Logic.term -> (Path.t * Types.ty) list
