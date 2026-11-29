val allows_panic : Env.t -> bool
val may_use_unconditionally : Env.t -> Types.capability -> Types.capability_set -> bool

val requires_conditional_check :
  Env.t -> is_spec:bool -> Types.capability_set -> Types.capability -> bool

val enter_pure : Spec.runner -> Spec.runner
val enter_capabilities : Spec.runner -> Types.capability_set -> Spec.runner

val check_panic :
  Env.t -> Obligation.location -> Catalog.Prover.obligation -> Logic.term -> Vc.check list

val make_panic_check : Obligation.location -> Catalog.Prover.obligation -> Logic.term -> Vc.check

val make_termination_check :
  Obligation.location -> Catalog.Prover.obligation -> Logic.term -> Vc.check

val check_ruled_out_call : Vc.builder -> Env.t -> Obligation.location -> Callee.t -> unit
val check_unmeasured_loop : Vc.builder -> Env.t -> Obligation.location -> unit
