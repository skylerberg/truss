val is_test : Env.t -> bool
val with_spec_sort : Places.context -> Logic.sort -> Places.context

val lower_quantified_assign :
  lower_block:(Vc.builder -> Places.context -> Store.t -> Mir.block -> Places.block_outcome) ->
  Vc.builder ->
  Places.context ->
  Store.t ->
  target_local:Mir.local ->
  quantifier:Language.Quantifier.t ->
  range:Mir.quantifier_range ->
  parameter:Mir.local ->
  matches:Mir.block ->
  body:Mir.block ->
  Places.outcome

val lower_spec_for_quantifier :
  lower_statements:(Vc.builder -> Places.context -> Store.t -> Mir.statement list -> Places.outcome) ->
  lower_block:(Vc.builder -> Places.context -> Store.t -> Mir.block -> Places.block_outcome) ->
  Vc.builder ->
  Places.context ->
  Store.t ->
  quantifier:Language.Quantifier.t ->
  decides:Mir.local ->
  start:Mir.operand ->
  stop:Mir.operand ->
  inclusive:bool ->
  part:Mir.local ->
  elements:Mir.elements option ->
  bindings:Mir.block ->
  body:Mir.block ->
  Places.outcome

val lower_ghost_assert :
  Vc.builder ->
  Places.context ->
  Store.t ->
  location:Obligation.location ->
  condition:Mir.formula ->
  by_bit_vector:bool ->
  Places.outcome

val lower_assert_by_bit_vector :
  lower_block:(Vc.builder -> Places.context -> Store.t -> Mir.block -> Places.block_outcome) ->
  Vc.builder ->
  Places.context ->
  Store.t ->
  location:Obligation.location ->
  origin:Core.origin ->
  names:Mir.local list ->
  condition:Mir.operand ->
  code:Mir.block ->
  Places.outcome

val lower_proof :
  lower_statements:(Vc.builder -> Places.context -> Store.t -> Mir.statement list -> Places.outcome) ->
  Vc.builder ->
  Places.context ->
  Store.t ->
  Mir.t ->
  Places.outcome

val lower_evaluated_assert :
  lower_statements:(Vc.builder -> Places.context -> Store.t -> Mir.statement list -> Places.outcome) ->
  Vc.builder ->
  Places.context ->
  Store.t ->
  location:Obligation.location ->
  origin:Core.origin ->
  Mir.t ->
  Places.outcome
