val lower_for :
  lower_statements:(Vc.builder -> Places.context -> Store.t -> Mir.statement list -> Places.outcome) ->
  lower_block:(Vc.builder -> Places.context -> Store.t -> Mir.block -> Places.block_outcome) ->
  Vc.builder ->
  Places.context ->
  Store.t ->
  loop:Mir.loop ->
  iteration:Mir.iteration ->
  part:Mir.local ->
  elements:Mir.elements option ->
  bindings:Mir.block ->
  body:Mir.block ->
  Places.outcome
