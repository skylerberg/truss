val lower :
  Vc.builder ->
  Places.context ->
  Store.t ->
  Mir.rvalue ->
  origin:Core.origin ->
  result_type:Types.ty ->
  Store.t * Logic.term
