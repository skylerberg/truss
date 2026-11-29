val note_access :
  Env.t ->
  source:Env.source ->
  is_ghost:bool ->
  Store.t ->
  node:Core.id ->
  origin:Core.origin ->
  ?guard:Logic.term ->
  Store.access_region ->
  Vc.block * Store.t
