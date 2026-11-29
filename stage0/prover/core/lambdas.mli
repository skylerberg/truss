val lower_assign :
  lower_statements:(Vc.builder -> Places.context -> Store.t -> Mir.statement list -> Places.outcome) ->
  Vc.builder ->
  Places.context ->
  Store.t ->
  target:Mir.place ->
  body_index:int ->
  captures:Mir.capture list ->
  is_argument:bool ->
  origin:Core.origin ->
  Places.outcome

val verify_callback_arguments :
  lower_statements:(Vc.builder -> Places.context -> Store.t -> Mir.statement list -> Places.outcome) ->
  Vc.builder ->
  Places.context ->
  Store.t ->
  Callee.t ->
  Store.passed_arg list ->
  arg_origins:Core.origin option list ->
  call_origin:Core.origin ->
  unit
