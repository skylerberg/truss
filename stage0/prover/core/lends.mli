val apply_lend :
  Vc.builder ->
  Places.context ->
  ?is_recursive:bool ->
  Store.t ->
  origin:Core.origin ->
  part_key:Locals.local ->
  part_type:Types.ty ->
  declared_part_type:Types.ty ->
  mode:Language.Mode.t ->
  Callee.t ->
  Store.passed_arg list ->
  Store.t * Logic.term

val finish_lends : Vc.builder -> Places.context -> Store.t -> Store.active_lend list -> Store.t
val lower_dead_locals : Vc.builder -> Places.context -> Store.t -> Mir.local list -> Store.t
val eval_yielded : Vc.builder -> Places.context -> Store.t -> Mir.yielded -> Logic.term

val write_yielded :
  Vc.builder ->
  Spec.runner ->
  source:Env.source ->
  substitution:Types.substitution ->
  infos:Mir.local_info array ->
  Store.t ->
  Mir.yielded ->
  Logic.term ->
  Store.t
