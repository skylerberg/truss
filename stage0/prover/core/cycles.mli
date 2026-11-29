val check_constant : Env.t -> Env.source -> Path.t -> Mir.t -> Vc.block
val check_function : Env.t -> Env.source -> Path.t -> Vc.block
val check_type : Env.t -> Env.source -> Path.t -> Types.ty -> Vc.block
val check_impl : Env.t -> Env.source -> Path.t -> Vc.block
