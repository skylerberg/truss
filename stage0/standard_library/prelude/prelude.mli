val find_type : string -> Path.module_ option
val find_variant : string -> (Path.t * string) option
val names : string list
val is_prelude_path : Path.t -> bool
