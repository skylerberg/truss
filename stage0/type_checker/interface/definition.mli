val is_specification : Environment.interface -> bool
val find_interface : Lookups.t -> Path.t -> Environment.interface option
val find_type_interface : Lookups.t -> Path.t -> Types.type_interface option

val find_hidden_field_boundary :
  Lookups.t -> from:Path.module_ -> Path.t -> Types.field_boundary option

val read_type_interface : Lookups.t -> Path.t -> Types.type_interface
val find_declared_signature : Lookups.t -> Path.t -> Types.signature option

type field_path_error =
  | Broken_type
  | No_fields of { type_ : Types.ty; prefix : string list }
  | Variant_fields of { type_ : Types.ty; prefix : string list }
  | Hidden_fields of { type_ : Types.ty; boundary : Types.field_boundary }
  | Unknown_field of { type_ : Types.ty; field : string }

val find_field_path_type :
  Lookups.t -> from:Path.module_ -> Types.ty -> string list -> (Types.ty, field_path_error) result

val read_method_signature : Lookups.t -> owner:Path.t -> name:string -> Types.signature
val find_trait_interface : Lookups.t -> Path.t -> Types.trait_interface option
val read_trait_interface : Lookups.t -> Path.t -> Types.trait_interface
val find_impl_interface : Lookups.t -> Path.t -> Types.impl_interface option
val read_impl_interface : Lookups.t -> Path.t -> Types.impl_interface
val find_constant_type : Lookups.t -> Path.t -> Types.ty option
val read_constant_type : Lookups.t -> Path.t -> Types.ty

val find_shadowed_constant :
  Lookups.t -> names:Names.lookups -> Path.module_ -> name:string -> type_:Types.ty -> Path.t option

val is_external_test : Lookups.t -> Path.t -> bool
val find_real_implementation : Lookups.t -> Path.t -> Path.t option
val find_method_of_trait : Types.trait_interface -> name:string -> Types.trait_method option
val find_trait_method : Lookups.t -> Path.t -> name:string -> Types.trait_method option

val list_derives_entries :
  Resolve.resolved ->
  Syntax.type_clause list ->
  (Syntax.type_clause * Syntax.path_type * Path.t) list
