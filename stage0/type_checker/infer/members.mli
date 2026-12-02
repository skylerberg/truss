val lookup_member : State.state -> Path.t -> Path.t Names.lookup
val lookup_method : State.state -> Path.t -> string -> Path.t Names.lookup
val has_visible_method : State.state -> Path.t -> string -> bool
val make_hidden_error : State.state -> Core.origin -> Path.t * Names.visibility -> Types.ty
val list_trait_generics : Lookups.t -> Path.t -> Types.generic list
val read_method_signature : Signatures.t -> Lookups.t -> Path.t -> string -> Types.signature
val find_fields : Lookups.t -> Path.t -> Types.argument list -> Types.field list option
val find_variants : Lookups.t -> Path.t -> Types.argument list -> Types.variant list option
val find_hidden_field_boundary : State.state -> Path.t -> Types.field_boundary option
val is_tuple_type : Lookups.t -> Path.t -> bool
