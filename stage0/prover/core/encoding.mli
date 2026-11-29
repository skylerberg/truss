val find_bounds : Types.ty -> (Z.t * Z.t) option
val find_float_format : Types.ty -> (int * int) option
val make_constructor_symbol : Types.ty -> string option -> Logic.symbol
val make_sequence_type : Types.ty -> Types.ty
val find_type_interface : Env.t -> Types.ty -> (Types.type_interface * Types.substitution) option
val find_visible_type : Env.t -> Types.ty -> (Types.type_interface * Types.substitution) option
val find_constructors : Env.t -> Types.ty -> (string option * (string * Types.ty) list) list option
val find_declared_fields : Env.t -> Types.ty -> ((string option * string) * Types.ty) list option

val find_storage_wrapper :
  ?visible_only:bool -> Env.t -> Types.ty -> (string * Types.ty * Types.ty) option

val find_field_type : Env.t -> Types.ty -> string option -> string -> Types.ty option
val sort_of : Types.ty -> Logic.sort

val list_constructors :
  Env.t -> Types.ty -> (Logic.symbol * (Logic.symbol * Logic.sort) list) list option

val is_equality_identity : Types.ty -> bool
val make_in_range : Types.ty -> Logic.term -> Logic.term

val make_in_values :
  Types.ty -> Logic.term -> low:Logic.term -> high:Logic.term -> inclusive:bool -> Logic.term

val count_values : Types.ty -> low:Logic.term -> high:Logic.term -> inclusive:bool -> Logic.term
val offset_value : Types.ty -> low:Logic.term -> Logic.term -> Logic.term
val substitute_declared_type : Env.t -> Types.substitution -> Types.ty -> Types.ty
val substitute_type : Env.t -> Types.substitution -> Types.ty -> Types.ty
val find_impl : Env.t -> Types.trait_reference -> Types.ty -> (Path.t * Types.substitution) option
val select_field : Env.t -> Types.ty -> string option -> string -> Logic.term -> Logic.term

val replace_field :
  Env.t -> Types.ty -> string option -> string -> Logic.term -> Logic.term -> Logic.term

val replace_part :
  Env.t ->
  Types.ty ->
  Logic.term ->
  string list ->
  (Types.ty -> Logic.term -> Logic.term) ->
  Logic.term option

val find_array_shape : Types.ty -> (Types.ty * Logic.term option) option
val find_storage_element : Types.ty -> Types.ty option
val find_sequence_type_element : Types.ty -> Types.ty option

val compute_place_type :
  Env.t -> Types.substitution -> Mir.local_info array -> Mir.place -> Types.ty

val compute_declared_place_type :
  Env.t -> Types.substitution -> Mir.local_info array -> Mir.place -> Types.ty

val list_method_type_arguments :
  Types.trait_reference -> self_type:Types.ty -> Types.argument list -> Types.argument list

val make_sequence_length_symbol : Types.ty -> Logic.symbol
val make_sequence_at_symbol : Types.ty -> Logic.symbol
val make_rank_term : Types.ty -> Logic.term -> Logic.term
val make_float_equal : Logic.term -> Logic.term -> Logic.term
val make_power_term : Logic.term -> Logic.term -> Logic.term
val make_log_term : Logic.term -> Logic.term
