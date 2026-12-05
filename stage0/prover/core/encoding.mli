val find_bounds : Types.ty -> (Z.t * Z.t) option
val find_float_format : Types.ty -> (int * int) option
val make_constructor_symbol : Types.ty -> string option -> 'a Logic.Symbol.t

val find_visible_type :
  State.environment -> Types.ty -> (Types.type_interface * Types.substitution) option

val find_constructors :
  State.environment -> Types.ty -> (string option * (string * Types.ty) list) list option

val find_representation :
  State.environment -> Types.ty -> (string option * (string * Types.ty) list) list option

val find_storage_element : Types.ty -> Types.ty option

val find_storage_wrapper :
  ?visible_only:bool -> State.environment -> Types.ty -> (string * Types.ty * Types.ty) option

val sort_of : Types.ty -> Logic.sort
val sequence_path : Path.t
val make_sequence_type : Types.ty -> Types.ty
val is_hidden_from : Lookups.t -> current:Path.t -> Types.ty -> bool

val list_constructors :
  State.environment -> Types.ty -> (Logic.symbol * (Logic.symbol * Logic.sort) list) list option

val test_variant : State.environment -> Query.t -> Types.ty -> string -> Logic.term -> Logic.term
val is_equality_identity : State.environment -> ?seen:Types.ty list -> Types.ty -> bool
val make_in_range : Types.ty -> Logic.term -> Logic.term

val make_in_values :
  Types.ty -> Logic.term -> low:Logic.term -> high:Logic.term -> inclusive:bool -> Logic.term

val count_values : Types.ty -> low:Logic.term -> high:Logic.term -> inclusive:bool -> Logic.term
val offset_value : Types.ty -> low:Logic.term -> Logic.term -> Logic.term
val arrive : State.symbolic_state -> string -> Types.ty -> Logic.term

val list_definition_bounds :
  Lookups.t -> current:Path.t -> condition:Types.condition -> Interface.Impls.bounds

val substitute_declared_type : State.symbolic_state -> Types.ty -> Types.ty
val substitute_type : State.symbolic_state -> Types.ty -> Types.ty
val find_local_type : State.symbolic_state -> Locals.key -> Types.ty option

val find_impl :
  State.environment -> Types.trait_reference -> Types.ty -> (Path.t * Types.substitution) option

val select_field :
  State.environment -> Types.ty -> string option -> string -> Logic.term -> Logic.term

val replace_field :
  State.environment -> Types.ty -> string option -> string -> Logic.term -> Logic.term -> Logic.term

val find_root : State.symbolic_state -> Locals.local -> (Types.ty * Logic.term) option
val find_changed_part : State.symbolic_state -> State.changed_part -> (Types.ty * Logic.term) option

val replace_part :
  State.environment ->
  Types.ty ->
  Logic.term ->
  string list ->
  (Types.ty -> Logic.term -> Logic.term) ->
  Logic.term option
