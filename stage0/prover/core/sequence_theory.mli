val axioms_for_sequence : Env.t -> include_ranges:bool -> Types.ty -> Logic.term list

val axioms_for_element_field :
  Env.t -> Types.ty -> variant:string option -> field:string -> Logic.term list

val axioms_for_model : Env.t -> Types.ty -> Types.ty option * Logic.term list
val make_extensionality : Symbols.t -> Types.ty -> Logic.term -> Logic.term -> Logic.term

val find_model_symbol :
  Env.t -> Types.ty -> model:Types.ty -> (Logic.symbol * Logic.sort * Logic.sort) option

val find_model_function :
  Env.t -> Symbols.t -> Types.ty -> model:Types.ty -> (Logic.term -> Logic.term) option

val axioms_for_array_model_symbol : Logic.symbol -> Types.ty -> (Types.ty * Logic.term) option
