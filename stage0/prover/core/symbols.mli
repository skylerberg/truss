type t

val create : unit -> t
val make_variable : ?numbers:int list -> string -> Logic.symbol
val fresh_name : t -> string -> Logic.symbol
val fresh_constant : t -> string -> Logic.sort -> Logic.symbol
val fresh : t -> string -> Logic.sort -> Logic.term
val with_binders : t -> (Logic.symbol * Logic.sort) list -> (unit -> 'a) -> 'a
val mark : t -> int
val decl_mark : t -> int
val is_fresh_between : int -> int -> Logic.symbol -> bool
val mentions_fresh_since : int -> Logic.term -> bool
val declare : t -> Logic.declaration -> unit
val find_argument_sorts : t -> Logic.symbol -> Logic.sort list option
val is_defined : t -> Logic.symbol -> bool
val list_declarations : t -> Logic.declaration list
val list_declarations_since : t -> int -> Logic.declaration list
