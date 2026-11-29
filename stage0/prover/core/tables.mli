module Symbol_table : Hashtbl.S with type key = Logic.symbol
module Term_table : Hashtbl.S with type key = Logic.term
module Type_table : Hashtbl.S with type key = Types.ty
module Path_table : Hashtbl.S with type key = Path.t
