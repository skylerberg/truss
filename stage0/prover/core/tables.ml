module Symbol_table = Hashtbl.Make (Structural_key.Make (struct
  type t = Logic.symbol
end))

module Term_table = Hashtbl.Make (struct
  type t = Logic.term

  let equal = ( = )
  let hash = Logic.hash_term
end)

module Type_table = Hashtbl.Make (struct
  type t = Types.ty

  let equal = Types.equal
  let hash = Hashtbl.hash
end)

module Path_table = Hashtbl.Make (struct
  type t = Path.t

  let equal = Path.equal
  let hash = Hashtbl.hash
end)
