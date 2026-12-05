type stated =
  | In_range of Logic.symbol
  | Field_in_range of Logic.term
  | Value_of of Logic.symbol
  | Contract_of of Logic.symbol
  | Limited_link of Logic.symbol
  | Array_length of Logic.symbol
  | Ranked_model of Logic.symbol
  | Ranked_elements of Types.ty
  | Method_cost_bound of Logic.symbol
  | Law_of of Types.trait_reference * Types.ty * string
  | Law_of_smaller_values of Types.trait_reference * Types.ty * string

module Symbol_table : Hashtbl.S with type key = Logic.symbol
module Term_table : Hashtbl.S with type key = Logic.term

module Type_key : sig
  type t = Types.ty

  val equal : t -> t -> bool
  val hash : t -> int
  val compare : t -> t -> int
end

module Type_table : Hashtbl.S with type key = Types.ty
module Path_table : Hashtbl.S with type key = Path.t
module Stated_table : Hashtbl.S with type key = stated
