type element_write = {
  term : Logic.term;
  bounds_checks : Vc.check list;
  frame_assumptions : Logic.term list;
  commit_assumptions : Logic.term list;
  invariant_checks : Vc.check list;
}

val make_length : Types.ty -> Logic.term -> Logic.term
val make_at : Types.ty -> Logic.term -> Logic.term -> Logic.term
val make_storage_type : Types.ty -> Types.ty
val model_of : Env.t -> Types.ty -> Logic.term -> (Types.ty * Logic.term) option

val read_element :
  Env.t ->
  source:Env.source ->
  origin:Core.origin ->
  is_ghost:bool ->
  ?assume_valid:bool ->
  Types.ty ->
  Logic.term ->
  Logic.term ->
  Vc.evaluated

val read_storage_element :
  Env.t ->
  source:Env.source ->
  origin:Core.origin ->
  is_ghost:bool ->
  Types.ty ->
  Logic.term ->
  Logic.term ->
  Vc.evaluated

val write_element :
  Env.t ->
  Symbols.t ->
  source:Env.source ->
  origin:Core.origin ->
  Types.ty ->
  Logic.term ->
  Logic.term ->
  Logic.term ->
  element_write

val read_range :
  Env.t ->
  Symbols.t ->
  source:Env.source ->
  origin:Core.origin ->
  is_ghost:bool ->
  Types.ty ->
  Logic.term ->
  Logic.term ->
  Logic.term option ->
  Vc.evaluated

val write_range :
  Env.t ->
  Symbols.t ->
  source:Env.source ->
  origin:Core.origin ->
  Types.ty ->
  Logic.term ->
  Logic.term ->
  Logic.term option ->
  Logic.term ->
  Vc.evaluated

val make_empty_sum_axiom : Symbols.t -> Types.ty -> Logic.term -> Logic.term

val make_append_axioms :
  Symbols.t -> Types.ty -> Logic.term -> Logic.term -> Logic.term -> Logic.term list

val build_array : Env.t -> Symbols.t -> Types.ty -> Logic.term list -> Logic.term * Logic.term list

val eval_literal :
  Env.t -> Symbols.t -> Language.Literal.t -> Types.ty -> Logic.term * Logic.term list

val eval_map :
  Env.t ->
  Symbols.t ->
  source:Env.source ->
  origin:Core.origin ->
  Types.ty ->
  (Logic.term * Logic.term * Core.origin) list ->
  Vc.evaluated
