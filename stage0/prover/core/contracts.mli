type clauses = {
  callee : Env.source;
  parameters : Mir.parameter list;
  conditional_uses : Mir.conditional_use list;
  requires : Mir.requirement list;
  ensures : Mir.formula list;
  decreases : Mir.formula list;
  costs : Mir.cost list;
  callbacks : (int * Mir.callback) list;
  inherited : bool;
  bindings : Types.substitution;
}

type contract = {
  callee_clauses : clauses;
  trait_clauses : clauses option;
  restated_clauses : clauses list;
  is_logic_function : bool;
  result_kind : [ `Returns | `Lends ];
}

val make_trait_substitution : Lookups.t -> Types.trait_reference -> Types.ty -> Types.substitution
val keep_holding : Env.t -> substitution:Types.substitution -> clauses -> clauses
val list_modified_parts : Env.t -> Path.t -> int -> Types.modified list option
val find_callee_clauses : Env.t -> Path.t -> clauses option
val select_precondition_clauses : contract -> clauses
val list_clause_sets : contract -> clauses list
val find_inherited_clauses : Env.t -> Path.t -> (clauses * Types.substitution) option
val find_function_contract : Env.t -> Path.t -> contract option
val list_added_clauses : Env.t -> Path.t -> (clauses * Types.substitution) list

val list_restated_clauses :
  Env.t ->
  packages:Path.package list ->
  self_type:Types.ty ->
  Types.trait_reference ->
  string ->
  (Types.trait_reference * clauses) list

val find_capability_contract : Env.t -> Path.t -> string -> contract option

val find_method_contract :
  Env.t -> Types.trait_reference -> string -> Types.evidence -> contract option

val find_promiser : Env.source -> Path.t
val list_impl_packages : Env.t -> Types.ty -> Path.package list
val list_type_clauses : Env.t -> Types.ty -> (Env.source * Mir.type_clauses) option
val has_invariants : Env.t -> Types.ty -> bool
val has_deep_validity : Env.t -> Types.ty -> bool

val list_law_proofs :
  Lookups.t ->
  Path.package ->
  Types.trait_reference ->
  Types.ty ->
  (string * (Env.source * Types.substitution)) list

val list_impl_holes :
  Lookups.t -> Resolve.Names.key -> (Resolve.Names.key * Obligation.location) list

val list_law_holes :
  Lookups.t ->
  Path.t ->
  Types.trait_reference ->
  Types.ty ->
  string ->
  (Resolve.Names.key * Obligation.location) list
