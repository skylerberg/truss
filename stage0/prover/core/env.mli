type source = { key : Resolve.Names.key; definition : Path.t }
type ruled_out = { capability : Types.capability; condition : Catalog.Prover.quoted list }

type unsupported = {
  location : Obligation.location;
  construct : Catalog.Prover.construct;
  foreign_definition : Path.t option;
}

exception Unsupported of unsupported

type t = {
  lookups : Lookups.t;
  current : Path.t;
  node : Path.t;
  home : Resolve.Names.key;
  condition : Types.condition;
  bounds : Interface.Impls.bounds;
  inherits_precondition : bool;
  available : Types.capability_set;
  declared_uses : Types.capability_set option;
  ruled_out : ruled_out option;
  terminates : bool;
  measures : Mir.formula list;
  proven_laws : (Types.trait_reference * Types.ty) option;
  inductive_heads : Path.t list;
  visible_types : (Types.type_interface * Types.substitution) option Tables.Type_table.t;
  type_clauses : (source * Mir.type_clauses option Lazy.t) option Tables.Path_table.t;
  signatures : Types.signature option Tables.Path_table.t;
}

val make :
  ?node:Path.t ->
  ?condition:Types.condition ->
  ?available:Types.capability_set ->
  ?declared_uses:Types.capability_set ->
  ?ruled_out:ruled_out ->
  ?proven_laws:Types.trait_reference * Types.ty ->
  Lookups.t ->
  home:Resolve.Names.key ->
  current:Path.t ->
  terminates:bool ->
  measures:Mir.formula list ->
  inherits_precondition:bool ->
  t

val raise_bug : ('a, unit, string, 'b) format4 -> 'a

val raise_unsupported :
  ?foreign_definition:Path.t -> Obligation.location -> Catalog.Prover.construct -> 'a

val read_source_at_key : Lookups.t -> Resolve.Names.key -> source

val find_source :
  Lookups.t -> Path.t -> (source * Types.substitution * Interface.form_origin) option

val is_home : t -> source -> bool
val locate : t -> source -> Core.origin -> Obligation.location
val quote : source -> Core.origin -> Catalog.Prover.quoted
val read_parameter_name : Mir.parameter -> string
val remove_panic : Types.capability_set -> Types.capability_set
val read_signature : t -> Path.t -> Types.signature option

val list_definition_bounds :
  Lookups.t -> current:Path.t -> condition:Types.condition -> Interface.Impls.bounds

val is_in_recursion_group : t -> Path.t -> bool
val is_in_proof_cycle : t -> Path.t -> bool
