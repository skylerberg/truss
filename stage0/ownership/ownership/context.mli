module Local_table : Hashtbl.S with type key = Mir.source_local

type owned_scrutinee = { scrutinee : Mir.source_local; is_part : bool }

module Type_table : Hashtbl.S with type key = Types.ty

type decided_type

type context = {
  lookups : Lookups.t;
  module_ : Path.module_;
  list_bounds : Interface.Impls.bounds;
  mode_keywords : (Source.node_id, Source.node_id) Hashtbl.t;
  places_without_keyword : (Mir.node, Language.Mode.t) Hashtbl.t;
  names : string Local_table.t;
  origins : Source.origin Local_table.t;
  binding_modes : Language.Mode.t Local_table.t;
  literal_views : unit Local_table.t;
  owned_scrutinees : owned_scrutinee Local_table.t;
  types : Types.ty Local_table.t;
  decided_types : decided_type Type_table.t;
  mutable parameters : Mir.source_local list;
  implements_capability : bool;
  is_constant : bool;
  mutable mutable_locals : Mir.source_local list;
  mutable diagnostics : Catalog.diagnostic list;
  mutable must_be_disjoint : (Mir.node list * Mir.node list) list;
}

val is_plain : context -> Types.ty -> bool
val is_view : context -> Types.ty -> bool
val holds_function_accepting : context -> Types.function_type -> Types.ty -> bool
val lends_nothing : context -> Types.ty -> bool
val stores_function : context -> Mir.callee -> int -> bool

val list_modified_parts :
  context -> Mir.callee -> int -> Types.ty -> Place.t -> (Place.t * Types.ty) list option

val find_place_without_keyword : context -> Source.origin -> Language.Mode.t option
val report : context -> Catalog.Ownership.t -> unit
val classify_binding_mode : context -> Place.root -> Language.Mode.t
val views_literal : context -> Place.root -> bool
val find_root : context -> Place.root -> Catalog.Ownership.root
val find_owned_scrutinee : context -> Place.root -> Catalog.Ownership.scrutinee option
val find_place : context -> Place.t -> Catalog.Ownership.place
val collect : context -> Mir.Graph.t -> mode_keywords:(Source.node_id * Source.node_id) list -> unit
val cover_with_mode_keyword : context -> Source.origin -> Source.origin Catalog.range
