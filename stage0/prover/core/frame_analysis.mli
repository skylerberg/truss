val collect_modified_parts :
  Places.context -> Store.t -> Mir.block list -> (Locals.local * string list) list

val build_changed_parts :
  Places.context -> Store.t -> (Locals.local * string list) list -> Loop_costs.changed_part list

val collect_preserved_invariants :
  Places.context ->
  Store.t ->
  (Locals.local * string list) list ->
  (Locals.local * Types.ty * Catalog.Prover.value * Logic.term) list

val assume_preserved_invariants :
  Vc.builder ->
  Places.context ->
  Store.t ->
  (Locals.local * Types.ty * Catalog.Prover.value * Logic.term) list ->
  unit

val assert_preserved_invariants :
  Vc.builder ->
  Places.context ->
  Obligation.location ->
  Store.t ->
  (Locals.local * Types.ty * Catalog.Prover.value * Logic.term) list ->
  unit
