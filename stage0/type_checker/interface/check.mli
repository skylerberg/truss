val list_application_diagnostics :
  Lookups.t ->
  from:Path.module_ ->
  list_bounds:Impls.bounds ->
  (Syntax.id * Types.application) list ->
  Catalog.Interface.t list

val list_diagnostics : Lookups.elaboration -> Names.key -> Catalog.Interface.t list
