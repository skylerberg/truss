val find :
  Interface.Lookups.t ->
  elaboration:Interface.Lookups.elaboration ->
  Names.key ->
  definition:Syntax.definition ->
  capability_uses:Types.capability_set ->
  Catalog.diagnostic list
