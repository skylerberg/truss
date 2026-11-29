type decision = Always | In_run of Types.condition | Elsewhere of Types.condition option

val decide_available :
  Lookups.t ->
  current:Path.t ->
  condition:Types.condition ->
  Types.capability_set ->
  Types.capability_set

val decide : Env.t -> substitution:Types.substitution -> Types.condition -> decision
val find_obligation_condition : decision -> Types.condition option
