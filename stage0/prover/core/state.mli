type source = { key : Names.key; definition : Path.t }

type clauses = {
  callee : source;
  parameters : Mir.parameter list;
  conditional_uses : Mir.conditional_use list;
  requires : Mir.requirement list;
  ensures : Mir.formula list;
  decreases : Mir.formula list;
  costs : Mir.cost list;
  expected_costs : Mir.cost list;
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

type ruled_out = { capability : Types.capability; condition : Catalog.Prover.quoted list }
type kept = Every_capability | Capabilities of Types.capability list
type obligation_policy = { keeps : kept; ruled_out : ruled_out option }

type environment = {
  lookups : Lookups.t;
  current : Path.t;
  node : Path.t;
  home : Names.key;
  condition : Types.condition;
  bounds : Interface.Impls.bounds;
  disjoint : (Mir.node list * Mir.node list) list;
  inherits_precondition : bool;
  ranking : bool;
  terminates : bool;
  measures : Mir.formula list;
  termination : Size_change.verdict Lazy.t;
  proven_laws : (Types.trait_reference * Types.ty) option;
  inductive_heads : Path.t list;
  policy : obligation_policy;
  memos : Private_state.t;
  read_formula :
    symbolic_state -> Mir.formula -> arguments:Logic.term list -> symbolic_state * Logic.term;
  run_body : symbolic_state -> lambdas:Mir.body array -> Mir.body -> body_exits;
}

and known_function =
  | Named of {
      path : Path.t;
      contract : contract;
      substitution_of : clauses -> Types.substitution;
      type_arguments : Types.argument list;
      group_member : Path.t option;
      may_abort : bool;
    }
  | Own of { name : string; callback : Mir.callback; inherited : symbolic_state option }

and symbolic_state = private {
  environment : environment;
  query : Query.t;
  source : source;
  locals : Logic.term Locals.t;
  types : Types.ty Locals.t;
  old_locals : Logic.term Locals.t;
  result : Logic.term option;
  condition : Logic.term;
  makes_obligations : bool;
  is_ghost : bool;
  bound : Logic.symbol list;
  binders : (Logic.symbol * Logic.sort * Logic.term) list;
  substitution : Types.substitution;
  visited : Logic.term option;
  final_result : Logic.term option;
  spent : (Costs.counter * Logic.term) list;
  conditional_counters : Costs.counter list;
  aliases : (Logic.term * Mir.place) list Locals.t;
  lends : (Logic.term * (symbolic_state -> Logic.term -> symbolic_state)) list Locals.t;
  callbacks : (Logic.term * (Types.function_type * known_function)) list;
  available : Types.capability_set;
  provided : Mir.provided list list;
  validating : Types.ty list;
  instantiating : (Path.t * int) list;
  callees_whose_requires_are_read : Path.t list;
  obligation_condition : Types.condition;
  is_reading_callback : bool;
  terminates : bool;
  lent_part_type : Types.ty option;
  definition_entry : definition_entry option;
  ghost_functions : Logic.symbol array;
}

and definition_entry = {
  entry_measures : Logic.term list;
  entry_ranks : ranked_value list;
  induction_bound : Logic.term option;
}

and ranked_value = { position : int; type_ : Types.ty; value : Logic.term }

and function_exit = {
  symbolic_state : symbolic_state;
  returned : Logic.term option;
  return_origin : Source.origin;
}

and lent_part = { lent_state : symbolic_state; lent_origin : Source.origin }
and body_exits = { returns : function_exit list; lends : lent_part list }

type changed_part = {
  root : Locals.local;
  root_description : Catalog.Prover.value;
  fields : string list;
}

type passed_place = {
  read : symbolic_state -> Logic.term;
  write : symbolic_state -> Logic.term -> symbolic_state * (symbolic_state -> unit);
}

type passed = {
  position : int;
  mode : Language.Mode.t;
  origin : Source.origin option;
  passed_place : passed_place option;
  type_ : Types.ty;
  term : Logic.term;
  is_lent_capture : bool;
}

type lambda_code = { code : Mir.body; lambdas : Mir.body array }

type call_argument =
  | Value_argument of passed
  | Lambda_argument of {
      position : int;
      mode : Language.Mode.t;
      site : Invocation.site;
      lambda : lambda_code;
    }

val make_empty_state :
  ?substitution:Types.substitution ->
  ?is_ghost:bool ->
  ?available:Types.capability_set ->
  environment ->
  Query.t ->
  source ->
  symbolic_state

val enter_top_level : ?bound:Logic.symbol list -> symbolic_state -> symbolic_state

val make_clause_state :
  ?locals:Logic.term Locals.t ->
  ?types:Types.ty Locals.t ->
  ?old_locals:Logic.term Locals.t ->
  ?result:Logic.term option ->
  ?substitution:Types.substitution ->
  ?callbacks:(Logic.term * (Types.function_type * known_function)) list ->
  symbolic_state ->
  source ->
  symbolic_state

val in_caller_context : from:symbolic_state -> symbolic_state -> symbolic_state

val enter_body :
  ?remove_temporaries:bool ->
  ?is_ghost:bool ->
  ?available:Types.capability_set ->
  ?terminates:bool ->
  symbolic_state ->
  symbolic_state

val restrict : symbolic_state -> Logic.term -> symbolic_state
val is_unreachable : symbolic_state -> bool
val restrict_unless_proven : symbolic_state -> Logic.term -> symbolic_state

val collapse_unchanged_condition :
  outer:symbolic_state -> entered:symbolic_state -> symbolic_state -> symbolic_state

val without_obligations : symbolic_state -> symbolic_state
val with_obligations : symbolic_state -> symbolic_state

val run_without_obligations :
  symbolic_state -> (symbolic_state -> symbolic_state option) -> symbolic_state option

val with_bound : symbolic_state -> Logic.symbol list -> symbolic_state
val under_binder : symbolic_state -> Logic.symbol -> Logic.sort -> Logic.term -> symbolic_state

val filter_binders :
  symbolic_state -> (Logic.symbol * Logic.sort * Logic.term -> bool) -> symbolic_state

val outside_binders : ?clear_binders:bool -> symbolic_state -> symbolic_state
val bind : symbolic_state -> Locals.key -> Types.ty -> Logic.term -> symbolic_state
val update_local : symbolic_state -> Locals.key -> Logic.term -> symbolic_state
val snapshot_entry : symbolic_state -> symbolic_state
val at_entry : symbolic_state -> symbolic_state
val with_result : symbolic_state -> Logic.term option -> symbolic_state
val with_final_result : symbolic_state -> Logic.term -> symbolic_state
val with_visited : symbolic_state -> Logic.term option -> symbolic_state
val bind_alias : symbolic_state -> Locals.key -> Types.ty -> Mir.place -> symbolic_state

val bind_lend :
  symbolic_state -> Locals.key -> (symbolic_state -> Logic.term -> symbolic_state) -> symbolic_state

val drop_locals : symbolic_state -> Locals.key list -> symbolic_state

val bind_callback :
  symbolic_state -> Logic.term -> Types.function_type -> known_function -> symbolic_state

val set_costs :
  ?conditional_counters:Costs.counter list ->
  symbolic_state ->
  (Costs.counter * Logic.term) list ->
  symbolic_state

val stop_counting : symbolic_state -> symbolic_state
val copy_costs : from:symbolic_state -> symbolic_state -> symbolic_state

val run_providing :
  symbolic_state ->
  Mir.provided list ->
  (pop:(symbolic_state -> symbolic_state) -> symbolic_state -> 'a) ->
  'a

val run_as_specification :
  ?is_ghost:bool ->
  ?holds_when:Types.condition ->
  symbolic_state ->
  (symbolic_state -> symbolic_state * 'a) ->
  symbolic_state * 'a

val reading_callback : symbolic_state -> (symbolic_state -> 'a) -> 'a

val run_reading_callback :
  symbolic_state -> (symbolic_state -> symbolic_state * 'a) -> symbolic_state * 'a

val guard_validating : symbolic_state -> Types.ty -> symbolic_state
val guard_instantiation : symbolic_state -> Path.t -> int -> symbolic_state
val guard_requires : symbolic_state -> Path.t -> symbolic_state
val with_definition_entry : symbolic_state -> definition_entry -> symbolic_state
val with_lent_part_type : symbolic_state -> Types.ty -> symbolic_state
val with_ghost_functions : symbolic_state -> Logic.symbol array -> symbolic_state

val join_state :
  symbolic_state ->
  condition:Logic.term ->
  locals:Logic.term Locals.t ->
  types:Types.ty Locals.t ->
  aliases:(Logic.term * Mir.place) list Locals.t ->
  lends:(Logic.term * (symbolic_state -> Logic.term -> symbolic_state)) list Locals.t ->
  spent:(Costs.counter * Logic.term) list ->
  result:Logic.term option ->
  final_result:Logic.term option ->
  symbolic_state
