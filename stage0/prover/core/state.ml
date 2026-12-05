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

and symbolic_state = {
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

let remove_temporary_locals locals =
  Locals.filter
    (fun key _ -> match key with Locals.Core_local _ | Ghost _ -> true | Mir_local _ -> false)
    locals

let make_empty_state ?(substitution = Types.no_substitution) ?(is_ghost = false)
    ?(available = Types.no_capabilities) environment query source =
  {
    environment;
    query;
    source;
    locals = Locals.empty;
    types = Locals.empty;
    old_locals = Locals.empty;
    result = None;
    condition = Logic.Boolean true;
    makes_obligations = true;
    is_ghost;
    bound = [];
    binders = [];
    substitution;
    aliases = Locals.empty;
    lends = Locals.empty;
    callbacks = [];
    spent = [];
    conditional_counters = [];
    available;
    provided = [];
    validating = [];
    instantiating = [];
    callees_whose_requires_are_read = [];
    obligation_condition = [];
    is_reading_callback = false;
    terminates = environment.terminates;
    lent_part_type = None;
    definition_entry = None;
    ghost_functions = [||];
    visited = None;
    final_result = None;
  }

let enter_top_level ?(bound = []) (symbolic_state : symbolic_state) =
  {
    symbolic_state with
    condition = Logic.Boolean true;
    bound;
    binders = [];
    makes_obligations = false;
    aliases = Locals.empty;
    lends = Locals.empty;
    spent = [];
    conditional_counters = [];
    available = Types.no_capabilities;
    provided = [];
    obligation_condition = [];
    is_reading_callback = false;
  }

let make_clause_state ?(locals = Locals.empty) ?(types = Locals.empty) ?old_locals ?(result = None)
    ?(substitution = Types.no_substitution) ?(callbacks = []) (symbolic_state : symbolic_state)
    source =
  {
    (make_empty_state symbolic_state.environment symbolic_state.query source) with
    locals;
    types;
    old_locals = Option.value old_locals ~default:locals;
    result;
    condition = symbolic_state.condition;
    makes_obligations = false;
    is_ghost = symbolic_state.is_ghost;
    bound = symbolic_state.bound;
    binders = symbolic_state.binders;
    substitution;
    callbacks;
    validating = symbolic_state.validating;
    instantiating = symbolic_state.instantiating;
    callees_whose_requires_are_read = symbolic_state.callees_whose_requires_are_read;
    terminates = symbolic_state.terminates;
    definition_entry = symbolic_state.definition_entry;
  }

let in_caller_context ~(from : symbolic_state) (symbolic_state : symbolic_state) =
  {
    symbolic_state with
    query = from.query;
    condition = from.condition;
    bound = from.bound;
    binders = from.binders;
    validating = from.validating;
    instantiating = from.instantiating;
    callees_whose_requires_are_read = from.callees_whose_requires_are_read;
  }

let enter_body ?(remove_temporaries = false) ?is_ghost ?available ?terminates
    (symbolic_state : symbolic_state) =
  {
    symbolic_state with
    locals =
      (if remove_temporaries then remove_temporary_locals symbolic_state.locals
       else symbolic_state.locals);
    aliases = Locals.empty;
    lends = Locals.empty;
    is_ghost = Option.value is_ghost ~default:symbolic_state.is_ghost;
    available = Option.value available ~default:symbolic_state.available;
    terminates = Option.value terminates ~default:symbolic_state.terminates;
  }

let restrict (symbolic_state : symbolic_state) condition =
  { symbolic_state with condition = Logic.conjoin_condition symbolic_state.condition condition }

let is_unreachable (symbolic_state : symbolic_state) =
  match symbolic_state.condition with Logic.Boolean false -> true | _ -> false

let restrict_unless_proven (symbolic_state : symbolic_state) precondition =
  if symbolic_state.makes_obligations then symbolic_state else restrict symbolic_state precondition

let collapse_unchanged_condition ~(outer : symbolic_state) ~(entered : symbolic_state)
    (after : symbolic_state) =
  if after.condition == entered.condition then { after with condition = outer.condition } else after

let without_obligations (symbolic_state : symbolic_state) =
  { symbolic_state with makes_obligations = false }

let with_obligations (symbolic_state : symbolic_state) =
  { symbolic_state with makes_obligations = true }

let run_without_obligations (symbolic_state : symbolic_state) run =
  Option.map
    (fun (after : symbolic_state) ->
      { after with makes_obligations = symbolic_state.makes_obligations })
    (run (without_obligations symbolic_state))

let with_bound (symbolic_state : symbolic_state) bound =
  { symbolic_state with bound = bound @ symbolic_state.bound }

let under_binder (symbolic_state : symbolic_state) symbol sort premise =
  let bound =
    if List.mem symbol symbolic_state.bound then symbolic_state.bound
    else symbol :: symbolic_state.bound
  in
  restrict
    { symbolic_state with bound; binders = (symbol, sort, premise) :: symbolic_state.binders }
    premise

let filter_binders (symbolic_state : symbolic_state) keep =
  { symbolic_state with binders = List.filter keep symbolic_state.binders }

let outside_binders ?(clear_binders = false) (symbolic_state : symbolic_state) =
  if clear_binders then { symbolic_state with binders = []; condition = Logic.Boolean true }
  else
    let binder_names = List.map (fun (name, _, _) -> name) symbolic_state.binders in
    let outer_conditions =
      List.filter
        (fun conjunct -> not (Logic.mentions binder_names conjunct))
        (Logic.list_conjuncts symbolic_state.condition)
    in
    { symbolic_state with condition = Logic.conjunction outer_conditions }

let bind (symbolic_state : symbolic_state) local ty term =
  {
    symbolic_state with
    locals = Locals.add local term symbolic_state.locals;
    types = Locals.add local ty symbolic_state.types;
  }

let update_local (symbolic_state : symbolic_state) local term =
  { symbolic_state with locals = Locals.add local term symbolic_state.locals }

let snapshot_entry (symbolic_state : symbolic_state) =
  { symbolic_state with old_locals = symbolic_state.locals }

let at_entry (symbolic_state : symbolic_state) =
  { symbolic_state with locals = symbolic_state.old_locals }

let with_result (symbolic_state : symbolic_state) result = { symbolic_state with result }

let with_final_result (symbolic_state : symbolic_state) final =
  { symbolic_state with final_result = Some final }

let with_visited (symbolic_state : symbolic_state) visited = { symbolic_state with visited }

let bind_alias (symbolic_state : symbolic_state) key ty place =
  {
    symbolic_state with
    aliases = Locals.add key [ (Logic.Boolean true, place) ] symbolic_state.aliases;
    types = Locals.add key ty symbolic_state.types;
  }

let bind_lend (symbolic_state : symbolic_state) key end_lend =
  {
    symbolic_state with
    lends = Locals.add key [ (Logic.Boolean true, end_lend) ] symbolic_state.lends;
  }

let drop_locals (symbolic_state : symbolic_state) keys =
  let remove map = List.fold_left (fun map key -> Locals.remove key map) map keys in
  {
    symbolic_state with
    locals = remove symbolic_state.locals;
    aliases = remove symbolic_state.aliases;
    lends = remove symbolic_state.lends;
  }

let bind_callback (symbolic_state : symbolic_state) term function_type known =
  { symbolic_state with callbacks = (term, (function_type, known)) :: symbolic_state.callbacks }

let set_costs ?conditional_counters (symbolic_state : symbolic_state) spent =
  {
    symbolic_state with
    spent;
    conditional_counters =
      Option.value conditional_counters ~default:symbolic_state.conditional_counters;
  }

let stop_counting (symbolic_state : symbolic_state) =
  { symbolic_state with spent = []; conditional_counters = [] }

let copy_costs ~(from : symbolic_state) (symbolic_state : symbolic_state) =
  { symbolic_state with spent = from.spent; conditional_counters = from.conditional_counters }

let run_providing (symbolic_state : symbolic_state) provided run =
  let pop (inside : symbolic_state) = { inside with provided = symbolic_state.provided } in
  run ~pop { symbolic_state with provided = provided :: symbolic_state.provided }

let run_as_specification ?is_ghost ?holds_when (symbolic_state : symbolic_state) read =
  let after, value =
    read
      {
        symbolic_state with
        is_ghost = Option.value is_ghost ~default:symbolic_state.is_ghost;
        spent = [];
        conditional_counters = [];
        available = Types.no_capabilities;
        provided = [];
        obligation_condition = Option.value holds_when ~default:symbolic_state.obligation_condition;
      }
  in
  ( {
      after with
      is_ghost = symbolic_state.is_ghost;
      spent = symbolic_state.spent;
      conditional_counters = symbolic_state.conditional_counters;
      available = symbolic_state.available;
      provided = symbolic_state.provided;
      obligation_condition = symbolic_state.obligation_condition;
      is_reading_callback = symbolic_state.is_reading_callback;
    },
    value )

let reading_callback (symbolic_state : symbolic_state) read =
  read { symbolic_state with is_reading_callback = true }

let run_reading_callback (symbolic_state : symbolic_state) read =
  let after, value = reading_callback symbolic_state read in
  ({ after with is_reading_callback = symbolic_state.is_reading_callback }, value)

let guard_validating (symbolic_state : symbolic_state) ty =
  { symbolic_state with validating = ty :: symbolic_state.validating }

let guard_instantiation (symbolic_state : symbolic_state) path size =
  { symbolic_state with instantiating = (path, size) :: symbolic_state.instantiating }

let guard_requires (symbolic_state : symbolic_state) path =
  {
    symbolic_state with
    callees_whose_requires_are_read = path :: symbolic_state.callees_whose_requires_are_read;
  }

let with_definition_entry (symbolic_state : symbolic_state) entry =
  { symbolic_state with definition_entry = Some entry }

let with_lent_part_type (symbolic_state : symbolic_state) ty =
  { symbolic_state with lent_part_type = Some ty }

let with_ghost_functions (symbolic_state : symbolic_state) ghost_functions =
  { symbolic_state with ghost_functions }

let join_state (first : symbolic_state) ~condition ~locals ~types ~aliases ~lends ~spent ~result
    ~final_result =
  { first with condition; locals; types; aliases; lends; spent; result; final_result }
