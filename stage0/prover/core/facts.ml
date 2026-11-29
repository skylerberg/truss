type unsupported = {
  location : Obligation.location;
  construct : Catalog.Prover.construct;
  foreign_definition : Path.t option;
}

exception Unsupported of unsupported

let is_home_source (environment : State.environment) (source : State.source) =
  source.key = environment.home && Path.equal source.definition environment.home.path

let is_home (frame : State.frame) = is_home_source frame.environment frame.source

let is_in_home_package (frame : State.frame) =
  Path.compare_package
    (Path.locate_package frame.source.definition)
    (Path.locate_package frame.environment.home.path)
  = 0

let raise_unsupported location construct =
  raise (Unsupported { location; construct; foreign_definition = None })

let run_in_source (frame : State.frame) read =
  try read ()
  with Unsupported ({ foreign_definition = None; _ } as unsupported) when not (is_home frame) ->
    raise (Unsupported { unsupported with foreign_definition = Some frame.source.definition })

let raise_bug format = Compiler_bug.raise_bug ~stage:"Prover" format

let list_method_type_arguments (trait : Types.trait_reference) ~self_type arguments =
  trait.trait_arguments @ (Types.Type self_type :: arguments)

let read_parameter_name (parameter : Mir.parameter) =
  match Mir.find_local_name parameter.local with
  | Some name -> name
  | None -> raise_bug "a parameter that no definition names"

let list_clauses (requires : Mir.requirement list) =
  List.map (fun (requirement : Mir.requirement) -> requirement.clause) requires

let declare_value_symbol (frame : State.frame) name sort =
  match List.rev frame.binders with
  | [] ->
      Query.declare frame.query (Logic.Constant (name, sort));
      Logic.Symbol name
  | outermost_first ->
      Query.declare frame.query
        (Logic.Function (name, List.map (fun (_, sort, _) -> sort) outermost_first, sort));
      Logic.Apply (name, List.map (fun (bound, _, _) -> Logic.Symbol bound) outermost_first)

let declare_fresh (frame : State.frame) label sort =
  declare_value_symbol frame (Query.make_ordered_fresh_name frame.query label) sort

let close_over_binders (frame : State.frame) term =
  let names = List.map (fun (name, _, _) -> name) frame.binders in
  if Logic.mentions (List.filter (fun name -> not (List.mem name names)) frame.bound) term then None
  else if not (Logic.mentions names term) then Some term
  else
    let outermost_first = List.rev frame.binders in
    Some
      (Logic.forall
         ( List.map (fun (name, sort, _) -> (name, sort)) outermost_first,
           Logic.( ==> )
             (Logic.conjunction (List.map (fun (_, _, premise) -> premise) outermost_first))
             term ))

let add_theorem (frame : State.frame) ~because theorem =
  if not (Logic.mentions frame.bound theorem) then Query.add_theorem frame.query ~because theorem
  else Query.add_scoped_fact frame.query ~bound:frame.bound theorem

let define (frame : State.frame) defined value =
  let definition = Logic.equal defined value in
  if Logic.mentions frame.bound definition then
    Query.add_scoped_fact frame.query ~bound:frame.bound definition
  else Query.define frame.query defined value

let assume (frame : State.frame) term =
  match term with
  | Logic.Boolean true -> ()
  | _ ->
      if not (Logic.mentions frame.bound term || Logic.mentions frame.bound frame.condition) then
        Query.assume frame.query ~under:frame.condition term
      else Query.add_scoped_fact frame.query ~bound:frame.bound (Logic.( ==> ) frame.condition term)

let locate_source environment source origin =
  if is_home_source environment source then Obligation.Node origin else Whole_definition

let locate (frame : State.frame) origin = locate_source frame.environment frame.source origin

let remove_panic (uses : Types.capability_set) =
  Types.replace_capabilities
    (function
      | Types.Capability_unless_values _ | Types.Built_in Panic -> Some Types.no_capabilities
      | _ -> None)
    uses

let quote (source : State.source) origin : Catalog.Prover.quoted = { key = source.key; origin }
let empty_costs : State.cost_state = { spent = []; conditional_counters = []; blocked_holders = [] }

let empty_capabilities : State.capability_state =
  { available = Types.no_capabilities; declared_uses = None; provided = [] }

let empty_guards : State.recursion_guards =
  { validating = []; instantiating = []; callees_whose_requires_are_read = [] }

let empty_reading : State.reading_state =
  { obligation_condition = []; requires_being_read = None; is_reading_callback = false }

let make_empty_frame (environment : State.environment) (query : Query.t) source =
  {
    State.environment;
    query;
    source;
    entry = [];
    locals = Locals.empty;
    types = Locals.empty;
    old_locals = Locals.empty;
    self = None;
    old_self = None;
    result = None;
    condition = Logic.Boolean true;
    makes_obligations = true;
    is_ghost = false;
    bound = [];
    binders = [];
    substitution = Types.no_substitution;
    self_type = None;
    aliases = Locals.empty;
    lends = Locals.empty;
    callbacks = [];
    costs = empty_costs;
    capabilities = empty_capabilities;
    guards = empty_guards;
    reading = empty_reading;
    terminates = environment.terminates;
    lent_part_type = None;
    definition_entry = None;
    visited = None;
    final_result = None;
  }

let enter_top_level ?(bound = []) (frame : State.frame) =
  {
    frame with
    condition = Logic.Boolean true;
    bound;
    binders = [];
    makes_obligations = false;
    aliases = Locals.empty;
    lends = Locals.empty;
    costs = empty_costs;
    capabilities = empty_capabilities;
    reading = empty_reading;
  }

let run_once_at_top_level (frame : State.frame) stated run =
  Query.run_once frame.query stated (fun () -> run (enter_top_level frame))

let run_in_axiom_scope (frame : State.frame) bound read =
  let inside = enter_top_level ~bound frame in
  Query.run_in_scope frame.query bound (fun () -> read inside)

let make_clause_frame ?(locals = Locals.empty) ?(types = Locals.empty) ?old_locals ?(self = None)
    ?old_self ?(self_type = None) ?(result = None) ?(substitution = Types.no_substitution)
    ?(callbacks = []) (frame : State.frame) source =
  let old_locals = Option.value old_locals ~default:locals in
  let old_self = Option.value old_self ~default:self in
  {
    (make_empty_frame frame.environment frame.query source) with
    locals;
    types;
    old_locals;
    self;
    old_self;
    self_type;
    result;
    condition = frame.condition;
    makes_obligations = false;
    is_ghost = frame.is_ghost;
    bound = frame.bound;
    binders = frame.binders;
    substitution;
    callbacks;
    guards = frame.guards;
    terminates = frame.terminates;
    definition_entry = frame.definition_entry;
  }

let bind (frame : State.frame) local ty term =
  {
    frame with
    State.locals = Locals.add local term frame.locals;
    types = Locals.add local ty frame.types;
  }

let restrict (frame : State.frame) condition =
  { frame with State.condition = Logic.( &&& ) frame.condition condition }

let restrict_unless_proven (frame : State.frame) precondition =
  if frame.makes_obligations then frame else restrict frame precondition

let suppose (frame : State.frame) label =
  let hypothesis = declare_fresh frame label Logic.Bool in
  (hypothesis, restrict frame hypothesis)
