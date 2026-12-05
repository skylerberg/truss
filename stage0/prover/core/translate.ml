let make_environment ?node ?(condition = []) ?(keeps = State.Every_capability) ?ruled_out
    ?blocked_holders ?proven_laws (lookups : Lookups.t) ~home ~current ~terminates ~measures
    ~inherits_precondition =
  let node = Option.value node ~default:current in
  let inductive_heads = Cycles.list_inductive_heads lookups node in
  {
    State.lookups;
    current;
    node;
    home;
    condition;
    bounds = Encoding.list_definition_bounds lookups ~current ~condition;
    disjoint = lookups.list_must_be_disjoint home;
    inherits_precondition;
    ranking =
      (terminates && measures = [] && lookups.list_recursion_group node <> [])
      || inductive_heads <> [];
    terminates;
    measures;
    termination = lazy (lookups.find_termination node);
    blocked_holders = Option.value blocked_holders ~default:[];
    proven_laws;
    inductive_heads;
    policy = { keeps; ruled_out };
    memos = Private_state.create ();
    read_formula = Reader.read_formula;
    run_body = Reader.read_body;
  }

let make_outcome (query : Query.t) =
  {
    Obligation.obligations = Query.list_obligations query;
    holes = Query.list_holes query;
    failed_evaluations = [];
  }

let merge_outcomes (outcomes : Obligation.outcome list) : Obligation.outcome =
  {
    obligations =
      List.concat_map (fun (outcome : Obligation.outcome) -> outcome.obligations) outcomes;
    holes =
      List.sort_uniq compare
        (List.concat_map (fun (outcome : Obligation.outcome) -> outcome.holes) outcomes);
    failed_evaluations =
      List.concat_map (fun (outcome : Obligation.outcome) -> outcome.failed_evaluations) outcomes;
  }

let start_proof ?blocked_holders ?proven_laws (lookups : Lookups.t) (source : State.source) ~current
    =
  State.make_empty_state
    (make_environment lookups ?blocked_holders ?proven_laws ~home:source.key ~current
       ~terminates:false ~measures:[] ~inherits_precondition:false)
    (Query.create ~is_hidden:(Encoding.is_hidden_from lookups ~current))
    source

let is_capability_implementation (lookups : Lookups.t) (path : Path.t) =
  match path with
  | Method { owner; _ } -> (
      match Interface.Definition.find_impl_interface lookups.interface owner with
      | Some impl ->
          (Interface.Definition.read_trait_interface lookups.interface impl.implements.trait)
            .is_capability
      | None -> false)
  | _ -> false

let rec run_blocking ?blocked_holders translate =
  try translate ?blocked_holders ()
  with Counters.Blocks_credited_potential blocked_holders ->
    run_blocking ~blocked_holders translate

let bind_parameters (empty : State.symbolic_state) (parameters : Mir.parameter list) =
  let bound =
    List.fold_left
      (fun symbolic_state (parameter : Mir.parameter) ->
        let ty = Encoding.substitute_type symbolic_state parameter.type_ in
        let prefix =
          match parameter.local with
          | Self -> "self"
          | _ -> "parameter." ^ Facts.read_parameter_name parameter
        in
        let term = Encoding.arrive symbolic_state prefix ty in
        Validity.assume_valid symbolic_state ty term;
        State.bind symbolic_state (Core_local parameter.local) ty term)
      empty parameters
  in
  State.snapshot_entry bound

let read_parameter (parameter : Mir.parameter) (at : State.symbolic_state) =
  match Locals.find_opt (Core_local parameter.local) at.locals with
  | Some term -> term
  | None ->
      Facts.raise_bug "the parameter `%s` of `%s` has no value"
        (Facts.read_parameter_name parameter)
        (Names.show_key at.source.key)

let list_parameter_values (parameters : Mir.parameter list) (at : State.symbolic_state) =
  List.map (fun parameter -> read_parameter parameter at) parameters

let bind_parameter_values (entry : State.symbolic_state) (clauses : State.clauses) ~substitution
    ~list_values ?result (at : State.symbolic_state) =
  let number terms = List.mapi (fun position term -> (position, term)) terms in
  let inside =
    Contracts.make_exit_state at clauses
      ~entries:(number (list_values entry))
      ~exits:(number (list_values at))
      ~result:(Option.value result ~default:at.result)
      ~substitution
  in
  Option.fold ~none:inside ~some:(State.with_final_result inside) at.final_result

let assume_precondition (start : State.symbolic_state) (source : State.source)
    ~(own : State.clauses) ~(inherited : (State.clauses * State.symbolic_state) option)
    ~trait_requires =
  let declared_requires = Facts.list_clauses own.requires in
  let assume_own () =
    List.fold_left
      (fun symbolic_state (requirement : Mir.formula) ->
        let symbolic_state, term =
          Validity.read_specification ~holds_when:requirement.holds_when symbolic_state requirement
        in
        Facts.assume symbolic_state term;
        symbolic_state)
      start declared_requires
  in
  match (inherited, declared_requires) with
  | Some _, [] when start.environment.inherits_precondition ->
      Facts.assume start trait_requires;
      start
  | Some (trait_clauses, inside), restated :: _ when start.environment.inherits_precondition ->
      ignore
        (List.fold_left
           (fun symbolic_state (requirement : Mir.formula) ->
             let symbolic_state, term =
               Validity.read_specification ~holds_when:requirement.holds_when symbolic_state
                 requirement
             in
             Obligations.oblige ~holds_when:requirement.holds_when symbolic_state
               (Facts.locate symbolic_state requirement.origin)
               (Impl_precondition { clause = Facts.quote source requirement.origin })
               term;
             symbolic_state)
           (State.restrict start trait_requires)
           declared_requires);
      let assumed = assume_own () in
      List.iter
        (fun (requirement : Mir.formula) ->
          Obligations.oblige assumed
            (Facts.locate assumed restated.origin)
            (Trait_precondition { clause = Facts.quote trait_clauses.callee requirement.origin })
            (snd (Validity.read_specification inside requirement)))
        (Facts.list_clauses trait_clauses.requires);
      assumed
  | (Some _ | None), _ -> assume_own ()

let list_conditions ?(substitution = Types.no_substitution) capability
    (conditional_uses : Mir.conditional_use list) =
  List.concat_map
    (fun (conditional : Mir.conditional_use) ->
      if
        Types.may_use capability
          (Types.substitute_capabilities substitution
             (Types.make_capability_set [ conditional.capability ]))
      then conditional.unless
      else [])
    conditional_uses

let check_capability_conditions_against_the_trait (start : State.symbolic_state)
    (source : State.source) ~(own : State.clauses)
    ~(inherited : (State.clauses * State.symbolic_state) option) ~trait_requires =
  match inherited with
  | Some (clauses, inside) ->
      List.iter
        (fun (conditional : Mir.conditional_use) ->
          match list_conditions conditional.capability clauses.conditional_uses with
          | [] -> ()
          | trait_conditions ->
              let trait_condition =
                Logic.conjunction
                  (List.map
                     (fun (requirement : Mir.requirement) ->
                       snd (Validity.read_specification inside requirement.clause))
                     trait_conditions)
              in
              ignore
                (List.fold_left
                   (fun symbolic_state (requirement : Mir.requirement) ->
                     let symbolic_state, term =
                       Validity.read_specification symbolic_state requirement.clause
                     in
                     Obligations.oblige symbolic_state
                       (Facts.locate symbolic_state requirement.clause.origin)
                       (Impl_capability_condition
                          {
                            capability = conditional.capability;
                            clause = Facts.quote source requirement.clause.origin;
                          })
                       term;
                     symbolic_state)
                   (State.restrict (State.restrict start trait_requires) trait_condition)
                   conditional.unless))
        own.conditional_uses
  | None -> ()

let bind_inherited_callbacks (start : State.symbolic_state) ~parameters ~(own : State.clauses)
    ~(inherited : (State.clauses * State.symbolic_state) option) =
  match inherited with
  | Some (clauses, inside) when start.environment.inherits_precondition ->
      Callbacks.bind_own start
        (List.filter_map
           (fun (position, callback) ->
             if Option.is_some (List.assoc_opt position own.callbacks) then None
             else
               Option.map
                 (fun (parameter : Mir.parameter) ->
                   (parameter.local, Facts.read_parameter_name parameter, callback, Some inside))
                 (List.nth_opt parameters position))
           clauses.callbacks)
  | Some _ | None -> start

let check_callback_contracts_against_the_trait (start : State.symbolic_state) ~parameters
    ~(own : State.clauses) ~(inherited : (State.clauses * State.symbolic_state) option) =
  match inherited with
  | Some (clauses, inside) when start.environment.inherits_precondition ->
      List.iter
        (fun (position, own_callback) ->
          match List.nth_opt parameters position with
          | Some (parameter : Mir.parameter) -> (
              match Encoding.substitute_type start parameter.type_ with
              | Types.Function function_type ->
                  let trait =
                    Option.map
                      (fun callback -> (clauses.callee, inside, callback))
                      (List.assoc_opt position clauses.callbacks)
                  in
                  Callbacks.check_impl_contract start
                    ~havoc_modified:Intrinsics.havoc_modified_parts
                    ~parameter:(Facts.read_parameter_name parameter)
                    ~function_type ~own:own_callback ~trait
              | _ -> ())
          | None -> ())
        own.callbacks
  | Some _ | None -> ()

type case = {
  clauses : State.clauses;
  costs : Cost_promises.promise list;
  bind_values : ?result:Logic.term option -> State.symbolic_state -> State.symbolic_state;
}

type entered_function = {
  start : State.symbolic_state;
  cases : case list;
  code : Mir.t;
  parameters : Mir.parameter list;
  output : Types.ty option;
}

type run = {
  environment : State.environment;
  signature : Types.signature option;
  is_specification_only : bool;
  available : Types.capability_set;
}

let make_run ~substitution ~condition ?ruled_out ?blocked_holders (lookups : Lookups.t)
    (source : State.source) ~path (contract : Mir.contract) =
  let signature =
    Option.map
      (Types.map_signature (Types.substitute_erased substitution))
      (Interface.Impls.read_signature lookups.interface path)
  in
  let is_specification_only =
    match signature with
    | Some (signature : Types.signature) -> signature.specification_only
    | None -> false
  in
  let uses =
    match signature with
    | Some (signature : Types.signature) -> signature.uses
    | None -> Types.make_capability_set [ Built_in Run_forever ]
  in
  let implies = Conditions.implies lookups ~current:path in
  let available =
    Types.make_capability_set
      (List.filter
         (fun capability -> Some (Types.find_base capability) <> ruled_out)
         (Types.list_capabilities
            (Conditions.decide_available lookups ~current:path ~condition uses)))
  in
  let terminates = is_specification_only || not (Types.may_use (Built_in Run_forever) available) in
  let keeps : State.kept =
    match (ruled_out, condition) with
    | Some capability, _ -> Capabilities [ capability ]
    | None, [] -> Every_capability
    | None, _ ->
        Capabilities
          (List.filter_map
             (function
               | Types.Capability_unless { capability; unless } when unless = condition ->
                   Some capability
               | _ -> None)
             (Types.list_capabilities uses))
  in
  let ruled_out =
    Option.map
      (fun capability : State.ruled_out ->
        {
          capability;
          condition =
            List.map
              (fun (requirement : Mir.requirement) -> Facts.quote source requirement.clause.origin)
              (list_conditions ~substitution capability contract.conditional_uses);
        })
      ruled_out
  in
  let home = source.key in
  let measures =
    List.filter
      (fun (measure : Mir.formula) -> implies condition measure.holds_when)
      contract.decreases
  in
  let environment =
    make_environment lookups ~condition ~keeps ?ruled_out ?blocked_holders ~home ~current:path
      ~node:
        (Call_edges.resolve_node
           { interface = lookups.interface; mir = lookups.mir }
           path substitution)
      ~terminates ~measures
      ~inherits_precondition:
        (Option.is_some (Interface.Impls.find_implemented_method lookups.interface path))
  in
  { environment; signature; is_specification_only; available }

let resolve_clause_sets (environment : State.environment) (query : Query.t) (source : State.source)
    ~path ~substitution (contract : Mir.contract) =
  List.iter
    (fun (measure : Mir.formula) ->
      ignore (Conditions.decide environment query ~substitution measure.holds_when))
    contract.decreases;
  let keep_clauses = Conditions.keep_holding environment query in
  let keep_inherited (clauses, clause_substitution) =
    let clause_substitution = Types.substitute_substitution substitution clause_substitution in
    (keep_clauses ~substitution:clause_substitution clauses, clause_substitution)
  in
  let inherited = Option.map keep_inherited (Contracts.find_inherited_clauses environment path) in
  let added = List.map keep_inherited (Contracts.list_added_clauses environment path) in
  let own, clause_sets =
    match Contracts.find_function_contract environment path with
    | Some resolved ->
        let own = keep_clauses ~substitution { resolved.callee_clauses with callee = source } in
        ( own,
          Contracts.list_clause_sets
            {
              resolved with
              callee_clauses = own;
              trait_clauses = Option.map fst inherited;
              restated_clauses = List.map fst added;
            } )
    | None -> Facts.raise_bug "`%s` has no contract" (Names.show_key source.key)
  in
  (own, inherited, added, clause_sets)

let bind_entry (run : run) (query : Query.t) (source : State.source) ~path ~substitution ~condition
    (contract : Mir.contract) =
  let { environment; signature; is_specification_only; available } = run in
  let lookups = environment.lookups and parameters = contract.parameters in
  let output = match signature with Some { output = Returns ty; _ } -> Some ty | _ -> None in
  let start =
    bind_parameters
      (State.make_empty_state ~substitution ~is_ghost:is_specification_only ~available environment
         query source)
      parameters
  in
  let start =
    Callbacks.bind_own start
      (List.filter_map
         (fun (position, callback) ->
           Option.map
             (fun (parameter : Mir.parameter) ->
               (parameter.local, Facts.read_parameter_name parameter, callback, None))
             (List.nth_opt parameters position))
         contract.callbacks)
  in
  let start = Termination.enter_definition start ~parameters in
  let trait_declaration =
    match (Interface.Impls.find_implemented_method lookups.interface path, path) with
    | Some { declaration; _ }, _ -> Some declaration
    | None, Method { owner; name }
      when Option.is_some (Interface.Definition.find_trait_method lookups.interface owner ~name) ->
        Some path
    | None, _ -> None
  in
  (match Option.bind trait_declaration (Interface.Impls.read_signature lookups.interface) with
  | Some declared
    when condition = []
         && lookups.may_abort environment.node
         && Types.states_no_allocation declared.costs ->
      Obligations.reject start Whole_definition (May_not_return_under_no_allocation This_method)
  | Some _ | None -> ());
  let output = Option.map (Encoding.substitute_type start) output in
  let start =
    match signature with
    | Some { output = Lends part; _ } ->
        State.with_lent_part_type start (Encoding.substitute_type start part)
    | Some { output = Returns _; _ } | None -> start
  in
  (start, output)

let enter_function ~substitution ~condition ?ruled_out ?blocked_holders (lookups : Lookups.t)
    (source : State.source) ~path (query : Query.t) =
  let contract =
    match Mir.read_contract lookups.mir path with
    | Some { form; _ } -> form
    | None -> Facts.raise_bug "`%s` has no MIR of its contract" (Names.show_key source.key)
  in
  let parameters = contract.parameters in
  let run =
    make_run ~substitution ~condition ?ruled_out ?blocked_holders lookups source ~path contract
  in
  let environment = run.environment in
  let own, inherited, added, clause_sets =
    resolve_clause_sets environment query source ~path ~substitution contract
  in
  let pair_up (clauses : State.clauses) terms =
    match (parameters, terms) with
    | { local = Self; _ } :: _, _ :: rest
      when not
             (List.exists
                (fun (parameter : Mir.parameter) -> parameter.local = Self)
                clauses.parameters) ->
        rest
    | _ -> terms
  in
  let start, output = bind_entry run query source ~path ~substitution ~condition contract in
  let entry = start in
  let substitutions =
    List.map
      (fun ((clauses : State.clauses), substitution) -> (clauses.callee.key, substitution))
      (Option.to_list inherited @ added)
  in
  let bind_values (clauses : State.clauses) =
    match List.assoc_opt clauses.callee.key substitutions with
    | Some substitution ->
        bind_parameter_values entry clauses ~substitution ~list_values:(fun at ->
            pair_up clauses (list_parameter_values parameters at))
    | None -> (
        fun ?result (at : State.symbolic_state) ->
          match result with Some result -> State.with_result at result | None -> at)
  in
  let inherited =
    Option.map
      (fun ((clauses : State.clauses), _) -> (clauses, bind_values clauses entry))
      inherited
  in
  let start = bind_inherited_callbacks start ~parameters ~own ~inherited in
  let trait_requires =
    match inherited with
    | Some (clauses, inside) ->
        Logic.conjunction
          (List.map
             (fun requirement -> snd (Validity.read_specification inside requirement))
             (Facts.list_clauses clauses.requires))
    | None -> Logic.Boolean true
  in
  let mir =
    match Mir.read_code lookups.mir path with
    | Some { form; _ } -> form
    | None -> Facts.raise_bug "`%s` has a body and no MIR" (Names.show_key source.key)
  in
  let counts_provider_potential = is_capability_implementation lookups path in
  let cases =
    List.map
      (fun (clauses : State.clauses) ->
        {
          clauses;
          costs =
            Cost_promises.list_promises environment query clauses.callee
              (bind_values clauses entry).locals clauses.costs ~inherited:clauses.inherited
              ~counts_provider_potential;
          bind_values = bind_values clauses;
        })
      clause_sets
  in
  let promised = List.concat_map (fun case -> case.costs) cases in
  let start = Cost_promises.enter_definition start promised ~body:(Some mir.body) in
  check_capability_conditions_against_the_trait start source ~own ~inherited ~trait_requires;
  let start = assume_precondition start source ~own ~inherited ~trait_requires in
  check_callback_contracts_against_the_trait start ~parameters ~own ~inherited;
  let start =
    match ruled_out with
    | Some capability ->
        List.fold_left
          (fun symbolic_state (requirement : Mir.requirement) ->
            let symbolic_state, term =
              Validity.read_specification symbolic_state requirement.clause
            in
            Facts.assume symbolic_state term;
            symbolic_state)
          start
          (list_conditions ~substitution capability own.conditional_uses)
    | None -> start
  in
  Cost_promises.check_promise_amounts start promised ~output;
  List.iter
    (fun (measure : Mir.formula) ->
      Validity.check_defined start ~holds_when:measure.holds_when measure)
    environment.measures;
  { start; cases; code = mir; parameters; output }

let check_ensures entered (symbolic_state : State.symbolic_state) location ~is_checked ~moment =
  List.iter
    (fun case ->
      let inside = case.bind_values symbolic_state in
      List.iter
        (fun (ensured : Mir.formula) ->
          if is_checked ensured then
            let _, term =
              Validity.read_specification ~holds_when:ensured.holds_when inside ensured
            in
            Obligations.oblige ~holds_when:ensured.holds_when
              ~cited:(case.clauses.callee.key, ensured.origin)
              symbolic_state location
              (Postcondition
                 {
                   clause = Facts.quote case.clauses.callee ensured.origin;
                   promiser =
                     (if case.clauses.inherited then
                        Some (Contracts.find_promiser case.clauses.callee)
                      else None);
                   moment;
                 })
              term)
        case.clauses.ensures)
    entered.cases

let check_lent_part entered ({ lent_state; lent_origin } : State.lent_part) =
  check_ensures entered lent_state
    (Facts.locate lent_state lent_origin)
    ~is_checked:Lending.holds_where_lent ~moment:Where_lent

let bind_returned entered (exit_ : State.function_exit) : State.function_exit =
  if Option.is_some entered.start.lent_part_type then exit_
  else { exit_ with symbolic_state = State.with_result exit_.symbolic_state exit_.returned }

let check_returned_values entered
    ({ symbolic_state; returned; return_origin } : State.function_exit) =
  let exit_location = Facts.locate symbolic_state return_origin in
  (match (returned, entered.output) with
  | Some term, Some output ->
      Validity.check_valid symbolic_state exit_location output term ~deep:true
        ~moment:Returned_value
  | _ -> ());
  List.iter
    (fun (parameter : Mir.parameter) ->
      if parameter.mode = Language.Mode.Mut then
        match Encoding.find_root symbolic_state (Core_local parameter.local) with
        | Some (ty, term) ->
            let moment : Catalog.Prover.invariant_moment =
              match parameter.local with
              | Self -> Self_at_return
              | _ -> Mut_parameter_at_return (Facts.read_parameter_name parameter)
            in
            Validity.check_valid symbolic_state exit_location ty term ~deep:true ~moment
        | None -> ())
    entered.parameters

let check_return entered ({ symbolic_state; returned; return_origin } : State.function_exit) =
  let lends = Option.is_some entered.start.lent_part_type in
  let exit_location = Facts.locate symbolic_state return_origin in
  check_ensures entered symbolic_state exit_location
    ~is_checked:(fun clause -> not (lends && Lending.holds_where_lent clause))
    ~moment:(if lends then At_lend_end else At_return);
  List.iter
    (fun case ->
      let inside = case.bind_values ~result:returned symbolic_state in
      List.iter
        (fun (promise : Cost_promises.promise) ->
          Cost_promises.check_promise
            ~cited:(promise.written_in.key, promise.clause.origin)
            symbolic_state promise ~at:(State.at_entry inside) ~location:exit_location)
        case.costs;
      if not case.clauses.inherited then
        List.iter
          (Cost_promises.check_expected_promise symbolic_state ~at:(State.at_entry inside)
             ~location:exit_location ~written_in:case.clauses.callee ~costs:case.clauses.costs)
          case.clauses.expected_costs)
    entered.cases

let translate_run ~substitution ~condition ?ruled_out (lookups : Lookups.t) (source : State.source)
    ~path =
  run_blocking @@ fun ?blocked_holders () ->
  let query = Query.create ~is_hidden:(Encoding.is_hidden_from lookups ~current:path) in
  let entered =
    enter_function ~substitution ~condition ?ruled_out ?blocked_holders lookups source ~path query
  in
  let exits =
    Reader.read_body
      (Ghost_state.enter ~obliges_witnesses:true entered.start entered.code)
      ~lambdas:entered.code.lambdas entered.code.body
  in
  Termination.reject_unreached_calls_without_decrease entered.start;
  List.iter (check_lent_part entered) (List.rev exits.lends);
  List.iter
    (fun returned ->
      let returned = bind_returned entered returned in
      check_returned_values entered returned;
      check_return entered returned)
    (List.rev exits.returns);
  (make_outcome query, Conditions.list_undecided query)

let find_circular_proof (lookups : Lookups.t) (source : State.source) ~path =
  let start = start_proof lookups source ~current:path in
  match Cycles.list_circular_proofs start with
  | [] -> None
  | circular ->
      List.iter (Cycles.reject_circular_proof start) circular;
      Some (make_outcome start.query)

let translate_function ?(substitution = Types.no_substitution) (lookups : Lookups.t)
    (source : State.source) ~path =
  let run ?ruled_out condition =
    translate_run ~substitution ~condition ?ruled_out lookups source ~path
  in
  let base, skipped = run [] in
  let uses =
    match Interface.Impls.read_signature lookups.interface path with
    | Some signature ->
        Types.list_capabilities (Types.substitute_capabilities substitution signature.uses)
    | None -> []
  in
  let outcomes =
    base
    :: List.filter_map
         (function
           | Types.Capability_unless_values capability -> Some (fst (run ~ruled_out:capability []))
           | _ -> None)
         uses
    @ List.map
        (fun condition ->
          let outcome = fst (run condition) in
          {
            outcome with
            obligations =
              List.map
                (fun (obligation : Obligation.t) ->
                  { obligation with instance = { obligation.instance with condition } })
                outcome.obligations;
          })
        (List.sort_uniq compare
           (List.filter_map
              (function Types.Capability_unless { unless; _ } -> Some unless | _ -> None)
              uses
           @ skipped))
  in
  merge_outcomes outcomes

let list_induction_cases (start : State.symbolic_state) (law : Mir.law) types terms =
  match (law.parameters, types, terms) with
  | (local, _) :: _, value_type :: _, value :: _ when start.environment.inductive_heads <> [] -> (
      match
        (Mir.find_local_name local, Encoding.find_constructors start.environment value_type)
      with
      | Some name, Some (_ :: _ :: _ as constructors) ->
          List.filter_map
            (fun (variant, _) ->
              Option.map
                (fun variant_name ->
                  ( { Catalog.Prover.value = name; variant = variant_name },
                    Logic.Is (Encoding.make_constructor_symbol value_type variant, value) ))
                variant)
            constructors
      | _ -> [])
  | _ -> []

let prove_law (start : State.symbolic_state) ~substitution ~trait ~for_type ~proofs ~at
    ((law_source : State.source), (law : Mir.law)) =
  let lookups = start.environment.lookups in
  let types = Laws.list_law_parameter_types ~substitution law in
  if not (List.exists (fun ty -> Types.is_error ty) types) then begin
    let terms =
      List.map
        (fun ty ->
          let term = Encoding.arrive start "law" ty in
          Validity.assume_valid ~includes_part_predicates:true start ty term;
          term)
        types
    in
    let start =
      if start.environment.inductive_heads = [] then start
      else
        State.with_definition_entry start
          {
            entry_measures = [];
            entry_ranks = [];
            induction_bound =
              Termination.find_induction_bound start
                (List.mapi
                   (fun position (type_, value) -> { State.position; type_; value })
                   (List.combine types terms));
          }
    in
    let inside = Laws.bind_law_parameters start law_source ~substitution law terms in
    List.iter
      (fun clause -> Facts.assume start (snd (Validity.read_specification inside clause)))
      law.requires;
    let start =
      List.fold_left
        (fun (start : State.symbolic_state) ((proof_source : State.source), renaming) ->
          let proof =
            match Mir.find_code (lookups.mir.read_body_part proof_source.key) with
            | Some proof -> proof
            | None -> Facts.raise_bug "the proof `%s` has no MIR" (Names.show_key proof_source.key)
          in
          let parameters =
            List.map
              (fun parameter ->
                match proof.body.locals.(parameter) with
                | { kind = Source { local; _ }; type_; _ } -> (local, type_)
                | { kind = Temporary | Lent _; _ } ->
                    Facts.raise_bug "a parameter of the proof `%s` is a temporary"
                      (Names.show_key proof_source.key))
              proof.body.parameters
          in
          let locals, types =
            List.fold_left2
              (fun (locals, types) (local, type_) term ->
                ( Locals.add (Core_local local) term locals,
                  Locals.add (Core_local local) (Types.substitute_erased renaming type_) types ))
              (start.locals, start.types) parameters
              (List.take (List.length parameters) terms)
          in
          State.restrict start
            (Logic.not_
               (Values.run_proof_definition
                  (State.make_clause_state start proof_source ~locals ~types ~substitution:renaming)
                  proof)))
        start
        (List.filter_map (fun (name, proof) -> if name = law.name then Some proof else None) proofs)
    in
    let _, holds = Validity.read_specification inside law.states in
    let oblige case (symbolic_state : State.symbolic_state) =
      Obligations.oblige symbolic_state at
        (Law_may_fail { trait; law = law.name; for_type; case })
        holds
    in
    match list_induction_cases start law types terms with
    | [] -> oblige None start
    | cases ->
        List.iter (fun (case, is_case) -> oblige (Some case) (State.restrict start is_case)) cases
  end

let translate_laws (lookups : Lookups.t) (source : State.source) ~impl ~trait ~for_type ~proofs ~at
    =
  let start_laws () = start_proof lookups source ~current:impl ~proven_laws:(trait, for_type) in
  let start = start_laws () in
  let substitution = Contracts.make_trait_substitution lookups trait for_type in
  let laws = Laws.list_laws start.environment trait.trait in
  let prove start law = prove_law start ~substitution ~trait ~for_type ~proofs ~at law in
  merge_outcomes
    (List.mapi
       (fun index law ->
         let start = if index = 0 then start else start_laws () in
         prove start law;
         make_outcome start.query)
       laws)

let is_generic_owner (interface : Interface.Lookups.t) (owner : Path.t) =
  match Interface.Definition.find_interface interface owner with
  | Some (Type_interface type_interface) -> type_interface.type_generics <> []
  | _ -> (
      (match owner with
        | Method { owner = container; _ } -> (
            match Interface.Definition.find_interface interface container with
            | Some (Trait_interface _) -> true
            | _ -> false)
        | _ -> false)
      ||
      match Interface.Impls.read_signature interface owner with
      | Some signature -> signature.generics <> [] || signature.capability_parameters <> []
      | None -> true)

let find_failed_evaluation (lookups : Lookups.t) path code =
  if Cycles.is_computed_constant code then
    match lookups.find_run (Constant path) with
    | Some (Failed stop) -> Some (Catalog.Prover.Unevaluated { path; stop })
    | Some (Evaluated _ | Unfinished _) | None -> None
  else None

let prove_defaults (symbolic_state : State.symbolic_state) owner =
  let lookups = symbolic_state.environment.lookups in
  List.filter_map
    (fun (default : Mir.code Mir.default) ->
      let path = Path.Default { owner; variant = default.variant; name = default.name } in
      ignore
        (Lambdas.run_code ~obliges_witnesses:true symbolic_state default.value.tree
           ~type_:
             (Encoding.substitute_type symbolic_state
                (Interface.Definition.read_constant_type lookups.interface path)));
      find_failed_evaluation lookups path default.value.tree)
    (match Mir.read_defaults lookups.mir owner with
    | Some { form = defaults; _ } -> defaults
    | None -> [])

let translate_defaults (lookups : Lookups.t) (source : State.source) ~path =
  let start = start_proof lookups source ~current:path in
  Option.iter
    (fun ({ form = code; _ } : Mir.t Mir.sourced) ->
      Cycles.reject_constant_cycle start ~is_constant:false code)
    (Mir.read_code lookups.mir path);
  let failed_evaluations = prove_defaults start path in
  { (make_outcome start.query) with failed_evaluations }

let translate_type (lookups : Lookups.t) (source : State.source) ~path =
  let start = start_proof lookups source ~current:path in
  let failed_evaluations =
    match Mir.read_type_clauses lookups.mir path with
    | Some { form = { invariants; potential }; _ } ->
        let ty =
          match Interface.Definition.find_interface lookups.interface path with
          | Some (Interface.Environment.Type_interface interface) ->
              Types.Named { path; arguments = Types.list_generic_arguments interface.type_generics }
          | _ -> Facts.raise_bug "%s is not a type" (Path.show path)
        in
        let failed_evaluations = prove_defaults start path in
        (match Cycles.list_circular_clauses start ~type_:ty with
        | _ :: _ as circular -> List.iter (Cycles.reject_circular_proof start) circular
        | [] ->
            let value_ = Encoding.arrive start "value" ty in
            Validity.assume_parts_valid start ty value_;
            let at_value = State.snapshot_entry (State.bind start (Core_local Self) ty value_) in
            List.iter
              (fun (invariant : Mir.requirement) ->
                let after, holds = Validity.read_specification at_value invariant.clause in
                Facts.assume after holds)
              invariants;
            Option.iter
              (fun (written : Mir.formula) ->
                let _, potential_term = Validity.read_specification at_value written in
                Obligations.oblige at_value
                  (Facts.locate at_value written.origin)
                  (Negative_potential { type_ = ty })
                  (Logic.less_equal (Logic.int 0) potential_term))
              potential);
        failed_evaluations
    | None -> []
  in
  { (make_outcome start.query) with failed_evaluations }

let translate_constant (lookups : Lookups.t) (source : State.source) ~path =
  let start = start_proof lookups source ~current:path in
  match Mir.read_initializer lookups.mir path with
  | Some { form = code; _ } ->
      let symbolic_state = start in
      Cycles.reject_constant_cycle symbolic_state ~is_constant:true code;
      ignore
        (Lambdas.run_code ~obliges_witnesses:true symbolic_state code
           ~type_:(Interface.Definition.read_constant_type start.environment.lookups.interface path));
      {
        (make_outcome start.query) with
        failed_evaluations = Option.to_list (find_failed_evaluation lookups path code);
      }
  | None -> Facts.raise_bug "the constant `%s` has no MIR" (Path.show path)
