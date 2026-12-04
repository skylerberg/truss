let is_available (symbolic_state : State.symbolic_state) capability =
  Types.may_use capability symbolic_state.available

let find_ruled_out (symbolic_state : State.symbolic_state) =
  match symbolic_state.environment.policy.ruled_out with
  | Some ruled_out when not (is_available symbolic_state ruled_out.capability) -> Some ruled_out
  | Some _ | None -> None

let make_obligation ?condition (symbolic_state : State.symbolic_state) location obligation goal =
  match (Option.value condition ~default:symbolic_state.condition, goal) with
  | Logic.Boolean false, _ | _, Logic.Boolean true -> None
  | condition, goal ->
      Some
        (Query.make_obligation symbolic_state.query ~find_signature:Signatures.find_signature
           ~list_axioms:(Signatures.list_axioms symbolic_state.environment)
           ~list_constructors:(Encoding.list_constructors symbolic_state.environment)
           ~condition location obligation goal)

let is_failing_operation : Diagnostic.Code.prover -> bool = function
  | Overflow | Division | Shift -> true
  | _ -> false

let find_guarded_capability (obligation : Catalog.Prover.obligation) code =
  match (obligation, code) with
  | (Precondition_may_use { capability; _ } | Uses_where_ruled_out { capability; _ }), _ ->
      Some capability
  | _, (Diagnostic.Code.Overflow | Division | Shift) -> Some (Types.Built_in Panic)
  | _, Termination -> Some (Types.Built_in Run_forever)
  | _ -> None

let is_skipped_by_policy ?holds_when (symbolic_state : State.symbolic_state) obligation =
  let code = Catalog.Prover_description.find_code obligation in
  let holds_when = Option.value holds_when ~default:symbolic_state.obligation_condition in
  let guarded = find_guarded_capability obligation code in
  let policy = symbolic_state.environment.policy in
  let is_kept =
    match (policy.keeps, guarded) with
    | Every_capability, Some _ -> true
    | Capabilities kept, Some capability -> List.mem capability kept
    | _, None -> false
  in
  (is_failing_operation code && is_available symbolic_state (Built_in Panic))
  || (match policy.ruled_out with
    | Some ruled_out -> guarded <> Some ruled_out.capability
    | None -> false)
  || not (holds_when = symbolic_state.environment.condition || is_kept)

type deferred = Obligation.t

let make_deferred_under ~condition ?holds_when (symbolic_state : State.symbolic_state) location
    obligation goal =
  if
    (not symbolic_state.makes_obligations)
    || is_skipped_by_policy ?holds_when symbolic_state obligation
  then None
  else if
    not (Logic.mentions symbolic_state.bound goal || Logic.mentions symbolic_state.bound condition)
  then make_obligation ~condition symbolic_state location obligation goal
  else
    let names = List.map (fun (name, _, _) -> name) symbolic_state.binders in
    let goal =
      match Query.list_scope_facts symbolic_state.query names with
      | [] -> goal
      | facts -> Logic.( ==> ) (Logic.conjunction facts) goal
    in
    match Facts.close_over_binders symbolic_state (Logic.( ==> ) condition goal) with
    | Some closed ->
        make_obligation ~condition:(Logic.Boolean true) symbolic_state location obligation closed
    | None -> None

let make_deferred ?holds_when (symbolic_state : State.symbolic_state) location obligation goal =
  make_deferred_under ~condition:symbolic_state.condition ?holds_when symbolic_state location
    obligation goal

let emit_deferred query obligation = Query.add_obligation query obligation

let is_in_law_proof (symbolic_state : State.symbolic_state) =
  Option.is_some symbolic_state.environment.proven_laws && not (Facts.is_home symbolic_state)

let oblige_isolated ?cited ?(transform = Fun.id) (symbolic_state : State.symbolic_state) location
    obligation ~read =
  if
    (symbolic_state.makes_obligations || is_in_law_proof symbolic_state)
    && not (is_skipped_by_policy symbolic_state obligation)
  then begin
    let isolated_query = Query.create ~is_hidden:(Encoding.is_hidden symbolic_state.environment) in
    let isolated_base =
      State.without_obligations
        (State.make_empty_state ~substitution:symbolic_state.substitution ~is_ghost:true
           symbolic_state.environment isolated_query symbolic_state.source)
    in
    let isolated, goal = read isolated_base in
    Conditions.merge_undecided ~from:isolated_query ~into:symbolic_state.query;
    List.iter (Query.add_hole symbolic_state.query) (Query.list_holes isolated_query);
    Option.iter
      (fun (built : Obligation.t) ->
        Query.add_obligation symbolic_state.query
          { built with query = transform built.query; cited })
      (make_obligation isolated location obligation goal)
  end

let oblige ?cited ?(is_proven_by_evaluation = false) ?holds_when ?under
    (symbolic_state : State.symbolic_state) location obligation goal =
  let condition = Option.value under ~default:symbolic_state.condition in
  if is_skipped_by_policy ?holds_when symbolic_state obligation then
    Facts.assume ~under:condition symbolic_state goal
  else
    let is_held =
      match goal with
      | Logic.Boolean _ -> false
      | _ ->
          (not is_proven_by_evaluation) && symbolic_state.makes_obligations
          && (not
                (Logic.mentions symbolic_state.bound goal
                || Logic.mentions symbolic_state.bound condition))
          && Query.holds symbolic_state.query ~under:condition goal
    in
    if not is_held then
      match
        make_deferred_under ~condition ?holds_when symbolic_state location obligation
          (Query.add_quantifier_facts symbolic_state.query
             ~binders:(List.map (fun (name, _, _) -> name) symbolic_state.binders)
             goal)
      with
      | Some obligation ->
          Query.add_obligation symbolic_state.query { obligation with cited };
          Facts.assume ~under:condition symbolic_state goal
      | None -> ()

let oblige_ghost_check ?holds_when (symbolic_state : State.symbolic_state)
    (reason : Mir.ghost_reason) ~moment ~written goal =
  let origin, obligation =
    match reason with
    | Written -> written
    | Generated { origin; check } ->
        (origin, Catalog.Prover.Generated_check_may_fail { check; moment })
  in
  oblige ?holds_when symbolic_state (Facts.locate symbolic_state origin) obligation goal

let check_ruled_out_uses (symbolic_state : State.symbolic_state) origin uses =
  match find_ruled_out symbolic_state with
  | Some { capability; condition }
    when Conditions.may_use_for_every_value symbolic_state.environment.lookups
           ~current:symbolic_state.environment.current
           ~condition:symbolic_state.environment.condition capability uses ->
      let location = Facts.locate symbolic_state origin in
      oblige symbolic_state location
        (Uses_where_ruled_out { capability; call = { at = location; callee = None }; condition })
        (Logic.Boolean false)
  | Some _ | None -> ()
