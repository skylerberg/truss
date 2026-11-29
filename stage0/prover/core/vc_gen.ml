type generated = {
  obligations : Obligation.t list;
  holes : (Resolve.Names.key * Obligation.location) list;
  evaluated_constants : Path.t list;
  undecided : Types.condition list;
}

type check_outcome = Emitted of Obligation.t | Skipped | Inapplicable

let is_written_quantifier = function
  | Logic.Forall ((Logic.Symbol.Variable { label = "written.quant"; _ }, _) :: _, _, _) -> true
  | _ -> false

let find_guarded_capability (check : Vc.check) code =
  match check.guarded_by with
  | Some _ as capability -> capability
  | None -> (
      match (check.obligation, code) with
      | (Precondition_may_use { capability; _ } | Uses_where_ruled_out { capability; _ }), _ ->
          Some capability
      | _, (Diagnostic.Code.Overflow | Division | Shift) -> Some (Types.Built_in Panic)
      | _, Termination -> Some (Types.Built_in Run_forever)
      | _ -> None)

let sanitize_definition_triggers ~drop_untriggered symbols (term : Logic.term) : Logic.term =
  let has_defined =
    Logic.exists_subterm (function
      | Logic.Apply (sym, _) -> Symbols.is_defined symbols sym
      | _ -> false)
  in
  let has_non_defined_apply =
    Logic.exists_subterm (function
      | Logic.Apply (sym, _) -> not (Symbols.is_defined symbols sym)
      | _ -> false)
  in
  let rewrite_trigger body trigger =
    if not (has_defined trigger) then Some trigger
    else
      match trigger with
      | Logic.Apply (Logic.Symbol.Function { callee; type_arguments }, args) ->
          let can_call = Logic.Apply (Logic.Symbol.Can_call { callee; type_arguments }, args) in
          if Logic.exists_subterm (fun sub -> sub = can_call) body then Some can_call else None
      | _ -> None
  in
  let covers_all vars triggers =
    triggers <> []
    && List.for_all (fun (var, _) -> List.exists (Logic.mentions [ var ]) triggers) vars
  in
  let rec walk ~drop_untriggered = function
    | Logic.Forall (vars, triggers, body) ->
        let body = walk ~drop_untriggered:false body in
        if triggers <> [] && List.exists has_defined triggers then
          let sanitized = List.filter_map (rewrite_trigger body) triggers in
          if covers_all vars sanitized then Logic.Forall (vars, sanitized, body)
          else if drop_untriggered then Logic.Boolean true
          else Logic.Forall (vars, [], body)
        else if
          drop_untriggered && triggers = [] && has_defined body && not (has_non_defined_apply body)
        then Logic.Boolean true
        else Logic.Forall (vars, triggers, body)
    | term -> Logic.map_children (walk ~drop_untriggered:false) term
  in
  walk ~drop_untriggered term

let is_trivially_valid = function
  | Logic.Boolean true
  | Logic.Operation (Implies, [ Logic.Boolean false; _ ])
  | Logic.Operation (Implies, [ _; Logic.Boolean true ]) ->
      true
  | _ -> false

let conjoin left right = if left = right then left else Logic.( &&& ) left right

let imply premise conclusion =
  match (premise, conclusion) with
  | Logic.Boolean true, _ -> conclusion
  | Logic.Boolean false, _ | _, Logic.Boolean true -> Logic.Boolean true
  | _, Logic.Operation (Implies, [ inner; _ ]) when inner = premise -> conclusion
  | _ -> Logic.( ==> ) premise conclusion

let add_fact fact facts = match fact with Logic.Boolean true -> facts | _ -> fact :: facts

let build_obligation (runner : Spec.runner) (axioms : Axioms.t) ~substitution ~only_conditional
    ~path_condition ~facts (check : Vc.check) : check_outcome =
  let env = runner.env in
  let code = Catalog.Prover_description.find_code check.obligation in
  let guarded = find_guarded_capability check code in
  let is_skipped_by_ruled_out =
    match env.ruled_out with
    | Some ruled_out -> guarded <> Some ruled_out.capability
    | None -> false
  in
  let is_new_in_conditional =
    match (guarded, env.declared_uses) with
    | Some cap, Some declared -> Types.may_use cap declared && not (Types.may_use cap env.available)
    | _ -> false
  in
  let obligation_condition =
    if check.holds_when <> [] then
      match Conditions.decide env ~substitution check.holds_when with
      | Elsewhere _ -> `Inapplicable
      | Always when is_skipped_by_ruled_out || only_conditional -> `Skipped
      | Always -> `Active []
      | In_run _ when is_skipped_by_ruled_out -> `Skipped
      | In_run condition -> `Active condition
    else if is_skipped_by_ruled_out || (only_conditional && not is_new_in_conditional) then `Skipped
    else `Active env.condition
  in
  match obligation_condition with
  | `Inapplicable -> Inapplicable
  | `Skipped -> Skipped
  | `Active instance_condition ->
      let condition, local_facts =
        match check.isolated with
        | Some iso_facts -> (Logic.Boolean true, iso_facts)
        | None -> (path_condition, List.rev facts)
      in
      let has_evaluated_assertion =
        List.exists
          (function Logic.Constant (Logic.Symbol.Evaluated (Assertion _), _) -> true | _ -> false)
          (Symbols.list_declarations runner.symbols)
      in
      let can_skip_trivial =
        code <> Diagnostic.Code.Ensures
        && (not check.is_proven_by_evaluation)
        && not has_evaluated_assertion
      in
      let enriched_goal = Axioms.add_quantifier_facts axioms check.goal in
      let initial_goal = Logic.( ==> ) condition enriched_goal in
      if can_skip_trivial && Option.is_none check.cost_comparison && is_trivially_valid initial_goal
      then Skipped
      else
        let closed_axioms = Axioms.close axioms ~facts:local_facts ~goal:initial_goal in
        let obligation, effective_check_goal =
          match check.cost_comparison with
          | None -> (check.obligation, enriched_goal)
          | Some (spent, amount) ->
              let amount_unbounded = Axioms.list_unbounded_method_costs axioms amount in
              let unstated =
                List.filter
                  (fun unbounded -> not (List.mem unbounded amount_unbounded))
                  (Axioms.list_unbounded_method_costs axioms spent)
              in
              if unstated = [] then (check.obligation, enriched_goal)
              else
                let updated : Catalog.Prover.obligation =
                  match check.obligation with
                  | Cost_promise { promise; _ } -> Cost_promise { unstated; promise }
                  | other -> other
                in
                (updated, Logic.Boolean false)
        in
        let goal = Logic.( ==> ) condition effective_check_goal in
        if can_skip_trivial && is_trivially_valid goal then Skipped
        else
          let sanitize ~drop_untriggered =
            sanitize_definition_triggers ~drop_untriggered runner.symbols
          in
          let raw_query : Logic.query =
            {
              declarations = Symbols.list_declarations runner.symbols;
              facts =
                List.filter_map
                  (fun axiom ->
                    match sanitize ~drop_untriggered:true axiom with
                    | Logic.Boolean true -> None
                    | sanitized -> Some sanitized)
                  closed_axioms
                @ List.map (sanitize ~drop_untriggered:false) local_facts;
              goal = sanitize ~drop_untriggered:false goal;
            }
          in
          let prepared =
            if check.is_bit_vector then Bit_vector.expand_query raw_query else raw_query
          in
          let pruned =
            Logic.declare_derived ~find_signature:Signatures.find_signature
              ~list_constructors:(Encoding.list_constructors env)
              (Logic.prune ~find_signature:Signatures.find_signature
                 ~list_axioms:Signatures.list_axioms prepared)
          in
          Emitted
            {
              obligation;
              instance = { builtins = []; condition = instance_condition };
              location = check.location;
              cited = check.cited;
              query = pruned;
              has_untriggered_written_fact =
                Logic.has_untriggered_fact pruned ~is_counted:is_written_quantifier;
              withheld =
                List.sort_uniq Path.compare
                  (List.filter_map
                     (function
                       | Logic.Function (symbol, _, _) -> Axioms.find_withheld axioms symbol
                       | Constant _ | Definition _ | Datatype _ -> None)
                     pruned.declarations);
              refutation =
                (match effective_check_goal with
                | Logic.Boolean false -> None
                | _ ->
                    let refuted =
                      sanitize ~drop_untriggered:false
                        (Logic.( ==> ) condition (Logic.not_ effective_check_goal))
                    in
                    Some (if check.is_bit_vector then Bit_vector.expand_term refuted else refuted));
            }

let rec walk (runner : Spec.runner) (axioms : Axioms.t) ~substitution ~only_conditional
    ~path_condition ~facts ~obligations (block : Vc.block) : Logic.term list * Obligation.t list =
  let rec step path_condition local_condition facts exported obligations = function
    | [] -> (List.rev exported, obligations)
    | Vc.Note note :: rest ->
        Axioms.register_note axioms note;
        step path_condition local_condition facts exported obligations rest
    | Vc.Assume fact :: rest ->
        step path_condition local_condition (add_fact fact facts)
          (add_fact (imply local_condition fact) exported)
          obligations rest
    | Vc.Guard condition :: rest ->
        step
          (conjoin path_condition condition)
          (conjoin local_condition condition)
          facts exported obligations rest
    | Vc.Assert check :: rest ->
        let outcome =
          build_obligation runner axioms ~substitution ~only_conditional ~path_condition ~facts
            check
        in
        let obligations =
          match outcome with Emitted obligation -> obligation :: obligations | _ -> obligations
        in
        let assumed_facts =
          let may_assume =
            match outcome with
            | Emitted _ -> true
            | Skipped -> check.goal <> Logic.Boolean false
            | Inapplicable -> false
          in
          if not may_assume then []
          else
            let goal_part =
              if Option.is_none check.isolated && check.goal <> Logic.Boolean true then
                [ check.goal ]
              else []
            in
            goal_part @ check.assumed
        in
        let facts, exported =
          List.fold_left
            (fun (facts, exported) fact ->
              (add_fact fact facts, add_fact (imply local_condition fact) exported))
            (facts, exported) assumed_facts
        in
        step path_condition local_condition facts exported obligations rest
    | Vc.Scope inner :: rest ->
        let _, obligations =
          walk runner axioms ~substitution ~only_conditional ~path_condition ~facts ~obligations
            inner
        in
        step path_condition local_condition facts exported obligations rest
    | Vc.Branch arms :: rest ->
        let incoming_facts = facts in
        let seen_guarded = Tables.Term_table.create 16 in
        let facts, exported, obligations =
          List.fold_left
            (fun (facts, exported, obligations) ({ guard; body } : Vc.arm) ->
              let arm_assumes, obligations =
                walk runner axioms ~substitution ~only_conditional
                  ~path_condition:(conjoin path_condition guard) ~facts:incoming_facts ~obligations
                  body
              in
              let facts, exported =
                List.fold_left
                  (fun (facts, exported) fact ->
                    let guarded = imply guard fact in
                    if guarded = Logic.Boolean true || Tables.Term_table.mem seen_guarded guarded
                    then (facts, exported)
                    else (
                      Tables.Term_table.add seen_guarded guarded ();
                      (guarded :: facts, add_fact (imply local_condition guarded) exported)))
                  (facts, exported) arm_assumes
              in
              (facts, exported, obligations))
            (facts, exported, obligations) arms
        in
        step path_condition local_condition facts exported obligations rest
  in
  step path_condition (Logic.Boolean true) facts [] obligations block

let generate ?(substitution = Types.no_substitution) ?(only_conditional = false)
    (runner : Spec.runner) ~lambda_costs (block : Vc.block) =
  let axioms = Axioms.create runner ~lambda_costs in
  let _, obligations =
    walk runner axioms ~substitution ~only_conditional ~path_condition:(Logic.Boolean true)
      ~facts:[] ~obligations:[] block
  in
  {
    obligations = List.rev obligations;
    holes = Axioms.list_holes axioms;
    evaluated_constants = Axioms.list_evaluated_constants axioms;
    undecided = Axioms.list_undecided axioms;
  }
