let is_test (env : Env.t) = match env.current with Path.Test _ -> true | _ -> false

let empty_spec_state expected_sort : Places.spec_state =
  {
    in_axiom = false;
    result = None;
    final_result = None;
    binders = [];
    holds_when = [];
    evaluating_requires = [];
    limiting = [];
    expected_sort;
  }

let with_spec_sort (ctx : Places.context) expected_sort =
  match ctx.spec with
  | Some spec -> { ctx with spec = Some { spec with expected_sort } }
  | None -> ctx

let emit_bit_vector_check vc (ctx : Places.context) ~location ~origin ?(holds_when = [])
    ?(assumed = []) ~named eval_isolated =
  let env = ctx.runner.env and symbols = ctx.runner.symbols in
  if not (is_test env) then
    let iso_store, range_facts =
      List.fold_left
        (fun (iso_store, facts) (local, declared_ty) ->
          let ty = Encoding.substitute_type env ctx.substitution declared_ty in
          let sym = Symbols.fresh symbols "asserted" (Encoding.sort_of ty) in
          let bound = Store.bind iso_store (Locals.Core_local local) ty sym in
          ({ bound with old_locals = bound.locals }, Encoding.make_in_range ty sym :: facts))
        (Store.empty, []) named
    in
    let iso_vc, iso_goal = Vc.build (fun builder -> eval_isolated builder iso_store) in
    let iso_facts = List.rev range_facts @ Vc.export_assumptions ~include_asserts:false iso_vc in
    let cited = if not (Env.is_home env ctx.source) then Some (ctx.source.key, origin) else None in
    Vc.emit_assert vc
      (Vc.make_check ?cited ~assumed ~is_bit_vector:true ~isolated:iso_facts ~holds_when location
         (Bit_vector_assertion_may_fail { clause = Env.quote ctx.source origin })
         iso_goal)

let close_check_under_binder binder sort guard (check : Vc.check) =
  { check with goal = Logic.forall ([ (binder, sort) ], Logic.( ==> ) guard check.goal) }

let rec is_trigger_arg binder = function
  | Logic.Symbol _ | Integer _ | Boolean _ | Bits _ -> true
  | Apply ((Can_call _ | Valid _ | Rank _), _) -> false
  | Apply (_, args) -> List.for_all (is_trigger_arg binder) args
  | (Operation _ | Is _ | Forall _ | Exists _) as term ->
      (not (Logic.mentions [ binder ] term)) && Logic.is_matchable term

let has_binder_application binder term =
  Logic.exists_subterm
    (function
      | Logic.Apply ((Can_call _ | Valid _ | Rank _), _) -> false
      | Logic.Apply (_, args) as app ->
          List.exists (Logic.mentions [ binder ]) args && is_trigger_arg binder app
      | _ -> false)
    term

let lift_quantified_assumptions binder sort domain match_term match_assumes body_assumes =
  let guard = Logic.( &&& ) domain match_term in
  let lift cond assumption =
    if not (Logic.mentions [ binder ] assumption) then
      match assumption with
      | Logic.Forall _ -> Some assumption
      | _ when cond = Logic.Boolean true && assumption <> Logic.Boolean false -> Some assumption
      | _ -> None
    else
      match assumption with
      | Logic.Apply (Logic.Symbol.Can_call { callee; type_arguments }, args) ->
          let fn_term = Logic.Apply (Logic.Symbol.Function { callee; type_arguments }, args) in
          if is_trigger_arg binder fn_term then
            Some
              (Logic.forall ~trigger:[ fn_term ]
                 ([ (binder, sort) ], Logic.( ==> ) cond assumption))
          else None
      | Logic.Operation (Implies, [ _; conclusion ]) when not (Logic.mentions [ binder ] conclusion)
        ->
          None
      | _ when has_binder_application binder assumption ->
          Some (Logic.forall ([ (binder, sort) ], Logic.( ==> ) cond assumption))
      | _ -> None
  in
  List.filter_map (lift domain) match_assumes @ List.filter_map (lift guard) body_assumes

let eval_spec_block ~lower_block (ctx : Places.context) (store : Store.t) ~expected_sort
    (block : Mir.block) : Store.t * Vc.evaluated =
  let vc, out =
    Vc.build (fun builder -> lower_block builder (with_spec_sort ctx expected_sort) store block)
  in
  let after, term =
    match (out : Places.block_outcome).value with
    | Some (after_store, term) -> (after_store, term)
    | None -> (store, Symbols.fresh ctx.runner.symbols "spec.none" expected_sort)
  in
  (after, Vc.flatten_to_evaluated vc term)

let eval_quantifier vc (ctx : Places.context) (store : Store.t) ~quantifier ~param_local ~domain
    ~extra_prefix_ev ~run_match ~run_body =
  let env = ctx.runner.env and symbols = ctx.runner.symbols in
  let spec = Option.value ctx.spec ~default:(empty_spec_state Logic.Bool) in
  let param_ty = Encoding.substitute_type env ctx.substitution ctx.infos.(param_local).type_ in
  let sort = Encoding.sort_of param_ty in
  let binder_label =
    if (not spec.in_axiom) && Env.is_home env ctx.source then "written.quant" else "axiom.quant"
  in
  let binder = Symbols.fresh_name symbols binder_label in
  let binder_term = Logic.Symbol binder in
  let domain_term = domain param_ty binder_term in
  let inner_ctx =
    { ctx with spec = Some { spec with binders = (binder, sort, domain_term) :: spec.binders } }
  in
  let inner_store = Store.bind store (Locals.make_key ctx.infos param_local) param_ty binder_term in
  let after_match, (match_ev : Vc.evaluated), (body_ev : Vc.evaluated) =
    Symbols.with_binders symbols
      [ (binder, sort) ]
      (fun () ->
        let after_match, match_ev = run_match inner_ctx inner_store in
        let body_ev = run_body inner_ctx after_match in
        (after_match, match_ev, body_ev))
  in
  ignore after_match;
  let prefix_assumes = extra_prefix_ev.Vc.assumptions in
  let body_term =
    match quantifier with
    | Language.Quantifier.Forall ->
        Logic.( ==> ) (Logic.( &&& ) domain_term match_ev.term) body_ev.term
    | Exists -> Logic.( &&& ) (Logic.( &&& ) domain_term match_ev.term) body_ev.term
  in
  let formula =
    match quantifier with
    | Forall -> Logic.forall ([ (binder, sort) ], body_term)
    | Exists -> Logic.Exists ([ (binder, sort) ], body_term)
  in
  let scoped_facts =
    List.filter
      (fun fact -> Logic.mentions [ binder ] fact)
      (match_ev.assumptions
      @ List.map (fun fact -> Logic.( ==> ) match_ev.term fact) body_ev.assumptions)
  in
  if scoped_facts <> [] then Vc.emit_note vc (Quantifier_facts (formula, scoped_facts));
  Vc.emit_notes vc (extra_prefix_ev.notes @ match_ev.notes @ body_ev.notes);
  Vc.emit_scope vc (fun inner ->
      Vc.emit_asserts inner
        (extra_prefix_ev.checks
        @ List.map
            (close_check_under_binder binder sort
               (Logic.conjunction (prefix_assumes @ [ domain_term ])))
            match_ev.checks
        @ List.map
            (close_check_under_binder binder sort
               (Logic.conjunction
                  (prefix_assumes @ (domain_term :: match_ev.term :: match_ev.assumptions))))
            body_ev.checks));
  Vc.emit_assumes vc
    (prefix_assumes
    @ lift_quantified_assumptions binder sort domain_term match_ev.term match_ev.assumptions
        body_ev.assumptions);
  formula

let lower_quantified_assign ~lower_block vc (ctx : Places.context) (store : Store.t) ~target_local
    ~quantifier ~range ~parameter ~matches ~body =
  let env = ctx.runner.env in
  let domain param_ty binder_term =
    match range with
    | Mir.Over_type ty ->
        let sub_ty = Encoding.substitute_type env ctx.substitution ty in
        Logic.( &&& )
          (Encoding.make_in_range sub_ty binder_term)
          (Validity_theory.make_valid_term env sub_ty binder_term)
    | Mir.Over_range { start; stop; inclusive } ->
        Encoding.make_in_values param_ty binder_term
          ~low:(Places.read_operand vc ctx store start)
          ~high:(Places.read_operand vc ctx store stop)
          ~inclusive
  in
  let formula =
    eval_quantifier vc ctx store ~quantifier ~param_local:parameter ~domain
      ~extra_prefix_ev:(Vc.pure (Logic.Boolean true))
      ~run_match:(fun inner_ctx inner_store ->
        eval_spec_block ~lower_block inner_ctx inner_store ~expected_sort:Logic.Bool matches)
      ~run_body:(fun inner_ctx after_match ->
        snd (eval_spec_block ~lower_block inner_ctx after_match ~expected_sort:Logic.Bool body))
  in
  Places.continue_with
    (Store.bind store (Locals.make_key ctx.infos target_local) Types.bool formula)

let lower_spec_for_quantifier ~lower_statements ~lower_block vc (ctx : Places.context)
    (store : Store.t) ~quantifier ~decides ~start ~stop ~inclusive ~part ~elements
    ~(bindings : Mir.block) ~(body : Mir.block) =
  let start_term = Places.read_operand vc ctx store start in
  let stop_ev =
    match elements with
    | Some { Mir.count; _ } ->
        snd (eval_spec_block ~lower_block ctx store ~expected_sort:Logic.Int count)
    | None -> Vc.pure (Places.read_operand vc ctx store stop)
  in
  let decides_key = Locals.make_key ctx.infos decides in
  let formula =
    eval_quantifier vc ctx store ~quantifier ~param_local:part
      ~domain:(fun part_ty binder_term ->
        Encoding.make_in_values part_ty binder_term ~low:start_term ~high:stop_ev.term ~inclusive)
      ~extra_prefix_ev:stop_ev
      ~run_match:(fun inner_ctx inner_store ->
        let bind_vc, (bind_out : Places.outcome) =
          Vc.build (fun builder ->
              lower_statements builder inner_ctx inner_store bindings.statements)
        in
        ( Option.value bind_out.fallthrough ~default:inner_store,
          Vc.flatten_to_evaluated bind_vc (Logic.Boolean true) ))
      ~run_body:(fun inner_ctx after_bind ->
        let body_vc, (body_out : Places.outcome) =
          Vc.build (fun builder -> lower_statements builder inner_ctx after_bind body.statements)
        in
        let holds =
          match body_out.fallthrough with
          | Some after_body ->
              Option.value
                (Locals.find_opt decides_key after_body.locals)
                ~default:(Logic.Boolean (quantifier = Forall))
          | None -> Symbols.fresh ctx.runner.symbols "diverged" Logic.Bool
        in
        Vc.flatten_to_evaluated body_vc holds)
  in
  Places.continue_with (Store.bind store decides_key Types.bool formula)

let lower_ghost_assert vc (ctx : Places.context) (store : Store.t) ~location
    ~(condition : Mir.formula) ~by_bit_vector =
  let in_axiom = match ctx.spec with Some spec -> spec.in_axiom | None -> false in
  let base_ctx =
    Store.to_spec_context ctx.runner ~source:ctx.source ~substitution:ctx.substitution
      ~holds_when:condition.holds_when store
  in
  let spec_ctx =
    match ctx.spec with
    | Some spec ->
        {
          base_ctx with
          result = spec.result;
          final_result = spec.final_result;
          binders = spec.binders;
          evaluating_requires = spec.evaluating_requires;
          limiting = spec.limiting;
        }
    | None -> base_ctx
  in
  let ev = ctx.runner.eval_spec ~in_axiom spec_ctx condition in
  if in_axiom then (
    Vc.emit_notes vc ev.notes;
    Vc.emit_assumes vc ev.assumptions)
  else (
    Vc.emit_evaluated vc ev;
    if by_bit_vector then
      let named =
        List.filter_map
          (fun parameter ->
            match condition.locals.(parameter) with
            | { kind = Source { local; _ }; type_; _ } -> Some (local, type_)
            | { kind = Temporary | Lent _; _ } -> None)
          condition.parameters
      in
      emit_bit_vector_check vc ctx ~location ~origin:condition.origin
        ~holds_when:condition.holds_when ~assumed:[ ev.term ] ~named (fun builder iso_store ->
          let iso_ev =
            Spec.eval
              (Store.to_spec_context ctx.runner ~source:ctx.source ~substitution:ctx.substitution
                 ~holds_when:condition.holds_when iso_store)
              condition
          in
          Vc.emit_assumes builder iso_ev.assumptions;
          Vc.emit_notes builder iso_ev.notes;
          iso_ev.term)
    else if not (is_test ctx.runner.env) then
      Vc.emit_assert vc
        (Vc.make_check ~holds_when:condition.holds_when location
           (Assertion_may_fail { clause = Env.quote ctx.source condition.origin })
           ev.term));
  Places.continue_with store

let lower_assert_by_bit_vector ~lower_block vc (ctx : Places.context) (store : Store.t) ~location
    ~origin ~names ~condition ~code =
  let out : Places.block_outcome = lower_block vc ctx store code in
  let named =
    List.filter_map
      (fun local ->
        match ctx.infos.(local) with
        | { kind = Source { local; _ }; type_; _ } -> Some (local, type_)
        | { kind = Temporary | Lent _; _ } -> None)
      names
  in
  Option.iter
    (fun (after_store, _) ->
      let cond = Places.read_operand vc ctx after_store condition in
      emit_bit_vector_check vc ctx ~location ~origin ~assumed:[ cond ] ~named
        (fun builder iso_store ->
          let iso_ctx =
            {
              ctx with
              runner = Capabilities.enter_pure ctx.runner;
              is_ghost = true;
              charges = None;
              termination = None;
            }
          in
          match (lower_block builder iso_ctx iso_store code : Places.block_outcome).value with
          | Some (iso_after, _) -> Places.read_operand builder iso_ctx iso_after condition
          | None -> Symbols.fresh ctx.runner.symbols "diverged" Logic.Bool))
    out.value;
  { Places.fallthrough = Option.map fst out.value; exits = out.exits }

let lower_proof ~lower_statements vc (ctx : Places.context) (store : Store.t) (mir : Mir.t) =
  let proof_vc, has_exit =
    Vc.build (fun inner ->
        let proof_ctx =
          {
            ctx with
            runner = Capabilities.enter_pure ctx.runner;
            is_ghost = true;
            charges = None;
            termination = None;
            infos = mir.body.locals;
            lambdas = mir.lambdas;
          }
        in
        let out : Places.outcome =
          lower_statements inner proof_ctx (Store.strip_mir_locals store) mir.body.code.statements
        in
        Option.is_some out.fallthrough || out.exits.returns <> [])
  in
  Vc.emit_block vc proof_vc;
  if Vc.has_hole proof_vc && not has_exit then (
    Vc.emit_assume vc (Logic.Boolean false);
    Places.terminated)
  else Places.continue_with store

let lower_evaluated_assert ~lower_statements vc (ctx : Places.context) (store : Store.t) ~location
    ~origin (code : Mir.t) =
  let env = ctx.runner.env and symbols = ctx.runner.symbols in
  let eval_sym =
    Logic.Symbol.Evaluated
      (Assertion { definition = ctx.source.key.path; condition = Source.locate_origin origin })
  in
  Symbols.declare symbols (Logic.Constant (eval_sym, Logic.Bool));
  let ghost_ctx =
    {
      ctx with
      runner = Capabilities.enter_pure ctx.runner;
      is_ghost = true;
      charges = None;
      infos = code.body.locals;
      lambdas = code.lambdas;
    }
  in
  let code_vc, (out : Places.outcome) =
    Vc.build (fun builder ->
        lower_statements builder ghost_ctx (Store.strip_mir_locals store) code.body.code.statements)
  in
  Vc.emit_block vc (Vc.isolate_guards code_vc);
  let holds =
    Option.value (Places.merge_return_values out.exits.returns) ~default:(Logic.Symbol eval_sym)
  in
  Vc.emit_assume vc (Logic.equal (Logic.Symbol eval_sym) holds);
  let obligation : Catalog.Prover.obligation =
    match origin with
    | Written _ -> Assertion_may_fail { clause = Env.quote ctx.source origin }
    | Desugared _ ->
        Desugared_assertion_may_fail
          {
            call =
              {
                at = location;
                callee =
                  List.find_map
                    (fun (stmt : Mir.statement) ->
                      match stmt.kind with
                      | Basic (Call { call; _ }) ->
                          (Mir.Call_edges.resolve_callee env.lookups.interface ctx.substitution
                             call.callee.target)
                            .target
                      | _ -> None)
                    (List.rev code.body.code.statements);
              };
          }
  in
  Vc.emit_assert vc (Vc.make_check ~is_proven_by_evaluation:true location obligation holds);
  Places.continue_with store
