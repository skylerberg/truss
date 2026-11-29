let merge_outcomes (outcomes : Obligation.outcome list) : Obligation.outcome =
  {
    obligations =
      List.concat_map (fun (outcome : Obligation.outcome) -> outcome.obligations) outcomes;
    holes =
      List.sort_uniq compare
        (List.concat_map (fun (outcome : Obligation.outcome) -> outcome.holes) outcomes);
    evaluated_constants =
      List.sort_uniq Path.compare
        (List.concat_map
           (fun (outcome : Obligation.outcome) -> outcome.evaluated_constants)
           outcomes);
  }

let outcome_of_generated (generated : Vc_gen.generated) : Obligation.outcome =
  {
    obligations = generated.obligations;
    holes = generated.holes;
    evaluated_constants = generated.evaluated_constants;
  }

let emit_assumed_eval builder (evaluated : Spec.evaluated) =
  Vc.emit_notes builder evaluated.notes;
  Vc.emit_assumes builder evaluated.assumptions;
  Vc.emit_assume builder evaluated.term

let emit_evaluated_assume builder (evaluated : Spec.evaluated) =
  Vc.emit_evaluated builder evaluated;
  Vc.emit_assume builder evaluated.term

let emit_evaluated_assert builder check (evaluated : Spec.evaluated) =
  Vc.emit_evaluated builder evaluated;
  Vc.emit_assert builder (check evaluated.term)

let make_clause_context (runner : Spec.runner) (clauses : Contracts.clauses) ~substitution
    ~(entry_parameters : Mir.parameter list) ~(entry_store : Store.t) ~(exit_store : Store.t)
    ~result ?final_result () =
  let list_values (store : Store.t) =
    let raw =
      List.filter_map
        (fun (parameter : Mir.parameter) ->
          Locals.find_opt (Locals.Core_local parameter.local) store.locals)
        entry_parameters
    in
    let values =
      match (entry_parameters, raw) with
      | { local = Self; _ } :: _, _ :: rest
        when not
               (List.exists (fun (param : Mir.parameter) -> param.local = Self) clauses.parameters)
        ->
          rest
      | _ -> raw
    in
    List.mapi (fun index value -> (index, value)) values
  in
  Spec.bind_clauses runner clauses ~substitution ~entries:(list_values entry_store)
    ~exits:(list_values exit_store) ~result ?final_result ()

let make_entry_clause_context runner clauses ~substitution ~parameters ~entry_store
    ?(evaluating_requires = []) () =
  {
    (make_clause_context runner clauses ~substitution ~entry_parameters:parameters ~entry_store
       ~exit_store:entry_store ~result:None ())
    with
    evaluating_requires;
  }

let list_capability_conditions ~substitution capability
    (conditional_uses : Mir.conditional_use list) =
  List.concat_map
    (fun (clause : Mir.conditional_use) ->
      let capability_set =
        Types.substitute_capabilities substitution (Types.make_capability_set [ clause.capability ])
      in
      if Types.may_use capability capability_set then clause.unless else [])
    conditional_uses

let check_preconditions builder (runner : Spec.runner) ~source ~path ~substitution ~parameters
    ~entry_store ~own ~inherited ~ruled_out =
  let env = runner.env in
  let eval_reqs clauses clause_sub =
    let spec_ctx =
      make_entry_clause_context runner clauses ~substitution:clause_sub ~parameters ~entry_store
        ~evaluating_requires:[ path ] ()
    in
    List.map (fun (req : Mir.requirement) -> (req, Spec.eval spec_ctx req.clause)) clauses.requires
  in
  let own_reqs = eval_reqs own substitution in
  (match (inherited, own_reqs) with
  | Some (trait_clauses, trait_sub), [] when env.inherits_precondition ->
      List.iter (fun (_, ev) -> emit_assumed_eval builder ev) (eval_reqs trait_clauses trait_sub)
  | Some (trait_clauses, trait_sub), (first_own, _) :: _ when env.inherits_precondition ->
      let trait_reqs = eval_reqs trait_clauses trait_sub in
      Vc.emit_scope builder (fun inner ->
          List.iter (fun (_, ev) -> emit_assumed_eval inner ev) trait_reqs;
          List.iter
            (fun ((req : Mir.requirement), ev) ->
              emit_evaluated_assert inner
                (Vc.make_check ~holds_when:req.clause.holds_when
                   (Env.locate env source req.clause.origin)
                   (Impl_precondition { clause = Env.quote source req.clause.origin }))
                ev)
            own_reqs);
      List.iter (fun (_, ev) -> emit_evaluated_assume builder ev) own_reqs;
      List.iter
        (fun ((req : Mir.requirement), (ev : Spec.evaluated)) ->
          Vc.emit_notes builder ev.notes;
          Vc.emit_assumes builder ev.assumptions;
          Vc.emit_assert builder
            (Vc.make_check
               (Env.locate env source first_own.clause.origin)
               (Trait_precondition { clause = Env.quote trait_clauses.callee req.clause.origin })
               ev.term))
        trait_reqs
  | _ -> List.iter (fun (_, ev) -> emit_evaluated_assume builder ev) own_reqs);
  (match inherited with
  | Some (trait_clauses, trait_sub) when own.conditional_uses <> [] ->
      let trait_reqs = eval_reqs trait_clauses trait_sub
      and trait_ctx =
        make_entry_clause_context runner trait_clauses ~substitution:trait_sub ~parameters
          ~entry_store ()
      and own_ctx =
        make_entry_clause_context runner own ~substitution ~parameters ~entry_store ()
      in
      List.iter
        (fun (conditional : Mir.conditional_use) ->
          match
            list_capability_conditions ~substitution:trait_sub conditional.capability
              trait_clauses.conditional_uses
          with
          | [] -> ()
          | trait_conditions ->
              Vc.emit_scope builder (fun inner ->
                  List.iter (fun (_, ev) -> emit_assumed_eval inner ev) trait_reqs;
                  List.iter
                    (fun (req : Mir.requirement) ->
                      emit_assumed_eval inner (Spec.eval trait_ctx req.clause))
                    trait_conditions;
                  List.iter
                    (fun (req : Mir.requirement) ->
                      emit_evaluated_assert inner
                        (Vc.make_check
                           (Env.locate env source req.clause.origin)
                           (Impl_capability_condition
                              {
                                capability = conditional.capability;
                                clause = Env.quote source req.clause.origin;
                              }))
                        (Spec.eval own_ctx req.clause))
                    conditional.unless))
        own.conditional_uses
  | _ -> ());
  Option.iter
    (fun capability ->
      let assume_from (clauses : Contracts.clauses) clause_sub =
        match
          list_capability_conditions ~substitution:clause_sub capability clauses.conditional_uses
        with
        | [] -> false
        | conditions ->
            let spec_ctx =
              make_entry_clause_context runner clauses ~substitution:clause_sub ~parameters
                ~entry_store ~evaluating_requires:[ path ] ()
            in
            List.iter
              (fun (req : Mir.requirement) ->
                emit_assumed_eval builder (Spec.eval spec_ctx req.clause))
              conditions;
            true
      in
      if not (assume_from own substitution) then
        Option.iter (fun (tc, ts) -> ignore (assume_from tc ts)) inherited)
    ruled_out

let check_trait_no_allocation_abort builder (env : Env.t) ~condition ~path =
  let lookups = env.lookups in
  let trait_decl =
    match (Interface.Impls.find_implemented_method lookups.interface path, path) with
    | Some { declaration; _ }, _ -> Some declaration
    | None, Method { owner; name }
      when Option.is_some (Interface.Definition.find_trait_method lookups.interface owner ~name) ->
        Some path
    | _ -> None
  in
  match Option.bind trait_decl (Interface.Impls.read_signature lookups.interface) with
  | Some declared
    when condition = [] && lookups.may_abort env.node && Types.states_no_allocation declared.costs
    ->
      Vc.emit_assert builder
        (Vc.make_check Whole_definition (May_not_return_under_no_allocation This_method)
           (Logic.Boolean false))
  | _ -> ()

let make_item_env lookups ?proven_laws (source : Env.source) ~path =
  Env.make lookups ~home:source.key ~current:path ?proven_laws ~terminates:false ~measures:[]
    ~inherits_precondition:false

let lower_checked_value builder runner ~lambda_costs ~source ~substitution ~moment expected_type
    (code : Mir.t) =
  let out =
    Lower.lower_body builder runner ~lambda_costs ~source ~substitution ~is_ghost:false
      ~lambdas:code.lambdas ~termination:None Store.empty code.body
  in
  List.iter
    (fun ({ edge; value; origin } : Places.return_exit) ->
      match (value, expected_type) with
      | Some term, Some ty ->
          Vc.emit_scope builder (fun inner ->
              Vc.emit_guard inner (Logic.conjunction edge.path);
              ignore
                (Calls.assert_type_invariant ~deep:true inner runner edge.store
                   ~location:(Env.locate runner.env source origin)
                   ~moment ty term))
      | _ -> ())
    out.exits.returns

let verify_defaults builder (runner : Spec.runner) ~lambda_costs ~source ~substitution ~path
    ~find_type =
  let env = runner.env in
  Option.iter
    (fun { Mir.form = defaults; _ } ->
      List.iter
        (fun ({ variant; name; value = { tree; _ } } : Mir.code Mir.default) ->
          let default_path = Path.Default { owner = path; variant; name } in
          let cycle_vc = Cycles.check_constant env source default_path tree in
          if cycle_vc <> [] then Vc.emit_scope builder (fun inner -> Vc.emit_block inner cycle_vc)
          else
            Vc.emit_scope builder (fun inner ->
                lower_checked_value inner runner ~lambda_costs ~source ~substitution
                  ~moment:Built_here (find_type ~variant ~name) tree))
        defaults)
    (Mir.read_defaults env.lookups.mir path)

let run_item_check env ~cycle_vc build_vc =
  let symbols = Symbols.create () and lambda_costs = Charges.create_lambda_costs () in
  let runner = Lower.make_runner env symbols in
  let vc = if cycle_vc <> [] then cycle_vc else build_vc runner lambda_costs in
  outcome_of_generated (Vc_gen.generate runner ~lambda_costs vc)

let verify_constant (lookups : Lookups.t) (source : Env.source) ~path : Obligation.outcome =
  let env = make_item_env lookups source ~path in
  match Mir.read_initializer lookups.mir path with
  | None -> Env.raise_bug "the constant `%s` has no MIR" (Path.show path)
  | Some { form = code; _ } ->
      let expected_type =
        Encoding.substitute_type env Types.no_substitution
          (Interface.Definition.read_constant_type lookups.interface path)
      in
      run_item_check env ~cycle_vc:(Cycles.check_constant env source path code)
        (fun runner lambda_costs ->
          Vc.build_block (fun builder ->
              lower_checked_value builder runner ~lambda_costs ~source
                ~substitution:Types.no_substitution ~moment:Returned_value (Some expected_type) code))

let verify_type_clauses builder (runner : Spec.runner) ~source ty
    ({ invariants; potential } : Mir.type_clauses) =
  let env = runner.env in
  Vc.emit_scope builder (fun inner ->
      let value = Symbols.fresh runner.symbols "value" (Encoding.sort_of ty) in
      let store = Store.snapshot_old (Store.bind Store.empty (Locals.Core_local Self) ty value) in
      let valid_fields, valid_assumptions =
        Validity_theory.expand_validity env
          ~eval_formula:(fun ~source ~substitution ~self ~locals ~result ~binders formula ->
            let term, assumptions, notes =
              Spec.eval_formula runner ~in_axiom:false ~source ~substitution ~self ~locals ~result
                ~binders formula
            in
            Vc.emit_notes inner notes;
            (term, assumptions))
          ~validating:[] ~includes_invariants:false ~includes_ranges:true ~deep:false ~binders:[] ty
          value
      in
      Vc.emit_assumes inner valid_assumptions;
      Vc.emit_assume inner valid_fields;
      let spec_ctx =
        Store.to_spec_context runner ~source ~substitution:Types.no_substitution store
      in
      List.iter
        (fun (invariant : Mir.requirement) ->
          let evaluated = Spec.eval spec_ctx invariant.clause in
          Vc.emit_evaluated inner evaluated;
          Vc.emit_assume inner evaluated.term)
        invariants;
      Option.iter
        (fun (written : Mir.formula) ->
          let evaluated = Spec.eval spec_ctx written in
          Vc.emit_evaluated inner evaluated;
          Vc.emit_assert inner
            (Vc.make_check
               (Env.locate env source written.origin)
               (Negative_potential { type_ = ty })
               (Logic.less_equal (Logic.int 0) evaluated.term)))
        potential)

let verify_type (lookups : Lookups.t) (source : Env.source) ~path : Obligation.outcome =
  let env = make_item_env lookups source ~path in
  let ty =
    match Interface.Definition.find_interface lookups.interface path with
    | Some (Interface.Environment.Type_interface iface) ->
        Types.Named { path; arguments = Types.list_generic_arguments iface.type_generics }
    | _ -> Env.raise_bug "%s is not a type" (Path.show path)
  in
  run_item_check env ~cycle_vc:(Cycles.check_type env source path ty) (fun runner lambda_costs ->
      Vc.build_block (fun builder ->
          Option.iter
            (fun { Mir.form = clauses; _ } -> verify_type_clauses builder runner ~source ty clauses)
            (Mir.read_type_clauses lookups.mir path);
          verify_defaults builder runner ~lambda_costs ~source ~substitution:Types.no_substitution
            ~path ~find_type:(fun ~variant ~name -> Encoding.find_field_type env ty variant name)))

let run_explicit_law_proofs builder runner ~lambda_costs ~bound_values ~check_law proofs =
  let env = runner.Spec.env in
  let proof_runner = Capabilities.enter_pure runner in
  let rec bind_params store params values =
    match (params, values) with
    | (local, ty) :: param_rest, (_, term) :: value_rest ->
        let store = Store.note_valid (Store.bind store (Locals.Core_local local) ty term) ty term in
        bind_params store param_rest value_rest
    | _ -> store
  in
  let ran_any = ref false in
  List.iter
    (fun ((proof_source : Env.source), renaming) ->
      Option.iter
        (fun (mir : Mir.t) ->
          ran_any := true;
          let body_parameters =
            List.map
              (fun param_local ->
                match mir.body.locals.(param_local) with
                | { kind = Source { local; _ }; type_; _ } ->
                    (local, Encoding.substitute_type env renaming type_)
                | { kind = Temporary | Lent _; _ } ->
                    Env.raise_bug "a parameter of the proof `%s` is a temporary"
                      (Resolve.Names.show_key proof_source.key))
              mir.body.parameters
          in
          let proof_store = bind_params Store.empty body_parameters bound_values in
          let raw_vc =
            Vc.build_block (fun proof_builder ->
                let out =
                  Lower.lower_body proof_builder proof_runner ~lambda_costs ~source:proof_source
                    ~substitution:renaming ~is_ghost:true ~lambdas:mir.lambdas ~termination:None
                    (Store.snapshot_old proof_store) mir.body
                in
                List.iter
                  (fun ({ edge; _ } : Places.return_exit) ->
                    Vc.emit_scope proof_builder (fun inner ->
                        Vc.emit_guard inner (Logic.conjunction edge.path);
                        check_law inner))
                  out.exits.returns)
          in
          Vc.emit_block builder (Vc.cite_checks ~cited_key:proof_source.key raw_vc))
        (Mir.find_code (env.lookups.mir.read_body_part proof_source.key)))
    proofs;
  !ran_any

let prove_trait_law env ~trait_source ~implements ~for_type ~substitution ~explicit_proofs ~cycle_vc
    (law : Mir.law) is_first =
  let symbols = Symbols.create () and lambda_costs = Charges.create_lambda_costs () in
  let vc, runner =
    Vc.build (fun builder ->
        if is_first then Vc.emit_block builder cycle_vc;
        let store, bound_values =
          List.fold_left
            (fun (store, values) (local, param_ty) ->
              let ty = Encoding.substitute_type env substitution param_ty in
              let label = Option.value (Mir.find_local_name local) ~default:"law" in
              let term = Symbols.fresh symbols label (Encoding.sort_of ty) in
              Vc.emit_assume builder (Validity_theory.make_valid_term env ty term);
              ( Store.note_valid (Store.bind store (Locals.Core_local local) ty term) ty term,
                (ty, term) :: values ))
            (Store.empty, []) law.parameters
        in
        let store = Store.snapshot_old store and bound_values = List.rev bound_values in
        let induction_bound = Termination.find_induction_bound env bound_values in
        let runner = Lower.make_runner ?induction_bound env symbols in
        let spec_ctx = Store.to_spec_context runner ~source:trait_source ~substitution store in
        List.iter (fun req -> emit_assumed_eval builder (Spec.eval spec_ctx req)) law.requires;
        let check_law target_vc =
          let states_ev = Spec.eval spec_ctx law.states in
          Vc.emit_evaluated target_vc states_ev;
          Vc.emit_assert target_vc
            (Vc.make_check
               ~cited:(trait_source.key, law.states.origin)
               Whole_definition
               (Law_may_fail { trait = implements; law = law.name; for_type })
               states_ev.term)
        in
        let matching_proofs =
          List.filter_map
            (fun (name, proof) -> if name = law.name then Some proof else None)
            explicit_proofs
        in
        let ran_proof =
          matching_proofs <> []
          && run_explicit_law_proofs builder runner ~lambda_costs ~bound_values ~check_law
               matching_proofs
        in
        if not ran_proof then check_law builder;
        runner)
  in
  outcome_of_generated (Vc_gen.generate runner ~lambda_costs vc)

let verify_impl ?(substitution = Types.no_substitution) (lookups : Lookups.t) (source : Env.source)
    ~path : Obligation.outcome option =
  Option.bind (Interface.Definition.find_impl_interface lookups.interface path) (fun interface ->
      let for_type = Types.substitute_erased substitution interface.for_type
      and implements = Types.substitute_trait_erased substitution interface.implements in
      Option.bind (Env.find_source lookups implements.trait) (fun (trait_source, _, _) ->
          match (lookups.mir.read_contract_part trait_source.key).laws with
          | [] -> None
          | laws -> (
              match Contracts.list_impl_holes lookups source.key with
              | _ :: _ as holes ->
                  Some { Obligation.obligations = []; holes; evaluated_constants = [] }
              | [] ->
                  let explicit_proofs =
                    Contracts.list_law_proofs lookups (Path.locate_package path) implements for_type
                  in
                  let env =
                    make_item_env lookups ~proven_laws:(implements, for_type) source ~path
                  in
                  let cycle_vc = Vc.scope (Cycles.check_impl env source path) in
                  let law_substitution =
                    Types.substitute_substitution substitution
                      (Contracts.make_trait_substitution lookups implements for_type)
                  in
                  Some
                    (merge_outcomes
                       (List.mapi
                          (fun index law ->
                            prove_trait_law env ~trait_source ~implements ~for_type
                              ~substitution:law_substitution ~explicit_proofs ~cycle_vc law
                              (index = 0))
                          laws)))))

let verify_law_proof (lookups : Lookups.t) (source : Env.source) ~path : Obligation.outcome option =
  let env = make_item_env lookups source ~path in
  match Cycles.check_impl env source path with
  | [] -> None
  | cycle_vc -> Some (run_item_check env ~cycle_vc (fun _ _ -> []))
