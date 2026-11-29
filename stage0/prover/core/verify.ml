let bind_parameters builder env symbols substitution (parameters : Mir.parameter list) =
  let store =
    List.fold_left
      (fun store (parameter : Mir.parameter) ->
        let ty = Encoding.substitute_type env substitution parameter.type_ in
        let label =
          match parameter.local with
          | Self -> "self"
          | _ -> "parameter." ^ Env.read_parameter_name parameter
        in
        let term = Symbols.fresh symbols label (Encoding.sort_of ty) in
        Vc.emit_assume builder (Encoding.make_in_range ty term);
        Vc.emit_assume builder (Validity_theory.make_valid_term env ty term);
        Store.note_valid (Store.bind store (Locals.Core_local parameter.local) ty term) ty term)
      Store.empty parameters
  in
  Store.snapshot_old store

let is_capability_impl_method (lookups : Lookups.t) (path : Path.t) =
  match path with
  | Path.Method { owner = Path.Impl _ as impl; _ } -> (
      match Interface.Definition.find_impl_interface lookups.interface impl with
      | Some interface -> (
          match
            Interface.Definition.find_interface lookups.interface interface.implements.trait
          with
          | Some (Interface.Environment.Trait_interface trait_iface) -> trait_iface.is_capability
          | _ -> false)
      | None -> false)
  | _ -> false

let bind_callback_parameters builder (runner : Spec.runner) ~source ~substitution ~parameters
    ~entry_store ~(own : Contracts.clauses) ~inherited =
  let env = runner.env in
  let bind_param store index callback inherited_ctx =
    match List.nth_opt parameters index with
    | Some (parameter : Mir.parameter) -> (
        match Locals.find_opt (Locals.Core_local parameter.local) store.Store.locals with
        | Some term ->
            Store.record_callable store term
              (Callback_parameter
                 {
                   name = Env.read_parameter_name parameter;
                   contract = callback;
                   inherited = inherited_ctx;
                 })
        | None -> store)
    | None -> store
  in
  let store =
    List.fold_left
      (fun store (index, cb) -> bind_param store index cb None)
      entry_store own.callbacks
  in
  match inherited with
  | Some ((trait_clauses : Contracts.clauses), trait_sub) when env.inherits_precondition ->
      let trait_spec =
        Verify_items.make_entry_clause_context runner trait_clauses ~substitution:trait_sub
          ~parameters ~entry_store ()
      in
      let inherited_ctx : Store.callback_context =
        {
          cb_source = trait_clauses.callee;
          cb_substitution = trait_sub;
          cb_locals = trait_spec.locals;
          cb_types = trait_spec.types;
        }
      in
      List.iter
        (fun (position, own_cb) ->
          match List.nth_opt parameters position with
          | Some (parameter : Mir.parameter) -> (
              match Encoding.substitute_type env substitution parameter.type_ with
              | Types.Function function_type ->
                  let trait =
                    Option.map
                      (fun cb -> (inherited_ctx, cb))
                      (List.assoc_opt position trait_clauses.callbacks)
                  in
                  Callbacks.check_impl_contract builder runner ~source ~substitution
                    ~store:entry_store
                    ~parameter:(Env.read_parameter_name parameter)
                    ~function_type ~own:own_cb ~trait
              | _ -> ())
          | None -> ())
        own.callbacks;
      List.fold_left
        (fun store (index, trait_cb) ->
          if Option.is_some (List.assoc_opt index own.callbacks) then store
          else bind_param store index trait_cb (Some inherited_ctx))
        store trait_clauses.callbacks
  | _ -> store

let check_mut_parameters builder (runner : Spec.runner) ~substitution ~parameters ~location store =
  List.iter
    (fun (parameter : Mir.parameter) ->
      if parameter.mode = Language.Mode.Mut then
        Option.iter
          (fun term ->
            let ty = Encoding.substitute_type runner.env substitution parameter.type_ in
            let moment : Catalog.Prover.invariant_moment =
              match parameter.local with
              | Self -> Self_at_return
              | _ -> Mut_parameter_at_return (Env.read_parameter_name parameter)
            in
            ignore
              (Calls.assert_type_invariant ~deep:true builder runner store ~location ~moment ty term))
          (Locals.find_opt (Locals.Core_local parameter.local) store.locals))
    parameters

let check_ensures builder (runner : Spec.runner) ~parameters ~entry_store ~all_cases ~location
    ~moment ~result ?final_result ?(predicate = fun _ -> true) store =
  List.iter
    (fun ((clauses : Contracts.clauses), clause_sub) ->
      let spec_ctx =
        Verify_items.make_clause_context runner clauses ~substitution:clause_sub
          ~entry_parameters:parameters ~entry_store ~exit_store:store ~result ?final_result ()
      in
      List.iter
        (fun (ensured : Mir.formula) ->
          if predicate ensured then (
            let evaluated = Spec.eval spec_ctx ensured in
            Vc.emit_evaluated builder evaluated;
            Vc.emit_assert builder
              (Vc.make_check ~holds_when:ensured.holds_when
                 ~cited:(clauses.callee.key, ensured.origin)
                 location
                 (Postcondition
                    {
                      clause = Env.quote clauses.callee ensured.origin;
                      promiser =
                        (if clauses.inherited then Some (Contracts.find_promiser clauses.callee)
                         else None);
                      moment;
                    })
                 evaluated.term)))
        clauses.ensures)
    all_cases

let make_function_env (lookups : Lookups.t) ~(source : Env.source) ~path ~condition ~ruled_out
    ~substitution (contract : Mir.contract) (signature : Types.signature option) =
  let is_specification_only =
    match signature with Some sig_ -> sig_.specification_only | None -> false
  in
  let uses =
    match signature with
    | Some sig_ -> sig_.uses
    | None -> Types.make_capability_set [ Built_in Panic; Built_in Run_forever ]
  in
  let base_available = Conditions.decide_available lookups ~current:path ~condition uses in
  let available =
    match ruled_out with
    | Some cap ->
        Types.make_capability_set
          (List.filter (fun c -> Types.find_base c <> cap) (Types.list_capabilities base_available))
    | None -> base_available
  in
  let ruled_out_info =
    Option.map
      (fun cap : Env.ruled_out ->
        {
          capability = cap;
          condition =
            List.map
              (fun (req : Mir.requirement) -> Env.quote source req.clause.origin)
              (Verify_items.list_capability_conditions ~substitution cap contract.conditional_uses);
        })
      ruled_out
  in
  let terminates = is_specification_only || not (Types.may_use (Built_in Run_forever) available) in
  let env =
    Env.make lookups ~home:source.key ~current:path ~condition ~available ~declared_uses:uses
      ?ruled_out:ruled_out_info
      ~node:
        (Mir.Call_edges.resolve_node
           { interface = lookups.interface; mir = lookups.mir }
           path substitution)
      ~terminates ~measures:contract.decreases
      ~inherits_precondition:
        (Option.is_some (Interface.Impls.find_implemented_method lookups.interface path))
  in
  (env, is_specification_only)

let make_promise_cases env ~(parameters : Mir.parameter list) ~entry_store
    ~counts_provider_potential all_cases =
  List.map
    (fun ((clauses : Contracts.clauses), clause_sub) ->
      let locals =
        List.fold_left
          (fun map (index, (param : Mir.parameter)) ->
            match
              Option.bind (List.nth_opt parameters index) (fun entry_param ->
                  Locals.find_opt (Locals.Core_local entry_param.local) entry_store.Store.locals)
            with
            | Some term -> Locals.add (Locals.Core_local param.local) term map
            | None -> map)
          entry_store.locals
          (List.mapi (fun index param -> (index, param)) clauses.parameters)
      in
      ( clause_sub,
        locals,
        Cost_promises.list_promises env clauses.callee locals clauses.costs
          ~inherited:clauses.inherited ~counts_provider_potential ))
    all_cases

let verify_function_under ~condition ~only_conditional ?ruled_out ~substitution
    (lookups : Lookups.t) (source : Env.source) ~path (contract : Mir.contract) (mir : Mir.t)
    (signature : Types.signature option) : Obligation.outcome * Types.condition list =
  let env, is_specification_only =
    make_function_env lookups ~source ~path ~condition ~ruled_out ~substitution contract signature
  in
  let symbols = Symbols.create () and lambda_costs = Charges.create_lambda_costs () in
  let base_runner = Lower.make_runner env symbols in
  let cycle_vc =
    if condition <> [] || Option.is_some ruled_out then []
    else Cycles.check_function env source path
  in
  if cycle_vc <> [] then
    ( Verify_items.outcome_of_generated
        (Vc_gen.generate ~substitution base_runner ~lambda_costs cycle_vc),
      [] )
  else
    let output =
      match signature with
      | Some { output = Returns ty; _ } -> Some (Encoding.substitute_type env substitution ty)
      | _ -> None
    and lend_output =
      match signature with
      | Some { output = Lends (mode, ty); _ } ->
          Some (mode, Encoding.substitute_type env substitution ty)
      | _ -> None
    in
    let own =
      match Contracts.find_function_contract env path with
      | Some resolved ->
          Contracts.keep_holding env ~substitution:Types.no_substitution
            { resolved.callee_clauses with callee = source }
      | None -> Env.raise_bug "`%s` has no contract" (Resolve.Names.show_key source.key)
    in
    let inherited =
      Option.map
        (fun (clauses, sub) -> (Contracts.keep_holding env ~substitution:sub clauses, sub))
        (Contracts.find_inherited_clauses env path)
    in
    let added =
      List.map
        (fun (clauses, sub) -> (Contracts.keep_holding env ~substitution:sub clauses, sub))
        (Contracts.list_added_clauses env path)
    in
    let all_cases = ((own, substitution) :: Option.to_list inherited) @ added in
    let active_decreases =
      if own.decreases <> [] then own.decreases
      else
        match inherited with Some (clauses, _) -> clauses.decreases | None -> contract.decreases
    in
    let full_vc, runner =
      Vc.build (fun builder ->
          if (not only_conditional) && Option.is_none ruled_out then
            Verify_items.verify_defaults builder base_runner ~lambda_costs ~source ~substitution
              ~path ~find_type:(fun ~variant:_ ~name ->
                List.find_map
                  (fun (param : Mir.parameter) ->
                    if Env.read_parameter_name param = name then
                      Some (Encoding.substitute_type env substitution param.type_)
                    else None)
                  contract.parameters);
          let entry_store = bind_parameters builder env symbols substitution contract.parameters in
          let term_entry_vc, termination, find_induction_premise, check_spec_call =
            Termination.create base_runner ~source ~substitution ~parameters:contract.parameters
              ~entry_store ~decreases:active_decreases
          in
          let runner = Lower.make_runner ~find_induction_premise ~check_spec_call env symbols in
          let raw_promise_cases =
            make_promise_cases env ~parameters:contract.parameters ~entry_store
              ~counts_provider_potential:(is_capability_impl_method lookups path)
              all_cases
          in
          let promises = List.concat_map (fun (_, _, ps) -> ps) raw_promise_cases in
          let cost_tracker =
            Charges.create_tracker runner ~lambda_costs ~substitution ~promises
              ~body:(Some mir.body)
          in
          let entry_store =
            if is_specification_only then entry_store
            else
              Store.init_costs entry_store
                (List.map
                   (fun (promise : Cost_promises.promise) ->
                     (promise.counter, promise.clause.holds_when))
                   promises
                @ Cost_promises.list_loop_counters env entry_store.locals mir.body)
          in
          let promise_cases =
            List.map
              (fun (sub, locals, ps) -> (sub, { entry_store with locals }, ps))
              raw_promise_cases
          in
          Verify_items.check_preconditions builder runner ~source ~path ~substitution
            ~parameters:contract.parameters ~entry_store ~own ~inherited ~ruled_out;
          Verify_items.check_trait_no_allocation_abort builder env ~condition ~path;
          if not is_specification_only then
            Cost_promises.check_promise_amounts builder runner ~substitution entry_store promises
              ~output;
          Vc.emit_block builder term_entry_vc;
          let check_costs inner ~location ~result ?final_result store =
            if not is_specification_only then
              List.iter
                (fun (clause_sub, clause_entry_store, case_promises) ->
                  List.iter
                    (fun promise ->
                      Cost_promises.check_promise inner runner ~substitution:clause_sub
                        clause_entry_store promise ~at:store ~result ~final_result ~location)
                    case_promises)
                promise_cases
          in
          let check_return inner ({ edge; value; origin } : Places.return_exit) =
            let location = Env.locate env source origin in
            let guard = Logic.conjunction edge.path in
            Vc.emit_scope inner (fun scope_builder ->
                Vc.emit_guard scope_builder guard;
                (match (value, output) with
                | Some term, Some out_ty ->
                    ignore
                      (Calls.assert_type_invariant ~deep:true scope_builder runner edge.store
                         ~location ~moment:Returned_value out_ty term)
                | _ -> ());
                check_mut_parameters scope_builder runner ~substitution
                  ~parameters:contract.parameters ~location edge.store;
                check_ensures scope_builder runner ~parameters:contract.parameters ~entry_store
                  ~all_cases ~location ~moment:At_return ~result:value edge.store);
            Vc.emit_scope inner (fun scope_builder ->
                Vc.emit_guard scope_builder guard;
                check_costs scope_builder ~location ~result:value edge.store)
          in
          let check_yield inner ({ edge; mode; value; yielded; origin } : Places.yield_exit) =
            let location = Env.locate env source origin in
            let guard = Logic.conjunction edge.path in
            let lend_ty = match lend_output with Some (_, ty) -> Some ty | None -> output in
            Vc.emit_scope inner (fun scope_builder ->
                Vc.emit_guard scope_builder guard;
                Option.iter
                  (fun ty ->
                    ignore
                      (Calls.assert_type_invariant ~deep:true scope_builder runner edge.store
                         ~location ~moment:Part_lent ty value))
                  lend_ty;
                check_ensures scope_builder runner ~parameters:contract.parameters ~entry_store
                  ~all_cases ~location ~moment:Where_lent ~result:(Some value)
                  ~predicate:(fun ensured ->
                    mode <> Language.Mode.Mut || not (Spec.holds_at_lend_end ensured))
                  edge.store;
                if mode = Language.Mode.Mut then (
                  let final_ty = Option.value lend_ty ~default:Types.unit in
                  let final_term =
                    Symbols.fresh symbols "final_result" (Encoding.sort_of final_ty)
                  in
                  Vc.emit_assume scope_builder
                    (Validity_theory.make_valid_term env final_ty final_term);
                  let final_store =
                    Lends.write_yielded scope_builder runner ~source ~substitution
                      ~infos:mir.body.locals edge.store yielded final_term
                  in
                  let _, final_store = Store.pop_all_lends final_store in
                  check_mut_parameters scope_builder runner ~substitution
                    ~parameters:contract.parameters ~location final_store;
                  check_ensures scope_builder runner ~parameters:contract.parameters ~entry_store
                    ~all_cases ~location ~moment:At_lend_end ~result:(Some value)
                    ~final_result:final_term ~predicate:Spec.holds_at_lend_end final_store));
            Vc.emit_scope inner (fun scope_builder ->
                Vc.emit_guard scope_builder guard;
                check_costs scope_builder ~location ~result:(Some value) edge.store)
          in
          let entry_store =
            bind_callback_parameters builder runner ~source ~substitution
              ~parameters:contract.parameters ~entry_store ~own ~inherited
          in
          Vc.emit_scope builder (fun body_builder ->
              let out =
                Lower.lower_body body_builder runner ~lambda_costs ~source ~substitution
                  ~is_ghost:is_specification_only ~lambdas:mir.lambdas ~charges:cost_tracker
                  ~termination:(Some termination) entry_store mir.body
              in
              List.iter (check_return body_builder) out.exits.returns;
              List.iter (check_yield body_builder) out.exits.yields);
          Vc.emit_block builder (Termination.check_body termination mir);
          runner)
    in
    let generated = Vc_gen.generate ~substitution ~only_conditional runner ~lambda_costs full_vc in
    (Verify_items.outcome_of_generated generated, generated.undecided)

let collect_conditional_runs (lookups : Lookups.t) ~(source : Env.source) ~path ~substitution
    (contract : Mir.contract) (mir : Mir.t) (signature : Types.signature option) =
  let base_env =
    Env.make lookups ~home:source.key ~current:path ~terminates:false ~measures:[]
      ~inherits_precondition:false
  in
  let clauses_conditions sub ~requires ~ensures ~decreases ~costs ~callbacks =
    List.map (fun (req : Mir.requirement) -> (sub, req.clause.holds_when)) requires
    @ List.map (fun (formula : Mir.formula) -> (sub, formula.holds_when)) (ensures @ decreases)
    @ List.map (fun (cost : Mir.cost) -> (sub, cost.holds_when)) costs
    @ List.concat_map
        (fun (_, (cb : Mir.callback)) ->
          List.map (fun (f : Mir.formula) -> (sub, f.holds_when)) (cb.requires @ cb.ensures))
        callbacks
  in
  let body_conditions = ref [] in
  Mir.iter_code
    (fun (stmt : Mir.statement) ->
      match stmt.kind with
      | Basic (Ghost_assert { condition; _ }) ->
          body_conditions := (substitution, condition.holds_when) :: !body_conditions
      | While { loop; _ } | For { loop; _ } ->
          List.iter
            (function
              | Mir.Cost cost ->
                  body_conditions := (substitution, cost.holds_when) :: !body_conditions
              | Mir.Invariant formula ->
                  body_conditions := (substitution, formula.holds_when) :: !body_conditions
              | Mir.Decreases formulas ->
                  List.iter
                    (fun (f : Mir.formula) ->
                      body_conditions := (substitution, f.holds_when) :: !body_conditions)
                    formulas)
            loop.clauses
      | _ -> ())
    mir;
  let uses_conditions sub = function
    | None -> []
    | Some (sig_ : Types.signature) ->
        List.filter_map
          (function Types.Capability_unless { unless; _ } -> Some (sub, unless) | _ -> None)
          (Types.list_capabilities sig_.uses)
  in
  let inherited_cap_conditions =
    match Interface.Impls.find_implemented_method lookups.interface path with
    | Some implemented ->
        uses_conditions
          (Types.substitute_substitution substitution implemented.implementation.substitution)
          (Interface.Impls.read_signature lookups.interface implemented.declaration)
    | None -> []
  in
  let extra_clause_sets =
    Option.to_list (Contracts.find_inherited_clauses base_env path)
    @ Contracts.list_added_clauses base_env path
  in
  let raw_conditions =
    uses_conditions substitution signature
    @ inherited_cap_conditions
    @ clauses_conditions substitution ~requires:contract.requires ~ensures:contract.ensures
        ~decreases:contract.decreases ~costs:contract.costs ~callbacks:contract.callbacks
    @ List.rev !body_conditions
    @ List.concat_map
        (fun ((clauses : Contracts.clauses), sub) ->
          let composed = Types.substitute_substitution substitution sub in
          clauses_conditions composed ~requires:clauses.requires ~ensures:clauses.ensures
            ~decreases:clauses.decreases ~costs:clauses.costs ~callbacks:clauses.callbacks)
        extra_clause_sets
  in
  List.fold_left
    (fun acc (sub, cond) ->
      match Conditions.decide base_env ~substitution:sub cond with
      | Elsewhere (Some undecided) when not (List.mem undecided acc) -> acc @ [ undecided ]
      | _ -> acc)
    [] raw_conditions

let verify_function ?(substitution = Types.no_substitution) (lookups : Lookups.t)
    (source : Env.source) ~path : Obligation.outcome =
  let contract =
    match Mir.read_contract lookups.mir path with
    | Some { form; _ } -> form
    | None -> Env.raise_bug "`%s` has no MIR of its contract" (Resolve.Names.show_key source.key)
  and mir =
    match Mir.read_code lookups.mir path with
    | Some { form; _ } -> form
    | None -> Env.raise_bug "`%s` has a body and no MIR" (Resolve.Names.show_key source.key)
  and signature =
    Option.map
      (Types.map_signature (Types.substitute_erased substitution))
      (Interface.Impls.read_signature lookups.interface path)
  in
  let run ~condition ~only_conditional ?ruled_out () =
    verify_function_under ~condition ~only_conditional ?ruled_out ~substitution lookups source ~path
      contract mir signature
  in
  let base, dynamic_conditions = run ~condition:[] ~only_conditional:false () in
  let ruled_out_runs =
    Option.fold ~none:[]
      ~some:(fun (sig_ : Types.signature) ->
        List.filter_map
          (function
            | Types.Capability_unless_values cap ->
                Some (fst (run ~condition:[] ~only_conditional:false ~ruled_out:cap ()))
            | _ -> None)
          (Types.list_capabilities sig_.uses))
      signature
  in
  let static_conditions =
    collect_conditional_runs lookups ~source ~path ~substitution contract mir signature
  in
  let extra_conditions =
    List.fold_left
      (fun acc cond -> if List.mem cond acc then acc else acc @ [ cond ])
      static_conditions dynamic_conditions
  in
  let extras =
    List.map (fun condition -> fst (run ~condition ~only_conditional:true ())) extra_conditions
  in
  match ruled_out_runs @ extras with
  | [] -> base
  | more -> Verify_items.merge_outcomes (base :: more)
