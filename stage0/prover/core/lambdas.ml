let make_lifting symbols ~start_mark ~end_mark ~start_decl_mark ~param_terms ~bound_params =
  let variables = List.map (fun (sym, _) -> Logic.Symbol sym) bound_params in
  let param_sorts = List.map snd bound_params in
  let replaced = Tables.Symbol_table.create 16 in
  List.iteri
    (fun i term ->
      match term with
      | Logic.Symbol sym -> Tables.Symbol_table.replace replaced sym (List.nth variables i)
      | _ -> ())
    param_terms;
  let lifted_fns = Tables.Symbol_table.create 8 in
  let is_body_symbol sym =
    Symbols.is_fresh_between start_mark end_mark sym
    ||
    match sym with
    | Logic.Symbol.Lambda { definition; _ } -> Symbols.mentions_fresh_since start_mark definition
    | _ -> false
  in
  List.iter
    (function
      | Logic.Constant (sym, sort)
        when (not (Tables.Symbol_table.mem replaced sym)) && is_body_symbol sym ->
          let lifted = Logic.Symbol.Lifted sym in
          Symbols.declare symbols (Logic.Function (lifted, param_sorts, sort));
          Tables.Symbol_table.replace replaced sym (Logic.Apply (lifted, variables))
      | Logic.Function (sym, inputs, sort)
        when (not (Tables.Symbol_table.mem replaced sym)) && is_body_symbol sym ->
          let lifted = Logic.Symbol.Lifted sym in
          Symbols.declare symbols (Logic.Function (lifted, inputs @ param_sorts, sort));
          Tables.Symbol_table.replace lifted_fns sym lifted
      | _ -> ())
    (Symbols.list_declarations_since symbols start_decl_mark);
  Logic.map_bottom_up (function
    | Logic.Symbol sym as term ->
        Option.value (Tables.Symbol_table.find_opt replaced sym) ~default:term
    | Logic.Apply (sym, args) as term -> (
        match Tables.Symbol_table.find_opt replaced sym with
        | Some replacement -> replacement
        | None -> (
            match Tables.Symbol_table.find_opt lifted_fns sym with
            | Some lifted -> Logic.Apply (lifted, args @ variables)
            | None -> term))
    | term -> term)

let generalize_lambda vc symbols ~(fn_type : Types.function_type) ~lam_ty ~lam_term ~start_mark
    ~end_mark ~start_decl_mark ~param_entries ~premises ~body_facts ~returns ~may_abort =
  let rb = Callbacks.make_relation_binders symbols "lam" fn_type in
  let input_binders = List.map (fun (_, _, ty, sym) -> (sym, Encoding.sort_of ty)) rb.inputs in
  let param_terms = List.map (fun (_, _, _, term) -> term) param_entries in
  if Callbacks.is_in_the_logic fn_type && not may_abort then (
    let lift =
      make_lifting symbols ~start_mark ~end_mark ~start_decl_mark ~param_terms
        ~bound_params:input_binders
    in
    let premise = lift (Logic.conjunction premises) in
    let applied = Callbacks.apply_function fn_type lam_term (List.map snd rb.entries) in
    List.iter
      (fun fact ->
        Vc.emit_assume vc (Logic.forall (input_binders, Logic.( ==> ) premise (lift fact))))
      body_facts;
    List.iter
      (fun (ret_path, _, ret_val) ->
        Option.iter
          (fun value ->
            let body =
              Logic.( ==> ) premise
                (Logic.( ==> )
                   (lift (Logic.conjunction ret_path))
                   (Logic.equal applied (lift value)))
            in
            Vc.emit_assume vc (Logic.forall ~trigger:[ applied ] (input_binders, body)))
          ret_val)
      returns;
    Callbacks.emit_logic_link vc symbols fn_type lam_ty lam_term)
  else
    let lift =
      make_lifting symbols ~start_mark ~end_mark ~start_decl_mark ~param_terms
        ~bound_params:rb.all_binders
    in
    let premise = lift (Logic.conjunction premises) in
    let holds =
      Callbacks.make_callback_ensures_term fn_type lam_term (Encoding.sort_of lam_ty)
        (List.map
           (fun (i, mode, ty, in_sym) ->
             ( mode,
               ty,
               Logic.Symbol in_sym,
               Option.map (fun (s, _) -> Logic.Symbol s) (List.assoc_opt i rb.muts) ))
           rb.inputs)
        rb.result_term
    in
    let emit_rel stmt =
      Vc.emit_assume vc
        (Logic.forall ~trigger:[ holds ]
           (rb.all_binders, Logic.( ==> ) holds (Logic.( ==> ) premise stmt)))
    in
    List.iter (fun fact -> emit_rel (lift fact)) body_facts;
    let param_keys = List.mapi (fun i (key, _, _, _) -> (i, key)) param_entries in
    List.iter
      (fun (ret_path, ret_store, ret_val) ->
        let mut_eqs =
          List.filter_map
            (fun (i, (out_sym, _)) ->
              Option.bind (List.assoc_opt i param_keys) (fun key ->
                  Option.map
                    (fun v -> Logic.equal (Logic.Symbol out_sym) (lift v))
                    (Locals.find_opt key ret_store.Store.locals)))
            rb.muts
        in
        let res_eq =
          match (rb.result_binder, ret_val) with
          | Some (res_sym, _), Some value -> [ Logic.equal (Logic.Symbol res_sym) (lift value) ]
          | _ -> []
        in
        emit_rel
          (Logic.( ==> ) (lift (Logic.conjunction ret_path)) (Logic.conjunction (mut_eqs @ res_eq))))
      returns;
    if returns <> [] then
      emit_rel
        (Logic.disjunction (List.map (fun (path, _, _) -> lift (Logic.conjunction path)) returns))

let prepare_lambda_entry (runner : Spec.runner) (ctx : Places.context) (enclosing_store : Store.t)
    (lambda_body : Mir.body) ~captures ~cb_opt =
  let env = runner.env and symbols = runner.symbols in
  let cap_store =
    List.fold_left
      (fun acc (cap_local, cap_ty, cap_term, is_valid) ->
        let acc = Store.bind acc (Locals.Core_local cap_local) cap_ty cap_term in
        let acc =
          match Store.find_callable enclosing_store cap_term with
          | Some knowledge -> Store.record_callable acc cap_term knowledge
          | None -> acc
        in
        if is_valid then Store.note_valid acc cap_ty cap_term else acc)
      Store.empty captures
  in
  let lam_mark = Symbols.mark symbols and lam_decl_mark = Symbols.decl_mark symbols in
  let pre_vc, (lam_store, param_entries) =
    Vc.build (fun pre ->
        let lam_store, param_entries =
          List.fold_left
            (fun (store, entries) param_local ->
              let info = lambda_body.locals.(param_local) in
              let ty = Encoding.substitute_type env ctx.substitution info.type_ in
              let key = Locals.make_key lambda_body.locals param_local in
              let mode =
                match info.kind with Source { mode; _ } -> mode | Temporary | Lent _ -> Read
              in
              let ty, term = Callbacks.fresh_valid_term pre env symbols "lam_param" ty in
              ( Store.note_valid (Store.bind store key ty term) ty term,
                entries @ [ (key, mode, ty, term) ] ))
            (cap_store, []) lambda_body.parameters
        in
        let lam_store = Store.snapshot_old lam_store in
        Option.iter
          (fun ((_, _, _, (cb : Mir.callback)) as exp) ->
            let params = List.map (fun (_, _, ty, term) -> (ty, term, None)) param_entries in
            Callbacks.assume_formulas pre
              (Callbacks.bind_expected runner exp params ~use_exit:false)
              cb.requires)
          cb_opt;
        (lam_store, param_entries))
  in
  (lam_mark, lam_decl_mark, pre_vc, lam_store, param_entries)

let body_may_abort (ctx : Places.context) (lambda_body : Mir.body) =
  let env = ctx.runner.env in
  Mir.Call_edges.body_may_abort
    { interface = env.lookups.interface; mir = env.lookups.mir }
    ctx.substitution ~lambdas:ctx.lambdas lambda_body ~may_abort:env.lookups.may_abort

let generalize_spec_lambda ~lower_statements vc (ctx : Places.context) (enclosing_store : Store.t)
    ~body_index ~captures ~lam_ty ~lam_term =
  if body_index >= Array.length ctx.lambdas then ()
  else
    match lam_ty with
    | Types.Function fn_type ->
        let lambda_body = ctx.lambdas.(body_index) in
        let lam_mark, lam_decl_mark, pre_vc, lam_store, param_entries =
          prepare_lambda_entry ctx.runner ctx enclosing_store lambda_body ~captures ~cb_opt:None
        in
        let param_syms =
          List.filter_map
            (function _, _, _, Logic.Symbol sym -> Some sym | _ -> None)
            param_entries
        in
        let lam_ctx : Places.context =
          {
            ctx with
            is_ghost = true;
            bound_vars = param_syms @ ctx.bound_vars;
            charges = None;
            termination = ctx.termination;
            infos = lambda_body.locals;
            provided_mut = [];
          }
        in
        let body_vc, (out : Places.outcome) =
          Vc.build (fun b -> lower_statements b lam_ctx lam_store lambda_body.code.statements)
        in
        let lam_end_mark = Symbols.mark ctx.runner.symbols in
        Vc.emit_notes vc (Vc.flatten_to_evaluated body_vc (Logic.Boolean true)).notes;
        let returns =
          List.map
            (fun (r : Places.return_exit) -> (r.edge.path, r.edge.store, r.value))
            out.exits.returns
        in
        generalize_lambda vc ctx.runner.symbols ~fn_type ~lam_ty ~lam_term ~start_mark:lam_mark
          ~end_mark:lam_end_mark ~start_decl_mark:lam_decl_mark ~param_entries
          ~premises:(Vc.export_assumptions ~include_asserts:true pre_vc)
          ~body_facts:(Vc.export_assumptions ~include_asserts:true body_vc)
          ~returns ~may_abort:(body_may_abort ctx lambda_body)
    | _ -> ()

let verify_lambda ~lower_statements vc (ctx : Places.context) (enclosing_store : Store.t)
    ~body_index ~captures ~lam_ty ~lam_term ~cb_opt ~lam_origin =
  if body_index >= Array.length ctx.lambdas then ()
  else
    let lambda_body = ctx.lambdas.(body_index) in
    let env = ctx.runner.env and symbols = ctx.runner.symbols in
    let location = Env.locate env ctx.source lam_origin in
    let fn_type_opt = match lam_ty with Types.Function ft -> Some ft | _ -> None in
    let lam_uses = match fn_type_opt with Some ft -> ft.uses | None -> Types.no_capabilities in
    let lam_runner = Capabilities.enter_capabilities ctx.runner lam_uses in
    let lam_env = lam_runner.env in
    let may_abort = body_may_abort ctx lambda_body in
    if
      env.condition = []
      && (match fn_type_opt with Some ft -> Types.states_no_allocation ft.costs | None -> false)
      && may_abort
    then
      Vc.emit_assert vc
        (Vc.make_check location (May_not_return_under_no_allocation This_lambda)
           (Logic.Boolean false));
    let lam_mark, lam_decl_mark, pre_vc, lam_store, param_entries =
      prepare_lambda_entry lam_runner ctx enclosing_store lambda_body ~captures ~cb_opt
    in
    let fn_costs = match fn_type_opt with Some ft -> ft.costs | None -> [] in
    let promised =
      List.filter_map
        (fun (cost : Types.cost) ->
          match cost.resource with
          | Types.Metric metric ->
              let counting : Costs.counting =
                match cost.bound with
                | Order_of -> Units
                | No_more_than _ -> At_most
                | Exactly_cost _ -> Exactly
              in
              Some
                ( { Costs.resource = Metric metric; counting; amortized = cost.amortized },
                  cost.bound )
          | Calls _ -> None)
        fn_costs
    in
    let operand_counters =
      List.filter_map
        (fun metric ->
          let counter = Costs.make_operand_counter metric in
          let is_counted =
            List.exists
              (fun ((enclosing : Costs.counter), _) -> enclosing.resource = counter.resource)
              enclosing_store.costs.spent
          in
          if is_counted && Costs.find_stated_operand fn_costs metric = None then
            Some (metric, counter)
          else None)
        [ Language.Metric.Time; Allocations; Allocated_bytes ]
    in
    let loop_counters = Cost_promises.list_loop_counters lam_env lam_store.locals lambda_body in
    let lam_store =
      Store.init_costs lam_store
        (List.map (fun (counter, _) -> (counter, [])) promised
        @ List.map (fun (_, counter) -> (counter, [])) operand_counters
        @ loop_counters)
    in
    let lam_tracker =
      Charges.create_tracker ?enclosing:ctx.charges lam_runner ~lambda_costs:ctx.lambda_costs
        ~substitution:ctx.substitution ~promises:[] ~body:(Some lambda_body)
    in
    let out_ty_opt =
      Option.map
        (fun (ft : Types.function_type) ->
          Encoding.substitute_type lam_env ctx.substitution ft.output)
        fn_type_opt
    in
    let rec_mark = Charges.count_recursive_costs_assumed lam_tracker in
    let lam_ctx : Places.context =
      {
        ctx with
        runner = lam_runner;
        is_ghost = false;
        spec = None;
        charges = Some lam_tracker;
        termination = ctx.termination;
        infos = lambda_body.locals;
        provided_mut = [];
      }
    in
    let body_vc, (out : Places.outcome) =
      Vc.build (fun builder ->
          lower_statements builder lam_ctx lam_store lambda_body.code.statements)
    in
    let lam_end_mark = Symbols.mark symbols in
    let return_list =
      List.map
        (fun (r : Places.return_exit) -> (r.edge.path, r.edge.store, r.value))
        out.exits.returns
    in
    let check_return inner
        ({ edge = { path; store = ret_store }; value = ret_val; origin } : Places.return_exit) =
      let ret_loc = Env.locate lam_env ctx.source origin in
      Vc.emit_scope inner (fun builder ->
          Vc.emit_guard builder (Logic.conjunction path);
          (match (ret_val, out_ty_opt) with
          | Some term, Some out_ty ->
              ignore
                (Calls.assert_type_invariant ~deep:true builder lam_runner ret_store
                   ~location:ret_loc ~moment:Lambda_result out_ty term)
          | _ -> ());
          List.iter
            (fun (key, mode, ty, _) ->
              if mode = Language.Mode.Mut then
                Option.iter
                  (fun term ->
                    ignore
                      (Calls.assert_type_invariant ~deep:true builder lam_runner ret_store
                         ~location:ret_loc ~moment:Lambda_mut_parameter ty term))
                  (Locals.find_opt key ret_store.locals))
            param_entries;
          Option.iter
            (fun ((clauses, _, _, (cb : Mir.callback)) as exp) ->
              if cb.ensures <> [] then
                let params =
                  List.map
                    (fun (key, mode, ty, entry) ->
                      ( ty,
                        entry,
                        if mode = Language.Mode.Mut then Locals.find_opt key ret_store.locals
                        else None ))
                    param_entries
                in
                let ens_ctx =
                  Callbacks.bind_expected lam_runner ?result:ret_val exp params ~use_exit:true
                in
                List.iter
                  (fun (ens : Mir.formula) ->
                    let ev = Spec.eval ens_ctx ens in
                    Vc.emit_evaluated builder ev;
                    Vc.emit_assert builder
                      (Vc.make_check ~cited:(clauses.callee.key, ens.origin) ret_loc
                         (Lambda_promise { promise = Env.quote clauses.callee ens.origin })
                         ev.term))
                  cb.ensures)
            cb_opt;
          List.iter
            (fun (counter, bound) ->
              let spent = Store.lookup_spent ret_store counter in
              let goal =
                match bound with
                | Types.No_more_than limit -> Logic.less_equal spent (Logic.Integer limit)
                | Types.Exactly_cost limit -> Logic.equal spent (Logic.Integer limit)
                | Types.Order_of -> Logic.less_equal spent (Costs.bound (Logic.int 1))
              in
              let counting : Catalog.Prover.counting =
                match counter.counting with Units | At_most -> Upper_bound | Exactly -> Exact
              in
              Vc.emit_assert builder
                (Vc.make_check ret_loc (Lambda_cost { counting; type_ = lam_ty }) goal))
            promised)
    in
    let varies = Symbols.mentions_fresh_since lam_mark in
    let pre_facts = Vc.export_assumptions ~include_asserts:true pre_vc in
    let body_facts = Vc.export_assumptions ~include_asserts:true body_vc in
    let all_facts = pre_facts @ body_facts in
    let bounds, bound_checks =
      List.fold_left
        (fun (bounds, checks) (metric, counter) ->
          let spents =
            List.map (fun (_, store, _) -> Store.lookup_spent store counter) return_list
          in
          let most =
            match spents with
            | [] -> Costs.zero
            | first :: rest -> List.fold_left Logic.larger first rest
          in
          match Costs.find_cost_bound ~varies ~facts:all_facts most with
          | Some bound ->
              let holds_when =
                if Store.is_conditional_counter enclosing_store counter then env.condition else []
              in
              let check_vc =
                Vc.build_block (fun builder ->
                    List.iter2
                      (fun (path, _, _) spent ->
                        Vc.emit_scope builder (fun inner ->
                            Vc.emit_guard inner (Logic.conjunction path);
                            Vc.emit_assert inner
                              (Vc.make_check ~holds_when location
                                 (Lambda_call_above_bound { metric })
                                 (Logic.less_equal spent bound))))
                      return_list spents)
              in
              ((metric, bound) :: bounds, checks @ check_vc)
          | None -> (bounds, checks))
        ([], []) operand_counters
    in
    Charges.note_lambda_cost ctx.lambda_costs lam_term
      ~captures:(List.map (fun (cap, _, _, _) -> cap) captures)
      ~assumes_recursive_costs:(Charges.count_recursive_costs_assumed lam_tracker > rec_mark)
      ~bounds;
    Vc.emit_scope vc (fun inner ->
        Vc.emit_block inner pre_vc;
        Vc.emit_block inner (Vc.isolate_guards body_vc);
        List.iter (check_return inner) out.exits.returns;
        Vc.emit_block inner bound_checks);
    Option.iter
      (fun fn_type ->
        generalize_lambda vc symbols ~fn_type ~lam_ty ~lam_term ~start_mark:lam_mark
          ~end_mark:lam_end_mark ~start_decl_mark:lam_decl_mark ~param_entries ~premises:pre_facts
          ~body_facts ~returns:return_list ~may_abort)
      fn_type_opt

let find_callee_callback (callee : Callee.t) (values : Store.passed_arg list) position =
  match callee.target with
  | Definition definition ->
      Option.bind definition.contract (fun contract ->
          let entries =
            List.map (fun (arg : Store.passed_arg) -> (arg.position, arg.term)) values
          in
          let try_clauses (clauses : Contracts.clauses) =
            Option.map
              (fun cb -> (clauses, definition.substitution_of clauses, entries, cb))
              (List.assoc_opt position clauses.callbacks)
          in
          match try_clauses contract.callee_clauses with
          | Some _ as hit -> hit
          | None -> Option.bind contract.trait_clauses try_clauses)
  | Function_value | Intrinsic _ -> None

let build_canonical_lambda ~lower_statements (ctx : Places.context) ~(lambda_body : Mir.body)
    ~captures ~result_type =
  let env = ctx.runner.env and symbols = ctx.runner.symbols in
  let start_mark = Symbols.mark symbols in
  let param_binders =
    List.mapi
      (fun index param_local ->
        let ty =
          Encoding.substitute_type env ctx.substitution lambda_body.locals.(param_local).type_
        in
        ( param_local,
          ty,
          Symbols.fresh_name symbols "lam.arg",
          Symbols.make_variable "lam.arg" ~numbers:[ index ],
          Encoding.sort_of ty ))
      lambda_body.parameters
  in
  let lam_store =
    List.fold_left
      (fun store (cap_local, cap_ty, cap_term) ->
        Store.bind store (Locals.Core_local cap_local) cap_ty cap_term)
      Store.empty captures
    |> fun base ->
    List.fold_left
      (fun store (param_local, ty, sym, _, _) ->
        Store.bind store (Locals.make_key lambda_body.locals param_local) ty (Logic.Symbol sym))
      base param_binders
  in
  let out_sort =
    match result_type with
    | Types.Function { output; _ } -> Encoding.sort_of output
    | _ -> Encoding.sort_of result_type
  in
  let own_syms = List.map (fun (_, _, sym, _, _) -> sym) param_binders in
  let spec_state : Places.spec_state =
    {
      in_axiom = false;
      result = None;
      final_result = None;
      binders =
        List.map
          (fun (_, ty, sym, _, sort) ->
            (sym, sort, Validity_theory.make_valid_term env ty (Logic.Symbol sym)))
          param_binders;
      holds_when = [];
      evaluating_requires = [];
      limiting = [];
      expected_sort = out_sort;
    }
  in
  let lam_ctx : Places.context =
    {
      ctx with
      is_ghost = true;
      bound_vars = own_syms @ ctx.bound_vars;
      spec = Some spec_state;
      charges = None;
      termination = None;
      infos = lambda_body.locals;
      provided_mut = [];
    }
  in
  let binder_sorts = List.map (fun (_, _, sym, _, sort) -> (sym, sort)) param_binders in
  let body_vc, (out : Places.outcome) =
    Symbols.with_binders symbols binder_sorts (fun () ->
        Vc.build (fun builder ->
            lower_statements builder lam_ctx lam_store lambda_body.code.statements))
  in
  match Places.merge_return_values out.exits.returns with
  | None -> Env.raise_unsupported Whole_definition Unreadable_function_value
  | Some body_term ->
      let ev = Vc.flatten_to_evaluated body_vc body_term in
      let has_fresh_body_symbol term =
        let has_fresh = ref false in
        Logic.iter_subterms
          (fun ~bound -> function
            | Logic.Symbol (Logic.Symbol.Variable { numbers = [ id ]; _ } as sym)
            | Logic.Apply ((Logic.Symbol.Variable { numbers = [ id ]; _ } as sym), _)
              when id > start_mark
                   && (not (List.mem sym own_syms))
                   && not (List.mem_assoc sym bound) ->
                has_fresh := true
            | Logic.Symbol (Logic.Symbol.Lambda { definition; _ })
              when Symbols.mentions_fresh_since start_mark definition ->
                has_fresh := true
            | _ -> ())
          term;
        !has_fresh
      in
      if has_fresh_body_symbol body_term || Logic.mentions ctx.bound_vars body_term then
        Env.raise_unsupported Whole_definition Unreadable_function_value;
      let rename_pairs =
        List.map (fun (_, _, sym, canon, _) -> (sym, Logic.Symbol canon)) param_binders
      in
      let canonical_def = Logic.substitute rename_pairs body_term in
      let sorts = List.map (fun (_, _, _, _, sort) -> sort) param_binders @ [ out_sort ] in
      let lam_sym = Logic.Symbol.Lambda { sorts; definition = canonical_def } in
      let mentioned_binders =
        match ctx.spec with
        | Some spec ->
            List.rev
              (List.filter
                 (fun (binder_sym, _, _) -> Logic.mentions [ binder_sym ] canonical_def)
                 spec.binders)
        | None -> []
      in
      let lam_val =
        match mentioned_binders with
        | [] ->
            Symbols.declare symbols (Logic.Constant (lam_sym, Encoding.sort_of result_type));
            Logic.Symbol lam_sym
        | binders ->
            Symbols.declare symbols
              (Logic.Function
                 (lam_sym, List.map (fun (_, s, _) -> s) binders, Encoding.sort_of result_type));
            Logic.Apply (lam_sym, List.map (fun (sym, _, _) -> Logic.Symbol sym) binders)
      in
      let def_vc =
        Vc.build_block (fun builder ->
            Vc.emit_notes builder ev.notes;
            List.iter
              (fun fact ->
                if (not (has_fresh_body_symbol fact)) && not (Logic.mentions own_syms fact) then
                  Vc.emit_assume builder fact)
              ev.assumptions;
            let applied =
              Logic.Apply
                ( Logic.Symbol.Apply sorts,
                  lam_val :: List.map (fun (sym, _) -> Logic.Symbol sym) binder_sorts )
            in
            Vc.emit_assume builder
              (Logic.forall ~trigger:[ applied ] (binder_sorts, Logic.equal applied body_term));
            match result_type with
            | Types.Function fn_type ->
                Callbacks.emit_logic_link builder symbols fn_type result_type lam_val
            | _ -> ())
      in
      (lam_val, def_vc)

let lower_assign ~lower_statements vc (ctx : Places.context) (store : Store.t) ~target ~body_index
    ~captures ~is_argument ~origin =
  let env = ctx.runner.env and symbols = ctx.runner.symbols in
  let is_spec = Option.is_some ctx.spec in
  let result_type = Encoding.compute_place_type env ctx.substitution ctx.infos target in
  let eval_captures =
    List.map
      (fun (cap : Mir.capture) ->
        let term = Places.read_place vc ctx store cap.place in
        let ty = Encoding.substitute_type env ctx.substitution cap.type_ in
        (cap.local, ty, term, Store.is_known_valid store ty term))
      captures
  in
  let canonical =
    if body_index < Array.length ctx.lambdas then
      let lambda_body = ctx.lambdas.(body_index) in
      match result_type with
      | Types.Function { uses; inputs; _ }
        when lambda_body.is_functional && uses = Types.no_capabilities
             && List.for_all (fun (mode, _) -> mode <> Language.Mode.Mut) inputs -> (
          try
            let cap_vals = List.map (fun (local, ty, term, _) -> (local, ty, term)) eval_captures in
            let candidate, def_vc =
              build_canonical_lambda ~lower_statements ctx ~lambda_body ~captures:cap_vals
                ~result_type
            in
            if
              (not is_spec) && store.costs.spent <> []
              && (Option.is_some (Store.find_callable store candidate)
                 || List.exists
                      (fun metric ->
                        Option.is_some (Charges.find_lambda_cost ctx.lambda_costs candidate metric))
                      [ Language.Metric.Time; Allocations; Allocated_bytes ])
            then None
            else (
              Vc.emit_block vc def_vc;
              Some candidate)
          with Env.Unsupported _ -> None)
      | _ -> None
    else None
  in
  let lam_term =
    Option.value canonical ~default:(Symbols.fresh symbols "lambda" (Encoding.sort_of result_type))
  in
  let store = Places.write_place vc ctx store target lam_term in
  let store =
    Store.record_callable store lam_term
      (Lambda_body { body = body_index; captures = eval_captures; type_ = result_type })
  in
  if is_spec && Option.is_none canonical then
    generalize_spec_lambda ~lower_statements vc ctx store ~body_index ~captures:eval_captures
      ~lam_ty:result_type ~lam_term
  else if (not is_spec) && not is_argument then
    verify_lambda ~lower_statements vc ctx store ~body_index ~captures:eval_captures
      ~lam_ty:result_type ~lam_term ~cb_opt:None ~lam_origin:origin;
  Places.continue_with store

let verify_callback_arguments ~lower_statements vc (ctx : Places.context) (store : Store.t)
    (callee : Callee.t) (values : Store.passed_arg list) ~arg_origins ~call_origin =
  List.iter
    (fun (arg : Store.passed_arg) ->
      let cb_opt = find_callee_callback callee values arg.position in
      let origin =
        Option.value (Option.join (List.nth_opt arg_origins arg.position)) ~default:call_origin
      in
      match Store.find_callable store arg.term with
      | Some (Lambda_body { body; captures; type_ }) ->
          verify_lambda ~lower_statements vc ctx store ~body_index:body ~captures ~lam_ty:type_
            ~lam_term:arg.term ~cb_opt ~lam_origin:origin
      | _ -> Callbacks.verify_callable_argument vc ctx store ~arg ~cb_opt ~origin)
    values
