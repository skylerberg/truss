let rec lower_statements vc (ctx : Places.context) (store : Store.t) (stmts : Mir.statement list) :
    Places.outcome =
  match stmts with
  | [] -> Places.continue_with store
  | stmt :: rest -> (
      let stmt_vc, out = Vc.build (fun builder -> lower_statement builder ctx store stmt) in
      Vc.emit_block vc stmt_vc;
      match out.fallthrough with
      | None -> out
      | Some next_store ->
          let guard = Vc.top_guards stmt_vc in
          let rest_out = lower_statements vc ctx next_store rest in
          {
            fallthrough = rest_out.fallthrough;
            exits = Places.append_exits out.exits (Places.guard_exits guard rest_out.exits);
          })

and lower_block vc (ctx : Places.context) (store : Store.t) (block : Mir.block) :
    Places.block_outcome =
  let out = lower_statements vc ctx store block.statements in
  let value =
    Option.map
      (fun next_store ->
        let term =
          match block.value with
          | Some op ->
              let term = Places.read_operand vc ctx next_store op in
              (if Option.is_none ctx.spec then
                 let ty =
                   Encoding.substitute_type ctx.runner.env ctx.substitution
                     (Mir.extract_operand_type op)
                 in
                 Callbacks.check_escaping_callback vc ctx next_store ~term ~fn_ty:ty);
              term
          | None -> Logic.Apply (Logic.Symbol.Unit, [])
        in
        (next_store, term))
      out.fallthrough
  in
  { value; exits = out.exits }

and merge_two_arms vc (ctx : Places.context) ~condition (then_vc, (then_out : Places.block_outcome))
    (else_vc, (else_out : Places.block_outcome)) : Places.block_outcome =
  let not_cond = Logic.not_ condition in
  let emit_dead guard body =
    Vc.emit_scope vc (fun inner ->
        Vc.emit_guard inner guard;
        Vc.emit_block inner body)
  in
  let exits =
    Places.append_exits
      (Places.guard_exits condition then_out.exits)
      (Places.guard_exits not_cond else_out.exits)
  in
  let emit_one_sided live_guard live_vc dead_guard dead_vc (dead_out : Places.block_outcome) =
    if not (Places.has_exits dead_out.exits) then (
      emit_dead dead_guard dead_vc;
      Vc.emit_guard vc live_guard;
      Vc.emit_block vc live_vc)
    else (
      Vc.emit_branch vc
        [ { guard = condition; body = then_vc }; { guard = not_cond; body = else_vc } ];
      Vc.emit_guard vc (Logic.( &&& ) live_guard (Vc.top_guards live_vc)))
  in
  let value =
    match (then_out.value, else_out.value) with
    | Some (left_store, left_val), Some (right_store, right_val) ->
        Vc.emit_branch vc
          [ { guard = condition; body = then_vc }; { guard = not_cond; body = else_vc } ];
        let then_guard = Vc.top_guards then_vc and else_guard = Vc.top_guards else_vc in
        (if then_guard <> Logic.Boolean true || else_guard <> Logic.Boolean true then
           let merged_guard =
             Logic.disjunction
               [ Logic.( &&& ) condition then_guard; Logic.( &&& ) not_cond else_guard ]
           in
           if Option.is_none ctx.spec && ctx.bound_vars = [] then (
             let guard_sym = Symbols.fresh ctx.runner.symbols "fallthrough" Logic.Bool in
             Vc.emit_assume vc (Logic.equal guard_sym merged_guard);
             Vc.emit_guard vc guard_sym)
           else Vc.emit_guard vc merged_guard);
        let merged_store =
          if Option.is_none ctx.spec && ctx.bound_vars = [] then
            Store.merge ~vc ~symbols:ctx.runner.symbols ~condition left_store right_store
          else Store.merge ~condition left_store right_store
        in
        Some
          ( merged_store,
            if left_val = right_val then left_val else Logic.ite condition left_val right_val )
    | Some (left_store, left_val), None ->
        emit_one_sided condition then_vc not_cond else_vc else_out;
        Some (left_store, left_val)
    | None, Some (right_store, right_val) ->
        emit_one_sided not_cond else_vc condition then_vc then_out;
        Some (right_store, right_val)
    | None, None ->
        Vc.emit_branch vc
          [ { guard = condition; body = then_vc }; { guard = not_cond; body = else_vc } ];
        None
  in
  { value; exits }

and lower_choice vc (ctx : Places.context) (store : Store.t) (choice : Mir.choice) :
    Places.block_outcome =
  let bind_block vc ctx current_store block next =
    let block_vc, out = Vc.build (fun builder -> lower_block builder ctx current_store block) in
    Vc.emit_block vc block_vc;
    match out.value with
    | None -> { Places.empty_block_outcome with exits = out.exits }
    | Some (after, term) ->
        let guard = Vc.top_guards block_vc in
        let next_out : Places.block_outcome = next after term in
        {
          Places.value = next_out.value;
          exits = Places.append_exits out.exits (Places.guard_exits guard next_out.exits);
        }
  in
  match choice with
  | Conditional { condition; then_; else_ } ->
      bind_block vc ctx store condition (fun after_cond cond_term ->
          let then_arm = Vc.build (fun builder -> lower_block builder ctx after_cond then_)
          and else_arm = Vc.build (fun builder -> lower_block builder ctx after_cond else_) in
          merge_two_arms vc ctx ~condition:cond_term then_arm else_arm)
  | Connective { connective; left; right } ->
      bind_block vc ctx store left (fun after_left left_term ->
          let short_arm =
            ( [],
              {
                Places.empty_block_outcome with
                value = Some (after_left, Logic.Boolean (connective <> And));
              } )
          in
          let right_vc, right_out =
            Vc.build (fun builder -> lower_block builder ctx after_left right)
          in
          let merged =
            match connective with
            | And | Implies ->
                merge_two_arms vc ctx ~condition:left_term (right_vc, right_out) short_arm
            | Or -> merge_two_arms vc ctx ~condition:left_term short_arm (right_vc, right_out)
          in
          let value =
            match (merged.value, right_out.value) with
            | Some (after_store, _), Some (_, right_term) ->
                let combined =
                  match connective with
                  | And -> Logic.( &&& ) left_term right_term
                  | Or -> Logic.( ||| ) left_term right_term
                  | Implies -> Logic.( ==> ) left_term right_term
                in
                Some (after_store, combined)
            | other, _ -> other
          in
          { merged with value })
  | Cases cases ->
      let rec lower_cases vc ctx current_store = function
        | [] ->
            Vc.emit_assume vc (Logic.Boolean false);
            Places.empty_block_outcome
        | [ { Mir.tests; guard = None; value } ] ->
            bind_block vc ctx current_store tests (fun after_test test_term ->
                Vc.emit_assume vc test_term;
                let out = lower_block vc ctx after_test value in
                { out with exits = Places.guard_exits test_term out.exits })
        | { Mir.tests; guard; value } :: rest ->
            bind_block vc ctx current_store tests (fun after_test test_term ->
                let matched_arm =
                  Vc.build (fun builder ->
                      match guard with
                      | None -> lower_block builder ctx after_test value
                      | Some guard_block ->
                          bind_block builder ctx after_test guard_block
                            (fun after_guard guard_term ->
                              let val_arm =
                                Vc.build (fun vb -> lower_block vb ctx after_guard value)
                              and fall_arm =
                                Vc.build (fun fb -> lower_cases fb ctx after_guard rest)
                              in
                              merge_two_arms builder ctx ~condition:guard_term val_arm fall_arm))
                and unmatched_arm =
                  Vc.build (fun builder -> lower_cases builder ctx after_test rest)
                in
                merge_two_arms vc ctx ~condition:test_term matched_arm unmatched_arm)
      in
      lower_cases vc ctx store cases

and prepare_call vc (ctx : Places.context) (store : Store.t) ~lends (call : Mir.call) =
  let env = ctx.runner.env and is_spec = Option.is_some ctx.spec in
  let callee =
    Callee.resolve env ctx.substitution call.callee.target ~lends ~uses:call.callee.uses
  in
  let is_recursive =
    match callee.target with
    | Callee.Definition def -> Env.is_in_recursion_group env def.path
    | Function_value | Intrinsic _ -> false
  in
  let store, passed_args =
    List.fold_left
      (fun (current_store, acc) (position, (arg : Mir.argument)) ->
        let current_store, term =
          if is_spec then (current_store, Places.read_operand vc ctx current_store arg.value)
          else Places.read_operand_recording vc ctx current_store arg.value
        in
        let declared_type =
          Encoding.substitute_declared_type env ctx.substitution
            (Mir.extract_operand_type arg.value)
        in
        let type_ = Types.erase_views declared_type in
        let place =
          match arg.value with
          | Borrow { place; _ } | Use { place; _ } | Take { place; _ } -> Some place
          | Immediate _ -> None
        in
        ( current_store,
          { Store.position; mode = arg.mode; place; type_; declared_type; term } :: acc ))
      (store, [])
      (List.mapi (fun i arg -> (i, arg)) call.arguments)
  in
  let arg_origins =
    List.map (fun (arg : Mir.argument) -> Places.find_operand_origin arg.value) call.arguments
  in
  (store, callee, is_recursive, List.rev passed_args, arg_origins)

and check_pre_call vc (ctx : Places.context) (store : Store.t) ~origin callee passed_args
    arg_origins =
  Option.iter
    (fun term ->
      let entries =
        List.map (fun (arg : Store.passed_arg) -> (arg.position, arg.term)) passed_args
      in
      Vc.emit_block vc (Termination.check_call term ~origin callee entries))
    ctx.termination;
  Lambdas.verify_callback_arguments ~lower_statements vc ctx store callee passed_args ~arg_origins
    ~call_origin:origin

and bind_or_write vc ctx ~is_spec store target ty term =
  match (target, is_spec) with
  | { Mir.root = Local local; projections = [] }, true ->
      Store.bind store (Locals.make_key ctx.Places.infos local) ty term
  | _ -> Places.write_place vc ctx store target term

and lower_statement vc (ctx : Places.context) (store : Store.t) (statement : Mir.statement) :
    Places.outcome =
  let env = ctx.runner.env in
  let is_spec = Option.is_some ctx.spec in
  let is_in_axiom = match ctx.spec with Some spec -> spec.in_axiom | None -> false in
  let location = Env.locate env ctx.source statement.origin in
  match statement.kind with
  | Basic
      (Assign
         {
           target = { root = Local target_local; projections = [] };
           value = Specification (Quantified { quantifier; range; parameter; matches; body });
         }) ->
      Spec_lower.lower_quantified_assign ~lower_block vc ctx store ~target_local ~quantifier ~range
        ~parameter ~matches ~body
  | Basic
      (Assign
         {
           target = { root = Local local; projections = [] };
           value = Operand (Borrow { place; mode = Mut; _ });
         })
    when not is_spec ->
      let store = Places.record_place_accesses vc ctx store place in
      let key = Locals.make_key ctx.infos local in
      let ty = Encoding.substitute_type env ctx.substitution ctx.infos.(local).type_ in
      Places.continue_with
        {
          store with
          aliases = Locals.add key [ (Logic.Boolean true, place) ] store.aliases;
          types = Locals.add key ty store.types;
        }
  | Basic (Assign { target; value = Lambda { body = body_index; captures; is_argument } }) ->
      Lambdas.lower_assign ~lower_statements vc ctx store ~target ~body_index ~captures ~is_argument
        ~origin:statement.origin
  | Basic (Assign { target; value = Function_value { path; instantiation; is_argument } as rvalue })
    ->
      Callbacks.lower_function_value_assign vc ctx store ~target ~path ~instantiation ~is_argument
        ~rvalue ~origin:statement.origin
  | Basic (Assign { target; value }) ->
      let result_type = Encoding.compute_place_type env ctx.substitution ctx.infos target in
      let store, term = Rvalues.lower vc ctx store value ~origin:statement.origin ~result_type in
      let is_temp_target =
        match (target, value) with
        | { root = Local local; projections = [] }, (Operand _ | Convert { conversion = Widen; _ })
          -> (
            match ctx.infos.(local).kind with Temporary | Lent _ -> true | Source _ -> false)
        | _ -> false
      in
      if (not is_spec) && not is_temp_target then
        Callbacks.check_escaping_callback vc ctx store ~term ~fn_ty:result_type;
      Places.continue_with (bind_or_write vc ctx ~is_spec store target result_type term)
  | Basic (Call { destination; call }) ->
      let store, callee, is_recursive, passed_args, arg_origins =
        prepare_call vc ctx store ~lends:None call
      in
      let declared_result_type =
        match destination with
        | Some place -> Encoding.compute_declared_place_type env ctx.substitution ctx.infos place
        | None -> Types.unit
      in
      let result_type = Types.erase_views declared_result_type in
      if is_spec then
        Option.iter
          (fun check_call ->
            let args =
              List.map
                (fun (arg : Store.passed_arg) -> (arg.position, arg.type_, arg.term))
                passed_args
            in
            Vc.emit_asserts vc (check_call ~origin:statement.origin callee args))
          ctx.runner.check_spec_call
      else check_pre_call vc ctx store ~origin:statement.origin callee passed_args arg_origins;
      let store, result =
        match call.callee.target with
        | Indirect callee_op ->
            let callee_term = Places.read_operand vc ctx store callee_op in
            let fn_ty =
              Encoding.substitute_type env ctx.substitution (Mir.extract_operand_type callee_op)
            in
            Callbacks.apply_indirect vc ctx store ~callee_term ~fn_ty ~values:passed_args
              ~origin:statement.origin ~result_type ~declared_result_type
        | _ ->
            Calls.apply vc ctx ~is_recursive ~arg_origins store ~origin:statement.origin
              ~result_type ~declared_result_type callee passed_args
      in
      let store =
        if (not is_spec) && ctx.provided_mut <> [] && callee.uses <> Types.no_capabilities then
          Forks.havoc_provided_mut vc ctx store
        else store
      in
      let store =
        match destination with
        | Some place -> bind_or_write vc ctx ~is_spec store place result_type result
        | None -> store
      in
      Places.continue_with store
  | Basic (Lend { part; call }) ->
      let mode =
        match ctx.infos.(part).kind with
        | Lent mode | Source { mode; _ } -> mode
        | Temporary -> Read
      in
      let store, callee, is_recursive, passed_args, arg_origins =
        prepare_call vc ctx store ~lends:(Some mode) call
      in
      if not is_spec then
        check_pre_call vc ctx store ~origin:statement.origin callee passed_args arg_origins;
      let declared_part_type =
        Encoding.substitute_declared_type env ctx.substitution ctx.infos.(part).type_
      in
      let part_type = Types.erase_views declared_part_type in
      let part_key = Locals.make_key ctx.infos part in
      let store, lent_term =
        if is_spec then
          Calls.apply vc ctx ~is_recursive store ~origin:statement.origin ~result_type:part_type
            ~declared_result_type:declared_part_type callee passed_args
        else
          Lends.apply_lend vc ctx ~is_recursive store ~origin:statement.origin ~part_key ~part_type
            ~declared_part_type ~mode callee passed_args
      in
      Places.continue_with (Store.bind store part_key part_type lent_term)
  | Basic (Loan_start _ | Loan_end _) -> Places.continue_with store
  | Basic (Dead locals) when not is_spec ->
      Places.continue_with (Lends.lower_dead_locals vc ctx store locals)
  | Basic (Live _ | Dead _ | Echo _) -> Places.continue_with store
  | Basic (Assert operand) ->
      let cond = Places.read_operand vc ctx store operand in
      if not is_in_axiom then
        if Spec_lower.is_test env || ((not is_spec) && Capabilities.allows_panic env) then
          Vc.emit_assume vc cond
        else
          Vc.emit_assert vc
            (Capabilities.make_panic_check location
               (Assertion_may_fail { clause = Env.quote ctx.source statement.origin })
               cond);
      Places.continue_with store
  | Basic (Ghost_assert { condition; by_bit_vector }) ->
      Spec_lower.lower_ghost_assert vc ctx store ~location ~condition ~by_bit_vector
  | Basic (Proof mir) when match ctx.spec with Some spec -> not spec.in_axiom | None -> true ->
      Spec_lower.lower_proof ~lower_statements vc ctx store mir
  | Basic (Evaluated_assert code) ->
      Spec_lower.lower_evaluated_assert ~lower_statements vc ctx store ~location
        ~origin:statement.origin code
  | Basic (Proof _) -> Places.continue_with store
  | Choose { target; choice } -> (
      let target_ty = Encoding.compute_place_type env ctx.substitution ctx.infos target in
      let choice_out =
        lower_choice vc (Spec_lower.with_spec_sort ctx (Encoding.sort_of target_ty)) store choice
      in
      match choice_out.value with
      | None ->
          if is_spec then Env.raise_unsupported Whole_definition Nonreturning_specification_call
          else { Places.terminated with exits = choice_out.exits }
      | Some (next_store, term) ->
          let next_store = bind_or_write vc ctx ~is_spec next_store target target_ty term in
          { fallthrough = Some next_store; exits = choice_out.exits })
  | Assert_by_bit_vector { names; condition; code; _ } when not is_spec ->
      Spec_lower.lower_assert_by_bit_vector ~lower_block vc ctx store ~location
        ~origin:statement.origin ~names ~condition ~code
  | For
      {
        loop = { quantified = Some { quantifier; decides }; _ };
        iteration = Range { start; stop; inclusive };
        part;
        elements;
        bindings;
        body;
        _;
      }
    when is_spec ->
      Spec_lower.lower_spec_for_quantifier ~lower_statements ~lower_block vc ctx store ~quantifier
        ~decides ~start ~stop ~inclusive ~part ~elements ~bindings ~body
  | While { loop; condition; body; failed; compared } when not is_spec ->
      Loops.lower_while ~lower_statements ~lower_block vc ctx store ~loop ~condition ~body ~failed
        ~compared
  | For { loop; iteration; part; elements; bindings; body; exits } when not is_spec -> (
      let out_vc, out =
        Vc.build (fun builder ->
            For_loops.lower_for ~lower_statements ~lower_block builder ctx store ~loop ~iteration
              ~part ~elements ~bindings ~body)
      in
      Vc.emit_block vc out_vc;
      match (out.fallthrough, exits) with
      | Some next, Some (winner, resume_exits) ->
          let guard = Vc.top_guards out_vc in
          let res = Forks.lower_resume ~lower_statements vc ctx next ~winner ~exits:resume_exits in
          { res with exits = Places.append_exits out.exits (Places.guard_exits guard res.exits) }
      | _ -> out)
  | Fork { concurrent; branches; exits; _ } when not is_spec ->
      Forks.lower_fork ~lower_statements vc ctx store ~concurrent ~branches ~exits
  | Provide { target; provided; body; _ } when not is_spec ->
      Forks.lower_provide ~lower_block vc ctx store ~target ~provided ~body
  | Yield { mode; part } when not is_spec ->
      let value = Lends.eval_yielded vc ctx store part in
      {
        Places.terminated with
        exits =
          {
            Places.empty_exits with
            yields =
              [
                {
                  edge = { path = []; store };
                  mode;
                  value;
                  yielded = part;
                  origin = statement.origin;
                };
              ];
          };
      }
  | Jump (Return returned) ->
      let value =
        match returned with
        | Some op ->
            let term = Places.read_operand vc ctx store op in
            (if not is_spec then
               let ty =
                 Encoding.substitute_type env ctx.substitution (Mir.extract_operand_type op)
               in
               Callbacks.check_escaping_callback vc ctx store ~term ~fn_ty:ty);
            Some term
        | None -> Some (Logic.Apply (Logic.Symbol.Unit, []))
      in
      let popped, store = Store.pop_all_lends store in
      let store = if is_spec then store else Lends.finish_lends vc ctx store popped in
      {
        Places.terminated with
        exits =
          {
            Places.empty_exits with
            returns = [ { edge = { path = []; store }; value; origin = statement.origin } ];
          };
      }
  | Jump Break when not is_spec ->
      {
        Places.terminated with
        exits = { Places.empty_exits with breaks = [ { path = []; store } ] };
      }
  | Jump Continue when not is_spec ->
      {
        Places.terminated with
        exits = { Places.empty_exits with continues = [ { path = []; store } ] };
      }
  | Jump (Cancel { winner; number; returned; _ }) when not is_spec ->
      Forks.lower_cancel vc ctx store ~winner ~number ~returned
  | Jump Unreachable ->
      Vc.emit_assume vc (Logic.Boolean false);
      Places.terminated
  | Jump Written_unreachable ->
      if not is_in_axiom then
        Vc.emit_assert vc
          (Vc.make_check ~assumed:[ Logic.Boolean false ] location Unreachable_reached
             (Logic.Boolean false));
      Places.terminated
  | Jump Todo ->
      Vc.emit_note vc (Hole (ctx.source.key, Obligation.Node statement.origin));
      Places.terminated
  | _ -> Env.raise_unsupported Whole_definition Nonreturning_specification_call

let eval_spec ~in_axiom (spec_ctx : Spec.context) (formula : Mir.formula) : Vc.evaluated =
  let env = spec_ctx.runner.env in
  let expected_sort =
    Encoding.sort_of (Encoding.substitute_type env spec_ctx.substitution formula.type_)
  in
  let store : Store.t =
    {
      Store.empty with
      locals = spec_ctx.locals;
      types = spec_ctx.types;
      old_locals = spec_ctx.old_locals;
      visited = spec_ctx.visited;
    }
  in
  let spec_runner = Capabilities.enter_pure spec_ctx.runner in
  let ctx =
    Places.make_context spec_runner ~is_ghost:true
      ~spec:
        {
          in_axiom;
          result = spec_ctx.result;
          final_result = spec_ctx.final_result;
          binders = spec_ctx.binders;
          holds_when = spec_ctx.holds_when;
          evaluating_requires = spec_ctx.evaluating_requires;
          limiting = spec_ctx.limiting;
          expected_sort;
        }
      ~lambdas:(if Array.length formula.lambdas > 0 then formula.lambdas else spec_ctx.lambdas)
      ~source:spec_ctx.source ~substitution:spec_ctx.substitution ~infos:formula.locals
  in
  let binder_sorts = List.map (fun (sym, sort, _) -> (sym, sort)) spec_ctx.binders in
  let vc, out =
    Symbols.with_binders spec_ctx.runner.symbols binder_sorts (fun () ->
        Vc.build (fun builder -> lower_block builder ctx store formula.value))
  in
  let term =
    match (out.value, Places.merge_return_values out.exits.returns) with
    | Some (_, term), _ | None, Some term -> term
    | None, None ->
        if expected_sort = Logic.Bool && Vc.has_hole vc then Logic.Boolean true
        else
          Symbols.with_binders spec_ctx.runner.symbols binder_sorts (fun () ->
              Symbols.fresh spec_ctx.runner.symbols "spec.none" expected_sort)
  in
  Vc.flatten_to_evaluated vc term

let make_runner ?induction_bound ?find_induction_premise ?check_spec_call env symbols : Spec.runner
    =
  { env; symbols; eval_spec; induction_bound; find_induction_premise; check_spec_call }

let lower_body vc (runner : Spec.runner) ~lambda_costs ~source ~substitution ~is_ghost
    ?(lambdas = [||]) ?charges ~termination (store : Store.t) (body : Mir.body) : Places.outcome =
  let ctx =
    Places.make_context runner ~lambda_costs ~is_ghost ~lambdas ?charges ?termination ~source
      ~substitution ~infos:body.locals
  in
  let body_vc, out =
    Vc.build (fun builder -> lower_statements builder ctx store body.code.statements)
  in
  Vc.emit_block vc (Vc.isolate_guards body_vc);
  out
