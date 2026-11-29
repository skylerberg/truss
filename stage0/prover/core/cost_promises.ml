type promise = {
  counter : Costs.counter;
  clause : Mir.cost;
  written_in : Env.source;
  inherited : bool;
}

let is_plain (env : Env.t) ty =
  Interface.Impls.is_plain env.lookups.interface ~list_bounds:env.bounds ty

let list_promises (env : Env.t) (source : Env.source) locals (costs : Mir.cost list) ~inherited
    ~counts_provider_potential =
  List.filter_map
    (fun (clause : Mir.cost) ->
      match Conditions.decide env ~substitution:Types.no_substitution clause.holds_when with
      | Elsewhere _ -> None
      | Always | In_run _ ->
          Option.map
            (fun resource ->
              let amortized =
                clause.amortized
                || counts_provider_potential
                   && match clause.bound with Order_of _ -> true | _ -> false
              in
              let counter : Costs.counter =
                { resource; counting = Costs.classify_counting clause; amortized }
              in
              { counter; clause; written_in = source; inherited })
            (Costs.find_resource clause ~locals))
    costs

let list_loop_counters (env : Env.t) locals (body : Mir.body) =
  let rec visit acc (block : Mir.block) =
    List.fold_left
      (fun acc (stmt : Mir.statement) ->
        let acc =
          match stmt.kind with
          | While { loop; _ } | For { loop; _ } ->
              List.fold_left
                (fun acc -> function
                  | Mir.Cost clause -> (
                      match
                        ( Conditions.decide env ~substitution:Types.no_substitution clause.holds_when,
                          Costs.find_resource clause ~locals )
                      with
                      | (Always | In_run _), Some resource ->
                          let counter : Costs.counter =
                            {
                              resource;
                              counting = Costs.classify_counting clause;
                              amortized = clause.amortized;
                            }
                          in
                          (counter, clause.holds_when) :: acc
                      | _ -> acc)
                  | Mir.Invariant _ | Decreases _ -> acc)
                acc loop.clauses
          | _ -> acc
        in
        List.fold_left visit acc (Mir.list_nested_blocks stmt))
      acc block.statements
  in
  List.rev (visit [] body.code)

let collect_blocked_holders (runner : Spec.runner) substitution (promises : promise list)
    (body : Mir.body option) =
  let env = runner.env and symbols = runner.symbols in
  let metrics =
    List.filter_map
      (fun (p : promise) ->
        match (p.counter.amortized, p.counter.resource) with true, Metric m -> Some m | _ -> None)
      promises
  in
  match (metrics, body) with
  | [], _ | _, None -> []
  | metrics, Some body ->
      let blocked = ref [] in
      let add_held types =
        let reached =
          List.concat_map (Costs.list_reached_types env)
            (List.filter (Potentials.may_hold_potential env symbols) types)
        in
        if reached <> [] then blocked := Costs.whole_values :: (reached @ !blocked)
      in
      let check_call ~lends (call : Mir.call) result_ty_opt =
        let callee =
          Callee.resolve env substitution call.callee.target ~lends ~uses:call.callee.uses
        in
        let arg_types =
          List.filter_map
            (fun (arg : Mir.argument) ->
              match arg.mode with
              | Mut | Own ->
                  Some
                    (Encoding.substitute_declared_type env substitution
                       (Mir.extract_operand_type arg.value))
              | Read -> None)
            call.arguments
        in
        let blocks =
          match callee.target with
          | Definition def ->
              List.exists
                (fun metric ->
                  let has_mc =
                    metric = Language.Metric.Time && Method_costs.has_method_cost env def
                  in
                  let metric_costs =
                    List.concat_map
                      (fun (c : Contracts.clauses) ->
                        List.filter (fun (cost : Mir.cost) -> cost.resource = Metric metric) c.costs)
                      (Option.fold ~none:[] ~some:Contracts.list_clause_sets def.contract)
                  in
                  has_mc
                  || Option.is_some def.capability_method
                     && List.exists
                          (fun (c : Mir.cost) ->
                            match c.bound with Order_of _ -> true | _ -> false)
                          metric_costs
                  || List.exists (fun (c : Mir.cost) -> c.amortized) metric_costs
                  || (metric_costs = [] && not has_mc))
                metrics
          | Function_value -> (
              match call.callee.target with
              | Indirect operand -> (
                  match
                    Encoding.substitute_type env substitution (Mir.extract_operand_type operand)
                  with
                  | Types.Function fn_ty ->
                      List.exists
                        (fun m -> Costs.list_stated_bounds fn_ty.costs m ~amortized:true <> [])
                        metrics
                  | _ -> false)
              | _ -> false)
          | Intrinsic { operation; _ } ->
              let info = Intrinsic.classify_cost operation in
              List.exists
                (function
                  | Language.Metric.Time -> info.time <> Constant_time
                  | Allocations | Allocated_bytes -> info.allocations <> No_allocations)
                metrics
        in
        if blocks then add_held (Option.to_list result_ty_opt @ arg_types)
      in
      let rec visit (block : Mir.block) =
        List.iter
          (fun (stmt : Mir.statement) ->
            (match stmt.kind with
            | Basic (Call { destination; call }) ->
                let result_ty =
                  Option.map
                    (fun p -> Encoding.compute_declared_place_type env substitution body.locals p)
                    destination
                in
                check_call ~lends:None call result_ty
            | Basic (Lend { part; call }) ->
                let lends =
                  match body.locals.(part).kind with
                  | Lent mode | Source { mode; _ } -> Some mode
                  | Temporary -> Some Read
                in
                check_call ~lends call
                  (Some
                     (Encoding.substitute_declared_type env substitution body.locals.(part).type_))
            | Basic (Assign { value = Copy operand; _ }) when List.mem Language.Metric.Time metrics
              ->
                let declared =
                  Encoding.substitute_declared_type env substitution
                    (Mir.extract_operand_type operand)
                in
                let erased = Types.erase_views declared in
                if
                  (not (is_plain env erased))
                  && Option.is_none (Potentials.find_buffer env symbols erased)
                then add_held [ declared ]
            | Basic
                (Assign
                   {
                     value =
                       Operand
                         ( Use { place = { root = Literal { type_; _ }; projections = [] }; _ }
                         | Take { place = { root = Literal { type_; _ }; projections = [] }; _ } );
                     _;
                   })
              when List.mem Language.Metric.Time metrics ->
                let declared = Encoding.substitute_declared_type env substitution type_ in
                if not (is_plain env (Types.erase_views declared)) then add_held [ declared ]
            | _ -> ());
            List.iter visit (Mir.list_nested_blocks stmt))
          block.statements
      in
      visit body.code;
      List.sort_uniq String.compare !blocked

let formula_mentions_result (formula : Mir.formula) =
  let mentions_result = ref false in
  Mir.iter_formula
    (fun (stmt : Mir.statement) ->
      match stmt.kind with
      | Basic (Assign { value = Specification Result; _ }) -> mentions_result := true
      | _ -> ())
    formula;
  !mentions_result

let check_promise_amounts vc (runner : Spec.runner) ~substitution (start : Store.t)
    (promises : promise list) ~output =
  List.iter
    (fun (promise : promise) ->
      if not promise.inherited then
        let amount_formula =
          match promise.clause.bound with Order_of f | At_most f | Exactly f -> f
        in
        let result =
          if formula_mentions_result amount_formula then
            Option.map
              (fun ty -> Symbols.fresh runner.symbols "result" (Encoding.sort_of ty))
              output
          else None
        in
        let ev =
          Spec.eval
            (Store.to_spec_context runner ~source:promise.written_in ~substitution ?result
               ~holds_when:promise.clause.holds_when start)
            amount_formula
        in
        Vc.emit_evaluated vc ev)
    promises

let check_promise ?cited vc (runner : Spec.runner) ~substitution (store : Store.t)
    (promise : promise) ~(at : Store.t) ~result ~final_result ~location =
  let holds_when = promise.clause.holds_when in
  match Conditions.decide runner.env ~substitution holds_when with
  | Elsewhere _ -> ()
  | Always | In_run _ ->
      let spent = Store.lookup_spent at promise.counter in
      let amount_formula =
        match promise.clause.bound with Order_of f | At_most f | Exactly f -> f
      in
      let ev =
        Spec.eval
          (Store.to_spec_context runner ~source:promise.written_in ~substitution ?result
             ?final_result ~holds_when store)
          amount_formula
      in
      Vc.emit_evaluated vc ev;
      let amount = ev.term in
      let goal =
        match promise.counter.counting with
        | Units -> Logic.less_equal spent (Costs.bound amount)
        | Exactly -> Logic.equal spent amount
        | At_most -> Logic.less_equal spent amount
      in
      let counting : Catalog.Prover.counting =
        match promise.counter.counting with Units | At_most -> Upper_bound | Exactly -> Exact
      and clause = Env.quote promise.written_in promise.clause.origin in
      let obligation : Catalog.Prover.obligation =
        Cost_promise
          {
            unstated = [];
            promise =
              (if promise.inherited then
                 Inherited_promise
                   { counting; promiser = Contracts.find_promiser promise.written_in; clause }
               else Own_promise { counting; clause });
          }
      in
      Vc.emit_assert vc
        (Vc.make_check ?cited ~holds_when ~cost_comparison:(spent, amount) location obligation goal)
