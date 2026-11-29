type call_kind =
  | Contract_call of {
      source : Env.source;
      origin : Core.origin;
      definition : Callee.definition;
      contract : Contracts.contract;
      changed : (int * Logic.term) list;
      result : Logic.term;
      result_type : Types.ty;
      final : Logic.term option;
      is_recursive : bool;
      eval_clause : Contracts.clauses -> Mir.formula -> Logic.term;
    }
  | Without_contract

let plain_charge amount : Costs.charge = { amount; counted = No_potential }

let unknown_charge vc symbols counter =
  Costs.make_counted_charge counter (Charges.declare_unknown_amount vc symbols counter)

let bound_amount vc symbols (counter : Costs.counter) bound =
  if counter.counting = Exactly then Charges.declare_bounded_amount vc symbols bound else bound

let rec list_providers = function
  | [] -> []
  | block :: outer ->
      List.map
        (fun provider -> (provider, outer))
        (List.concat_map (fun (provided : Mir.provided) -> provided.provides) block)
      @ list_providers outer

let compute_capability_amount vc (env : Env.t) (store : Store.t) ~symbols ~uses capability counter
    ~direct =
  let rec reach enclosing cap_set =
    let providers = list_providers enclosing in
    let find_provider used =
      List.find_opt
        (fun ((provided : Core.provided), _) -> Path.equal provided.capability used)
        providers
    in
    let reach_through ((provided : Core.provided), outer) =
      match Interface.Definition.find_impl_interface env.lookups.interface provided.impl with
      | Some impl ->
          if reach outer (Types.substitute_capabilities provided.arguments impl.impl_uses) = 0 then
            0
          else 2
      | None -> Env.raise_bug "the provided `%s` has no interface" (Path.show provided.impl)
    in
    List.fold_left
      (fun acc used ->
        max acc
          (match Types.find_base used with
          | Types.Built_in _ -> if used = Types.make_capability capability then 1 else 0
          | Types.Capability path -> (
              match find_provider path with
              | Some provider -> reach_through provider
              | None -> if Path.equal path capability then 1 else 0)
          | Capability_parameter _ | Capability_projection _ | Capability_variable _ ->
              List.fold_left
                (fun best provider -> max best (reach_through provider))
                (if Option.is_some (find_provider capability) then 0 else 1)
                providers
          | Capability_error _ | Capability_unless _ | Capability_unless_values _ -> 0))
      0 (Types.list_capabilities cap_set)
  in
  match reach store.provided_blocks uses with
  | 0 -> Costs.zero
  | 1 -> direct ()
  | _ -> Charges.declare_unknown_amount vc symbols counter

let find_matching_cost_clauses clauses (values : Store.passed_arg list) (counter : Costs.counter) =
  List.find_map
    (fun (clause_set : Contracts.clauses) ->
      let clause_locals =
        List.fold_left
          (fun map (index, (param : Mir.parameter)) ->
            match List.find_opt (fun (arg : Store.passed_arg) -> arg.position = index) values with
            | Some arg -> Locals.add (Locals.Core_local param.local) arg.term map
            | None -> map)
          Locals.empty
          (List.mapi (fun index param -> (index, param)) clause_set.parameters)
      in
      match
        List.filter_map
          (fun cost ->
            if Costs.is_same_resource cost ~locals:clause_locals counter then Some (clause_set, cost)
            else None)
          clause_set.costs
      with
      | [] -> None
      | matched ->
          let amort, plain =
            List.partition (fun (_, (cost : Mir.cost)) -> cost.amortized) matched
          in
          Some (if counter.amortized then amort @ plain else plain @ amort))
    clauses

let eval_cost_bound vc symbols ~eval_clause ~counts_provider_potential ~is_rec_call
    (counter : Costs.counter) (clause_set, (cost : Mir.cost)) : Costs.charge =
  let exact_target =
    match (cost.resource, counter.resource) with
    | Calls (Capability _), Calls (Capability_method _) -> false
    | _ -> true
  in
  let counts_pot =
    cost.amortized
    || (counts_provider_potential && match cost.bound with Order_of _ -> true | _ -> false)
  in
  let raw =
    match cost.bound with Order_of f | At_most f | Exactly f -> eval_clause clause_set f
  in
  let amount =
    match (cost.bound, counter.counting) with
    | Order_of _, Units when is_rec_call ->
        let hyp = Logic.at_least_zero (Costs.bound raw) in
        if counter.resource = Metric Time then Logic.add hyp (Logic.int 1) else hyp
    | Order_of _, Units ->
        let units =
          Costs.units (if counts_pot <> counter.amortized then raw else Costs.reduce_constants raw)
        in
        if exact_target then units else Charges.declare_bounded_amount vc symbols units
    | (At_most _ | Exactly _), Units -> Logic.at_least_zero raw
    | At_most _, (At_most | Exactly) -> Charges.declare_bounded_amount vc symbols raw
    | Exactly _, (At_most | Exactly) ->
        if exact_target then raw else Charges.declare_bounded_amount vc symbols raw
    | Order_of _, (At_most | Exactly) -> Charges.declare_unknown_amount vc symbols counter
  in
  { amount; counted = (if counts_pot then Potential_change else No_potential) }

let compute_callee_amount vc ?method_cost ?capability_method ?(is_recursive = false) ?(clauses = [])
    ?(eval_clause = fun _ _ -> Costs.zero) ?(counts_provider_potential = false) tracker
    (after : Store.t) ~uses ~(values : Store.passed_arg list) (counter : Costs.counter) =
  let runner = Charges.runner tracker in
  let symbols = runner.symbols in
  let counted amount = Costs.make_counted_charge counter amount in
  let unknown () = Charges.declare_unknown_amount vc symbols counter in
  match (capability_method, counter.resource) with
  | Some (capability, name), Calls (Capability counted_cap | Capability_method (counted_cap, _)) ->
      counted
        (compute_capability_amount vc runner.env after ~symbols ~uses counted_cap counter
           ~direct:(fun () ->
             match counter.resource with
             | _ when not (Path.equal counted_cap capability) -> unknown ()
             | Calls (Capability_method (_, method_name)) when method_name <> name -> Costs.zero
             | _ -> Logic.int 1))
  | Some _, Calls (Through _) -> counted Costs.zero
  | _ -> (
      if is_recursive && counter.counting = Units then Charges.note_recursive_cost_assumed tracker;
      let is_rec_call =
        is_recursive && counter.counting = Units && Charges.is_bounded_counter tracker counter
      in
      let eval_bound =
        eval_cost_bound vc symbols ~eval_clause ~counts_provider_potential ~is_rec_call counter
      in
      if
        counter.counting = Units && (not is_rec_call)
        && Charges.passes_recursive_lambda tracker values
      then counted (unknown ())
      else
        match counter.resource with
        | Calls (Capability cap | Capability_method (cap, _)) ->
            counted
              (compute_capability_amount vc runner.env after ~symbols ~uses cap counter
                 ~direct:(fun () ->
                   match find_matching_cost_clauses clauses values counter with
                   | Some (first :: _) -> (eval_bound first).amount
                   | Some [] | None -> unknown ()))
        | Calls (Through term) -> (
            let reaches =
              Logic.disjunction
                (List.filter_map
                   (fun (arg : Store.passed_arg) ->
                     if Charges.lambda_captures_target tracker arg.term term then
                       Some (Logic.Boolean true)
                     else
                       match Charges.make_may_be_target tracker after arg.term arg.type_ term with
                       | Logic.Boolean false -> None
                       | cond -> Some cond)
                   values)
            in
            match reaches with
            | Logic.Boolean false -> counted Costs.zero
            | reaches ->
                let receiving = List.filter (fun (arg : Store.passed_arg) -> arg.term = term) values
                and captured =
                  List.exists
                    (fun (arg : Store.passed_arg) ->
                      Charges.lambda_captures_target tracker arg.term term)
                    values
                in
                counted
                  (match find_matching_cost_clauses clauses values counter with
                  | Some matched
                    when (not captured) && receiving <> []
                         && List.length matched >= List.length receiving ->
                      List.fold_left
                        (fun acc entry -> Logic.add acc (eval_bound entry).amount)
                        Costs.zero matched
                  | _ -> Costs.make_conditional_amount reaches (unknown ())))
        | Metric _ -> (
            match find_matching_cost_clauses clauses values counter with
            | Some (first :: _) -> eval_bound first
            | Some [] | None -> (
                match (method_cost, counter.resource, counter.counting) with
                | Some mc, Metric Time, Units ->
                    {
                      amount = Logic.add (mc Language.Metric.Time) (Logic.int 1);
                      counted = Potential_growth;
                    }
                | Some mc, Metric ((Allocations | Allocated_bytes) as metric), _ ->
                    plain_charge (bound_amount vc symbols counter (mc metric))
                | _ -> unknown_charge vc symbols counter)))

let to_pot_args (values : Store.passed_arg list) =
  List.map
    (fun (arg : Store.passed_arg) -> (arg.position, arg.mode, arg.declared_type, arg.term))
    values

let spend_call vc tracker (store : Store.t) (callee : Callee.t) (values : Store.passed_arg list)
    (kind : call_kind) =
  let runner = Charges.runner tracker in
  let env = runner.env and symbols = runner.symbols in
  let method_cost_of (def : Callee.definition) =
    if Method_costs.has_method_cost env def then
      Some (fun metric -> Method_costs.compute_method_cost metric callee)
    else None
  in
  match kind with
  | Without_contract ->
      let method_cost, capability_method =
        match callee.target with
        | Definition def -> (method_cost_of def, def.capability_method)
        | Function_value | Intrinsic _ -> (None, None)
      in
      Charges.spend_operation vc tracker ~after:store ~potential_change:None
        (compute_callee_amount vc ?method_cost ?capability_method tracker store ~uses:callee.uses
           ~values)
  | Contract_call
      {
        source;
        origin;
        definition;
        contract;
        changed;
        result;
        result_type;
        final;
        is_recursive;
        eval_clause;
      } ->
      let clauses = Contracts.list_clause_sets contract
      and counts_provider_potential = Option.is_some definition.capability_method in
      let potential_change () =
        let args_change =
          Potentials.compute_arguments_potential_change env symbols (to_pot_args values) ~changed
        and output_pot =
          match (contract.result_kind, final) with
          | `Lends, Some final_val ->
              Logic.subtract
                (Potentials.compute_potential env symbols result_type result)
                (Potentials.compute_potential env symbols result_type final_val)
          | `Lends, None -> Costs.zero
          | `Returns, _ -> Potentials.compute_potential env symbols result_type result
        in
        Logic.add args_change output_pot
      in
      Charges.spend_operation vc tracker ~after:store
        ~note:(fun counter amount ->
          let has_clause predicate =
            match counter.resource with
            | Metric metric ->
                List.exists
                  (fun (cs : Contracts.clauses) ->
                    List.exists
                      (fun (cost : Mir.cost) -> cost.resource = Metric metric && predicate cost)
                      cs.costs)
                  clauses
            | Calls _ -> true
          in
          Charges.record_call_amount tracker
            {
              call = Env.quote source origin;
              callee = definition.path;
              states_cost = has_clause (fun _ -> true);
              counts_potential =
                (match counter.resource with
                | Calls _ -> false
                | Metric _ ->
                    has_clause (fun cost ->
                        cost.amortized
                        || counts_provider_potential
                           && match cost.bound with Order_of _ -> true | _ -> false));
              counter;
              amount;
            })
        ~potential_change:(Some potential_change)
        (compute_callee_amount vc ?method_cost:(method_cost_of definition)
           ?capability_method:definition.capability_method ~is_recursive ~clauses ~eval_clause
           ~counts_provider_potential tracker store ~uses:callee.uses ~values)

let spend_indirect_call vc tracker (after : Store.t) ~location (function_type : Types.function_type)
    callee_term (values : Store.passed_arg list) ~changed ~result_type ~result =
  let runner = Charges.runner tracker in
  let env = runner.env and symbols = runner.symbols in
  Charges.spend_operation vc tracker ~after
    ~potential_change:
      (Some
         (fun () ->
           Potentials.compute_call_potential_change env symbols (to_pot_args values) ~changed
             ~result_type ~result))
    (fun counter ->
      match counter.resource with
      | _ when counter.counting = Units && Charges.passes_recursive_lambda tracker values ->
          unknown_charge vc symbols counter
      | Metric metric -> (
          let make_cost () =
            Method_costs.make_callback_cost metric (Types.Function function_type) callee_term
          in
          match
            ( counter.amortized,
              Costs.list_stated_bounds function_type.costs metric ~amortized:true,
              counter.counting )
          with
          | true, Order_of :: _, Units -> { amount = Logic.int 1; counted = Potential_change }
          | _ -> (
              match
                ( Costs.list_stated_bounds function_type.costs metric ~amortized:false,
                  counter.counting )
              with
              | Order_of :: _, Units -> plain_charge (Logic.int 1)
              | Exactly_cost amount :: _, (At_most | Exactly) -> plain_charge (Logic.Integer amount)
              | _, (Units | At_most) ->
                  plain_charge (bound_amount vc symbols counter (make_cost ()))
              | _, Exactly ->
                  let cost = make_cost () in
                  if cost <> Costs.zero then
                    Vc.emit_assert vc
                      (Vc.make_check
                         ~holds_when:
                           (if Store.is_conditional_counter after counter then env.condition else [])
                         location
                         (Upper_bound_in_exact_cost
                            { metric; call = { at = location; callee = None } })
                         (Logic.equal cost Costs.zero));
                  plain_charge cost))
      | Calls (Through term) ->
          Costs.make_counted_charge counter
            (if Charges.lambda_captures_target tracker callee_term term then
               Charges.declare_unknown_amount vc symbols counter
             else
               Costs.make_conditional_amount
                 (Charges.make_may_be_target tracker after callee_term
                    (Types.Function function_type) term)
                 (Logic.int 1))
      | Calls (Capability cap | Capability_method (cap, _)) ->
          Costs.make_counted_charge counter
            (compute_capability_amount vc env after ~symbols ~uses:function_type.uses cap counter
               ~direct:(fun () -> Charges.declare_unknown_amount vc symbols counter)))

let spend_intrinsic vc tracker (store : Store.t) operation (values : Store.passed_arg list) ~changed
    ~result_type ~result =
  let runner = Charges.runner tracker in
  let env = runner.env and symbols = runner.symbols in
  Charges.spend_operation vc tracker ~after:store
    ~potential_change:
      (Some
         (fun () ->
           if Potentials.keeps_potential operation then Costs.zero
           else
             Potentials.compute_call_potential_change env symbols (to_pot_args values) ~changed
               ~result_type ~result))
    (fun counter ->
      let cost = Intrinsic.classify_cost operation in
      match counter.resource with
      | Metric Time -> (
          match (cost.time, counter.counting) with
          | Constant_time, _ -> plain_charge Costs.zero
          | Linear_in pos, Units -> (
              match
                Option.bind
                  (List.find_opt (fun (arg : Store.passed_arg) -> arg.position = pos) values)
                  (fun arg ->
                    Option.map
                      (fun elem -> (elem, arg.type_, arg.term))
                      (Encoding.find_storage_element arg.type_))
              with
              | Some (elem, storage_ty, term) ->
                  plain_charge
                    (Sequences.make_length elem
                       (Logic.Apply (Logic.Symbol.Model storage_ty, [ term ])))
              | None -> unknown_charge vc symbols counter)
          | (Linear_in _ | Unbounded_time), _ -> unknown_charge vc symbols counter)
      | Metric (Allocations | Allocated_bytes) -> (
          match cost.allocations with
          | No_allocations -> plain_charge Costs.zero
          | Unknown_allocations -> unknown_charge vc symbols counter)
      | Calls _ -> Costs.make_counted_charge counter Costs.zero)
