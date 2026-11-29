type call_amount = {
  call : Catalog.Prover.quoted;
  callee : Path.t;
  states_cost : bool;
  counts_potential : bool;
  counter : Costs.counter;
  amount : Logic.term;
}

type lambda_cost_record = {
  captures : Core.local list;
  assumes_recursive_costs : bool;
  bounds : (Language.Metric.t * Logic.term) list;
}

type lambda_costs = lambda_cost_record Tables.Term_table.t

let create_lambda_costs () : lambda_costs = Tables.Term_table.create 8

let note_lambda_cost (table : lambda_costs) term ~captures ~assumes_recursive_costs ~bounds =
  Tables.Term_table.replace table term { captures; assumes_recursive_costs; bounds }

let find_lambda_cost (table : lambda_costs) term metric =
  Option.bind (Tables.Term_table.find_opt table term) (fun rec_ ->
      List.assoc_opt metric rec_.bounds)

type tracker = {
  runner : Spec.runner;
  lambda_costs : lambda_costs;
  blocked_holders : string list;
  call_targets : (Logic.term * Core.local) list;
  bounded_counters : Costs.counter list;
  mutable call_amounts : call_amount list;
  recursive_costs_assumed : int ref;
}

let list_call_amounts tracker = List.rev tracker.call_amounts
let record_call_amount tracker amount = tracker.call_amounts <- amount :: tracker.call_amounts
let runner tracker = tracker.runner
let count_recursive_costs_assumed tracker = !(tracker.recursive_costs_assumed)

let note_recursive_cost_assumed tracker =
  tracker.recursive_costs_assumed := !(tracker.recursive_costs_assumed) + 1

let is_bounded_counter tracker counter = List.mem counter tracker.bounded_counters

let create_tracker ?enclosing (runner : Spec.runner) ~lambda_costs ~substitution
    ~(promises : Cost_promises.promise list) ~body =
  let call_targets =
    List.filter_map
      (fun (promise : Cost_promises.promise) ->
        match (promise.clause.resource, promise.counter.resource) with
        | Calls (Function_parameter local), Calls (Through term) -> Some (term, local)
        | _ -> None)
      promises
  and own_bounded =
    List.filter_map
      (fun (promise : Cost_promises.promise) ->
        if promise.counter.counting = Units then Some promise.counter else None)
      promises
  in
  let bounded_counters, recursive_costs_assumed =
    match enclosing with
    | Some parent -> (own_bounded @ parent.bounded_counters, parent.recursive_costs_assumed)
    | None -> (own_bounded, ref 0)
  in
  {
    runner;
    lambda_costs;
    blocked_holders = Cost_promises.collect_blocked_holders runner substitution promises body;
    call_targets;
    bounded_counters;
    call_amounts = [];
    recursive_costs_assumed;
  }

let find_call_target tracker target =
  List.find_map
    (fun (term, local) -> if term = target then Some local else None)
    tracker.call_targets

let make_may_be_target tracker (store : Store.t) term ty target =
  if term = target then Logic.Boolean true
  else
    match
      Option.bind (find_call_target tracker target) (fun local ->
          Locals.find_opt (Locals.Core_local local) store.types)
    with
    | Some target_ty when Encoding.sort_of ty = Encoding.sort_of target_ty ->
        Logic.equal term target
    | _ -> Logic.Boolean false

let lambda_captures_target tracker lambda target =
  match
    (Tables.Term_table.find_opt tracker.lambda_costs lambda, find_call_target tracker target)
  with
  | Some record, Some local -> List.mem local record.captures
  | _ -> false

let passes_recursive_lambda tracker (values : Store.passed_arg list) =
  List.exists
    (fun (arg : Store.passed_arg) ->
      match Tables.Term_table.find_opt tracker.lambda_costs arg.term with
      | Some record -> record.assumes_recursive_costs
      | None -> false)
    values

let plain_charge amount : Costs.charge = { amount; counted = No_potential }

let declare_bounded_amount vc symbols bound =
  let amount = Symbols.fresh symbols "cost.bounded" Logic.Int in
  Vc.emit_assume vc Logic.(less_equal (int 0) amount &&& less_equal amount bound);
  amount

let declare_unknown_amount vc symbols (counter : Costs.counter) =
  let amount = Symbols.fresh symbols "cost.unknown" Logic.Int in
  Vc.emit_assume vc (Logic.less_equal (Costs.least_amount counter.resource) amount);
  amount

let bound_amount vc symbols (counter : Costs.counter) bound =
  if counter.counting = Exactly then declare_bounded_amount vc symbols bound else bound

let eval_declared_potential vc tracker ty term =
  let eval_formula ~source ~substitution ~self ~locals ~result ~binders formula =
    let term, assumptions, notes =
      Spec.eval_formula tracker.runner ~in_axiom:false ~source ~substitution ~self ~locals ~result
        ~binders formula
    in
    Vc.emit_notes vc notes;
    (term, assumptions)
  in
  let potential, assumptions =
    Potentials.compute_declared_potential tracker.runner.env ~eval_formula ty term
  in
  Vc.emit_assumes vc assumptions;
  potential

let spend_potential_delta (store : Store.t) delta =
  if delta = Costs.zero then store
  else
    Store.spend store (fun (counter : Costs.counter) ->
        match (counter.resource, counter.counting) with
        | Metric Time, Units when counter.amortized -> delta
        | _ -> Costs.zero)

let spend_operation vc tracker ~(after : Store.t) ?(note = fun _ _ -> ()) ~potential_change
    (charge_of : Costs.counter -> Costs.charge) =
  if after.costs.spent = [] then after
  else
    let symbols = tracker.runner.symbols in
    let potential_change = Option.map Lazy.from_fun potential_change in
    let find_change () =
      match Option.map Lazy.force potential_change with
      | change -> change
      | exception Env.Unsupported _ -> None
    in
    Store.spend after (fun (counter : Costs.counter) ->
        let charge = charge_of counter in
        let tracks_potential = counter.resource = Metric Time && counter.counting = Units in
        let amount =
          if not tracks_potential then charge.amount
          else
            match (charge.counted, counter.amortized) with
            | No_potential, false | (Potential_change | Potential_growth), true -> charge.amount
            | No_potential, true -> (
                match find_change () with
                | Some delta ->
                    Logic.add charge.amount
                      (Costs.count_whole_potential ~blocked_holders:tracker.blocked_holders delta)
                | None -> declare_unknown_amount vc symbols counter)
            | Potential_change, false -> (
                match find_change () with
                | Some delta -> Logic.subtract charge.amount (Costs.make_potential_credit delta)
                | None -> declare_unknown_amount vc symbols counter)
            | Potential_growth, false -> (
                match find_change () with
                | Some delta ->
                    Logic.subtract charge.amount
                      (Costs.make_potential_credit (Logic.at_least_zero delta))
                | None -> charge.amount)
        in
        note counter amount;
        amount)

let spend_step (store : Store.t) =
  Store.spend store (fun (counter : Costs.counter) ->
      match (counter.resource, counter.counting) with
      | Metric Time, Units -> Logic.int 1
      | _ -> Costs.zero)

let is_indirect (env : Env.t) (ty : Types.ty) variant =
  match (ty, variant) with
  | Types.Named { path; _ }, Some variant -> (
      match Interface.Definition.find_interface env.lookups.interface path with
      | Some (Interface.Environment.Type_interface { shape = Sum variants; _ }) ->
          List.exists (fun (v : Types.variant) -> v.variant_name = variant && v.indirect) variants
      | _ -> false)
  | _ -> false

let spend_construction tracker (store : Store.t) (ty : Types.ty) variant =
  if store.costs.spent = [] || not (is_indirect tracker.runner.env ty variant) then store
  else
    Store.spend store (fun (counter : Costs.counter) ->
        match counter.resource with
        | Metric Allocations -> Logic.int 1
        | Metric Allocated_bytes ->
            Logic.Apply (Logic.Symbol.Block_bytes { type_ = Types.erase_views ty; variant }, [])
        | Metric Time | Calls _ -> Costs.zero)

let spend_declared_potential vc tracker (store : Store.t) ty term =
  if store.costs.spent = [] || not (Potentials.has_declared_potential tracker.runner.env ty) then
    store
  else
    spend_potential_delta store
      (Costs.count_declared_potential ~blocked_holders:tracker.blocked_holders ~of_:ty
         (eval_declared_potential vc tracker ty term))

let spend_enclosing_change vc tracker ~before ~(after : Store.t) alternatives ~place_type ~read =
  let parts =
    List.filter
      (fun (_, (place : Mir.place)) ->
        place.projections <> [] && match place.root with Local _ -> true | _ -> false)
      alternatives
  in
  if parts = [] || not (List.exists (fun ((c : Costs.counter), _) -> c.amortized) after.costs.spent)
  then after
  else
    let measure at prefix =
      let ty = place_type at prefix in
      if Potentials.has_declared_potential tracker.runner.env ty then
        eval_declared_potential vc tracker ty (read at prefix)
      else Costs.zero
    in
    let delta =
      List.fold_left
        (fun acc (guard, (place : Mir.place)) ->
          let place_delta =
            snd
              (List.fold_left
                 (fun (prefix, total) (proj : Mir.projection) ->
                   let base = { place with projections = prefix } in
                   let total =
                     match proj with
                     | Field _ | Variant_field _ ->
                         let diff = Logic.subtract (measure after base) (measure before base) in
                         Logic.add total
                           (Costs.count_declared_potential ~blocked_holders:tracker.blocked_holders
                              ~of_:(place_type after base) diff)
                     | Element _ | Range _ -> total
                   in
                   (prefix @ [ proj ], total))
                 ([], Costs.zero) place.projections)
          in
          Logic.add acc (Costs.make_conditional_amount guard place_delta))
        Costs.zero parts
    in
    spend_potential_delta after delta

let spend_forgotten tracker roots ~(before : Store.t) ~(after : Store.t) =
  if after.costs.spent = [] then after
  else
    let env = tracker.runner.env and symbols = tracker.runner.symbols in
    let measure (at : Store.t) =
      List.fold_left
        (fun acc (key, ty) ->
          match Locals.find_opt key at.locals with
          | Some term when Potentials.may_hold_potential env symbols ty ->
              Logic.add acc (Potentials.compute_potential env symbols ty term)
          | _ -> acc)
        Costs.zero roots
    in
    let delta = Logic.subtract (Logic.at_least_zero (measure after)) (measure before) in
    if delta = Costs.zero then after
    else
      let counted = Costs.count_whole_potential ~blocked_holders:tracker.blocked_holders delta in
      Store.spend after (fun (counter : Costs.counter) ->
          if counter.amortized then counted else Costs.zero)

let spend_provided (store : Store.t) potential =
  if store.costs.spent = [] then store
  else
    Store.spend store (fun (counter : Costs.counter) ->
        if counter.amortized || counter.counting <> Units then Costs.zero else Lazy.force potential)

let spend_wait_for_tasks vc tracker (store : Store.t) =
  if store.costs.spent = [] then store
  else
    Store.spend store (fun (counter : Costs.counter) ->
        match counter.resource with
        | Metric Time -> declare_unknown_amount vc tracker.runner.symbols counter
        | Metric (Allocations | Allocated_bytes) | Calls _ -> Costs.zero)

let spend_copy ?literal vc tracker (store : Store.t) ~(declared : Types.ty) term =
  let env = tracker.runner.env and symbols = tracker.runner.symbols in
  let ty = Types.erase_views declared in
  let literal =
    match (literal, ty) with
    | Some (Language.Literal.Elements _), Types.Named { arguments = [ Types.Type elem ]; _ }
      when not (Cost_promises.is_plain env elem) ->
        None
    | lit, _ -> lit
  in
  if
    store.costs.spent = []
    || (Cost_promises.is_plain env ty && not (Potentials.may_hold_potential env symbols declared))
  then store
  else
    let copy_cost metric copied =
      Method_costs.make_method_cost metric
        (Well_known.make_method_path Copyable_copy)
        ~trait_arguments:[] copied
    in
    let elements_cost metric =
      Option.map
        (fun ({ element; model_of; _ } : Potentials.buffer) ->
          let per =
            if
              Cost_promises.is_plain env
                (Potentials.find_declared_element (Types.strip_view declared) ~erased:element)
            then Costs.least_amount (Metric metric)
            else copy_cost metric element
          in
          Logic.multiply (Sequences.make_length element (model_of term)) per)
        (Potentials.find_buffer env symbols ty)
    in
    spend_operation vc tracker ~after:store
      ~potential_change:(Some (fun () -> Potentials.compute_potential env symbols declared term))
      (fun (counter : Costs.counter) ->
        match (literal, counter.resource, counter.counting) with
        | None, Metric Time, Units -> (
            match elements_cost Time with
            | Some cost -> plain_charge (Logic.add cost (Logic.int 1))
            | None ->
                { amount = Logic.add (copy_cost Time ty) (Logic.int 1); counted = Potential_change }
            )
        | Some _, Metric Time, Units -> { amount = Logic.int 1; counted = Potential_change }
        | Some lit, Metric (Allocations | Allocated_bytes), Units | Some lit, Metric Allocations, _
          ->
            plain_charge
              (Logic.int (match lit with Text "" | Elements [] -> 0 | Text _ | Elements _ -> 1))
        | Some (Text text), Metric Allocated_bytes, (At_most | Exactly) ->
            plain_charge (Logic.int (String.length text))
        | Some _, Calls _, _ -> Costs.make_counted_charge counter Costs.zero
        | None, Metric Allocations, _ ->
            let cost =
              match elements_cost Allocations with
              | Some c -> Logic.add c (Logic.int 1)
              | None -> copy_cost Allocations ty
            in
            plain_charge (bound_amount vc symbols counter cost)
        | None, Metric Allocated_bytes, _ ->
            plain_charge (bound_amount vc symbols counter (copy_cost Allocated_bytes ty))
        | _ -> Costs.make_counted_charge counter (declare_unknown_amount vc symbols counter))
