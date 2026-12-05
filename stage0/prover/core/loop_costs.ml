type gain = No_gain | Declared_potential_deducted
type one_iteration_bound = { spent_at_head : Logic.term; bound : Logic.term }

type rule =
  | Clause_bound of { written : Mir.cost }
  | Per_iteration of {
      rules : (gain * Logic.term) list;
      mutable one_iteration_bound : one_iteration_bound option;
    }

type loop_cost = {
  counter : Costs.counter;
  entry : Logic.term;
  rule : rule;
  measure_gained : gain -> State.symbolic_state -> Logic.term;
  holds_when : Types.condition;
}

type t = {
  costs : loop_cost list;
  mark : Query.mark;
  recursive_costs_mark : int;
  changed : State.changed_part list;
}

let measure_held_gains (entry : State.symbolic_state) (changed : State.changed_part list) =
  let held =
    List.filter_map
      (fun part ->
        Option.map
          (fun (ty, _) ->
            ( ty,
              fun (at : State.symbolic_state) -> Option.map snd (Encoding.find_changed_part at part)
            ))
          (Encoding.find_changed_part entry part))
      changed
  in
  let sum_held measure (at : State.symbolic_state) =
    List.fold_left
      (fun total (ty, read) ->
        match read at with Some term -> Logic.add total (measure at ty term) | None -> total)
      Costs.zero held
  in
  let measure_declared =
    sum_held (fun at ty term -> Potentials.compute_declared_potential at ty term)
  in
  lazy
    (let holds_potential =
       List.exists (fun (ty, _) -> Potentials.has_declared_potential entry.environment ty) held
     in
     let declared_on_entry = measure_declared entry in
     let measure_gained gain (at : State.symbolic_state) =
       match gain with
       | No_gain -> Costs.zero
       | Declared_potential_deducted -> Logic.subtract declared_on_entry (measure_declared at)
     in
     ( (if holds_potential then [ Declared_potential_deducted; No_gain ] else [ No_gain ]),
       measure_gained ))

let list_loop_costs (symbolic_state : State.symbolic_state) (clauses : Mir.loop_clause list)
    ~held_gains =
  List.map
    (fun (counter : Costs.counter) ->
      let gains, measure_gained =
        if counter.amortized then Lazy.force held_gains else ([ No_gain ], fun _ _ -> Costs.zero)
      in
      let entry = Counters.lookup_spent symbolic_state counter in
      let written =
        List.find_map
          (fun (clause : Mir.loop_clause) ->
            match clause with
            | Cost cost
              when Costs.is_same_resource cost ~locals:symbolic_state.locals counter
                   && Costs.classify_counting cost = counter.counting ->
                Some cost
            | _ -> None)
          clauses
      in
      let rule =
        match written with
        | Some written -> Clause_bound { written }
        | None ->
            Per_iteration
              {
                rules =
                  List.map
                    (fun gain -> (gain, Facts.declare_fresh symbolic_state "per" Logic.Int))
                    gains;
                one_iteration_bound = None;
              }
      in
      let is_conditional_clause =
        match written with
        | Some written ->
            Conditions.find_obligation_condition
              (Conditions.decide symbolic_state.environment symbolic_state.query
                 ~substitution:Types.no_substitution written.holds_when)
            <> Some []
        | None -> false
      in
      let holds_when =
        if is_conditional_clause then symbolic_state.environment.condition
        else Counters.read_condition symbolic_state counter
      in
      { counter; entry; rule; measure_gained; holds_when })
    (List.map fst symbolic_state.spent)

let read_amount ?holds_when (at : State.symbolic_state) (cost : Mir.cost) =
  match cost.bound with
  | Order_of amount | At_most amount | Exactly amount ->
      snd (Validity.read_specification ?holds_when at amount)

let make_clause_bound (counter : Costs.counter) ~since ~amount =
  match counter.counting with
  | Units -> Logic.less_equal since (Costs.bound amount)
  | Exactly -> Logic.equal since amount
  | At_most -> Logic.less_equal since amount

let oblige_clause (symbolic_state : State.symbolic_state) cost (written : Mir.cost) ~moment ~since =
  let amount = read_amount ~holds_when:cost.holds_when symbolic_state written in
  Obligations.oblige ~holds_when:cost.holds_when symbolic_state
    (Facts.locate symbolic_state written.origin)
    (Loop_cost_clause { clause = Facts.quote symbolic_state.source written.origin; moment })
    (make_clause_bound cost.counter ~since ~amount)

let make_count_bound ~(counter : Costs.counter) ~at ~bound =
  if counter.counting = Exactly then Logic.equal at bound else Logic.less_equal at bound

let check_entry (symbolic_state : State.symbolic_state) costs =
  List.iter
    (fun cost ->
      match cost.rule with
      | Clause_bound { written; _ } ->
          oblige_clause symbolic_state cost written ~moment:On_entry ~since:Costs.zero
      | Per_iteration _ -> ())
    costs

let enter (symbolic_state : State.symbolic_state) ~entry clauses ~changed =
  let costs =
    list_loop_costs symbolic_state clauses ~held_gains:(measure_held_gains symbolic_state changed)
  in
  check_entry entry costs;
  {
    costs;
    mark = Query.mark symbolic_state.query;
    recursive_costs_mark = Counters.count_recursive_costs_assumed symbolic_state.query;
    changed;
  }

let declare_iterations (head : State.symbolic_state) loop =
  if
    List.exists
      (fun (cost : loop_cost) ->
        match cost.rule with Per_iteration _ -> true | Clause_bound _ -> false)
      loop.costs
  then begin
    let iterations = Facts.declare_fresh head "iterations" Logic.Int in
    Facts.assume head (Logic.less_equal (Logic.int 0) iterations);
    Some iterations
  end
  else None

let enter_head (head : State.symbolic_state) loop ~iterations =
  let iterations = Option.value iterations ~default:Costs.zero in
  let head =
    State.set_costs head
      (List.map (fun cost -> (cost.counter, Facts.declare_fresh head "spent" Logic.Int)) loop.costs)
  in
  List.iter
    (fun cost ->
      let at_head = Counters.lookup_spent head cost.counter in
      match cost.rule with
      | Clause_bound { written } ->
          let since = Logic.subtract at_head cost.entry in
          let amount = read_amount (State.without_obligations head) written in
          Facts.assume head (make_clause_bound cost.counter ~since ~amount)
      | Per_iteration { rules; _ } ->
          List.iter
            (fun (gain, per) ->
              Facts.assume head
                (make_count_bound ~counter:cost.counter
                   ~at:(Logic.add at_head (cost.measure_gained gain head))
                   ~bound:(Logic.add cost.entry (Logic.multiply iterations per))))
            rules)
    loop.costs;
  head

let make_step_cost (counter : Costs.counter) =
  match counter.resource with
  | Metric Time -> Logic.int 1
  | Metric (Allocations | Allocated_bytes) | Calls _ -> Costs.zero

let spend_step (symbolic_state : State.symbolic_state) =
  Counters.spend symbolic_state make_step_cost

let find_constant_count bounds =
  List.find_map
    (fun bound ->
      match Logic.normalize_linear bound with
      | Logic.Integer count when Z.gt count Z.one -> Some count
      | _ -> None)
    bounds

let is_written_in_home_package (environment : State.environment) callee =
  match Interface.find_form_origin environment.lookups.interface callee with
  | Some (Written key, _) ->
      Path.compare_package (Path.locate_package key.path)
        (Path.locate_package environment.home.path)
      = 0
  | Some (Inherited _, _) | None -> false

let describe_part (part : State.changed_part) : Catalog.Prover.changed_part =
  { root = part.root_description; fields = part.fields }

let explain_changing_cost (head : State.symbolic_state) (call : Amounts.call_amount)
    ~(changed : State.changed_part list) ~parts : Catalog.Prover.unbounded =
  let is_mentioned = function
    | Some (_, term) -> List.exists (fun part -> Costs.mentions_part ~part:term part) parts
    | None -> false
  in
  Changing_cost
    {
      call = call.call;
      values =
        List.filter_map
          (fun part ->
            if is_mentioned (Encoding.find_changed_part head part) then Some (describe_part part)
            else None)
          changed;
    }

let explain_unbounded_iteration (head : State.symbolic_state) (counter : Costs.counter) ~changed
    ~parts : Catalog.Prover.unbounded =
  let list_call_parts (call : Amounts.call_amount) =
    if call.counter = counter then
      List.filter (fun part -> Costs.mentions_part ~part call.amount) parts
    else []
  in
  let calls =
    List.filter (fun call -> list_call_parts call <> []) (Amounts.list_call_amounts head.query)
  in
  let unstated =
    List.fold_left
      (fun callees (call : Amounts.call_amount) ->
        if call.states_cost || List.exists (Path.equal call.callee) callees then callees
        else callees @ [ call.callee ])
      [] calls
  in
  match (counter.resource, unstated, calls) with
  | Metric metric, _ :: _, _ ->
      Unstated_costs
        {
          metric;
          callees = unstated;
          editable = List.filter (is_written_in_home_package head.environment) unstated;
          counts_units = counter.counting = Units;
        }
  | Metric _, [], call :: _ ->
      explain_changing_cost head call ~changed ~parts:(list_call_parts call)
  | (Metric _ | Calls _), _, _ -> Unbounded_iteration

let assumes_recursive_costs (query : Query.t) loop =
  Counters.count_recursive_costs_assumed query > loop.recursive_costs_mark

let check_iterations loop_at (head : State.symbolic_state) loop ~iterations ~iteration_bounds
    ~(inside : State.symbolic_state) ~ends ~breaks =
  let location = Facts.locate head loop_at in
  let facts = Query.list_facts_since head.query loop.mark @ [ inside.condition ] in
  let symbolic_states = ends @ breaks
  and varies = Query.mentions_fresh_since head.query loop.mark in
  let constant_count =
    if assumes_recursive_costs head.query loop then None
    else
      Option.bind iterations (fun iterations ->
          Option.map (fun count -> (iterations, count)) (find_constant_count iteration_bounds))
  in
  List.iter
    (fun cost ->
      let measure_spent (symbolic_state : State.symbolic_state) =
        Costs.since
          ~start:(Counters.lookup_spent head cost.counter)
          (Counters.lookup_spent symbolic_state cost.counter)
      in
      match cost.rule with
      | Clause_bound { written } ->
          List.iter
            (fun (symbolic_state, moment) ->
              oblige_clause symbolic_state cost written ~moment
                ~since:
                  (Logic.subtract (Counters.lookup_spent symbolic_state cost.counter) cost.entry))
            (List.map (fun exit_state -> (exit_state, Catalog.Prover.After_iteration)) ends
            @ List.map (fun exit_state -> (exit_state, Catalog.Prover.Where_left)) breaks)
      | Per_iteration per_iteration -> (
          let facts =
            facts
            @ List.map
                (fun (symbolic_state : State.symbolic_state) -> symbolic_state.condition)
                symbolic_states
          in
          let measure_most (gain, per) =
            let gained_before = cost.measure_gained gain head in
            let measure_iteration (symbolic_state : State.symbolic_state) =
              let gained = Logic.subtract (cost.measure_gained gain symbolic_state) gained_before in
              if gain = No_gain then measure_spent symbolic_state
              else Logic.normalize_linear (Logic.add (measure_spent symbolic_state) gained)
            in
            let spent = List.map measure_iteration symbolic_states in
            let most =
              match spent with
              | [] -> Costs.zero
              | first :: rest -> List.fold_left Logic.larger first rest
            in
            (per, spent, most)
          in
          let rec find_bounded unbounded = function
            | [] -> Error unbounded
            | ((gain, _) as rule) :: rules -> (
                let per, spent, most = measure_most rule in
                match Costs.find_cost_bound ~varies ~facts most with
                | Some bound -> Ok (gain, per, spent, bound)
                | None ->
                    find_bounded
                      (if gain = Declared_potential_deducted then unbounded else most :: unbounded)
                      rules)
          in
          match find_bounded [] per_iteration.rules with
          | Ok (gain, per, spent, bound) ->
              Facts.define head per bound;
              (match constant_count with
              | Some (iterations, count) when cost.counter.counting = Units && gain = No_gain ->
                  let spent_at_head = Counters.lookup_spent head cost.counter in
                  let bound = Logic.add cost.entry (Logic.at_least_zero per) in
                  Facts.assume head
                    Logic.(less_equal iterations (Integer count) ==> less_equal spent_at_head bound);
                  per_iteration.one_iteration_bound <- Some { spent_at_head; bound }
              | _ -> ());
              List.iter2
                (fun (symbolic_state : State.symbolic_state) spent ->
                  Obligations.oblige ~holds_when:cost.holds_when symbolic_state location
                    Iteration_above_inferred_bound
                    (make_count_bound ~counter:cost.counter ~at:spent ~bound:per))
                symbolic_states spent
          | Error unbounded ->
              let parts =
                match List.map (Costs.list_unbounded_parts ~varies ~facts) unbounded with
                | [] -> []
                | first :: rest -> List.filter (fun part -> List.for_all (List.mem part) rest) first
              in
              Obligations.reject ~holds_when:cost.holds_when head location
                (Unbounded_iteration_cost
                   (explain_unbounded_iteration head cost.counter ~changed:loop.changed ~parts))))
    loop.costs

let leave ~(clause_at : State.symbolic_state) (exit_ : State.symbolic_state) loop ~iterations ~most
    =
  let iterations = Option.value iterations ~default:Costs.zero in
  let assumes_recursive_costs = assumes_recursive_costs clause_at.query loop in
  let spent =
    List.map
      (fun cost ->
        let at = Counters.lookup_spent exit_ cost.counter in
        match cost.rule with
        | Clause_bound { written } ->
            let amount = read_amount (State.without_obligations clause_at) written in
            let counted =
              match cost.counter.counting with
              | Units when assumes_recursive_costs -> Costs.bound amount
              | Units -> Costs.units amount
              | At_most -> Amounts.declare_bounded_amount exit_ amount
              | Exactly -> amount
            in
            ( cost.counter,
              Logic.add (Logic.add cost.entry counted)
                (Costs.since ~start:(Counters.lookup_spent clause_at cost.counter) at) )
        | Per_iteration { rules; one_iteration_bound } -> (
            List.iter
              (fun (gain, per) ->
                let banked = Logic.add at (cost.measure_gained gain exit_) in
                if cost.counter.counting <> Exactly then
                  List.iter
                    (fun most ->
                      Facts.add_theorem exit_ ~because:Lemma
                        Logic.(
                          conjunction
                            [
                              less_equal banked (add cost.entry (multiply iterations per));
                              less_equal (int 0) iterations;
                              less_equal iterations most;
                              less_equal (int 0) per;
                            ]
                          ==> less_equal banked (add cost.entry (multiply most per))))
                    most)
              rules;
            ( cost.counter,
              match one_iteration_bound with
              | Some { spent_at_head; bound } ->
                  Logic.add bound (Costs.since ~start:spent_at_head at)
              | None -> at )))
      loop.costs
  in
  State.set_costs exit_ spent

let leave_counted (query : Query.t) ~clause_at exit_ loop ~iterations ~most ~count ~since =
  let facts = Query.list_facts_since query since @ Query.list_facts_since query loop.mark in
  leave ~clause_at exit_ loop ~iterations
    ~most:
      (most
      @ Costs.list_upper_bounds ~varies:(Query.mentions_fresh_since query loop.mark) ~facts count)
