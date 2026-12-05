type lambda_bound = {
  bound : Logic.term;
  mutable obligations : Obligations.deferred list;
  mutable emitted : bool;
}

type lambda_record = {
  captures : Mir.source_local list;
  mutable assumes_recursive_costs : bool;
  mutable checked_bounds : ((Language.Metric.t * Logic.term) list * Mir.source_local list) option;
  mutable costs : (Language.Metric.t * lambda_bound) list;
}

type private_state = {
  mutable recursive_costs_assumed : int;
  mutable unbounded_method_costs : (Logic.symbol * (Path.t * Types.ty)) list;
  lambdas : lambda_record Tables.Term_table.t;
}

let private_state =
  Private_state.make_key (fun () ->
      {
        recursive_costs_assumed = 0;
        unbounded_method_costs = [];
        lambdas = Tables.Term_table.create 8;
      })

let read_private_state query = Query.read_private_state query private_state
let count_recursive_costs_assumed query = (read_private_state query).recursive_costs_assumed

let note_recursive_cost_assumed query =
  let private_state = read_private_state query in
  private_state.recursive_costs_assumed <- private_state.recursive_costs_assumed + 1

let note_unbounded_method_cost query symbol method_ ~self_type =
  let private_state = read_private_state query in
  private_state.unbounded_method_costs <-
    (symbol, (method_, self_type)) :: private_state.unbounded_method_costs

let list_unbounded_method_costs query amount =
  let symbols = Logic.list_free_constants amount in
  List.sort_uniq compare
    (List.filter_map
       (fun (symbol, method_) -> if List.mem symbol symbols then Some method_ else None)
       (read_private_state query).unbounded_method_costs)

let find_lambda query lambda = Tables.Term_table.find_opt (read_private_state query).lambdas lambda

let find_lambda_captures query lambda =
  Option.map (fun record -> record.captures) (find_lambda query lambda)

let assumes_recursive_costs query lambda =
  Option.fold ~none:false
    ~some:(fun record -> record.assumes_recursive_costs)
    (find_lambda query lambda)

let read_lambda_cost query lambda metric =
  Option.bind (find_lambda query lambda) (fun record ->
      Option.map
        (fun cost ->
          if not cost.emitted then begin
            cost.emitted <- true;
            List.iter (Obligations.emit_deferred query) cost.obligations
          end;
          cost.bound)
        (List.assoc_opt metric record.costs))

let lookup_spent (symbolic_state : State.symbolic_state) counter =
  match List.assoc_opt counter symbolic_state.spent with
  | Some spent -> spent
  | None ->
      Facts.raise_bug "a symbolic state is asked for the amount of a counter that it does not count"

let read_condition (symbolic_state : State.symbolic_state) counter =
  if List.mem counter symbolic_state.conditional_counters then symbolic_state.environment.condition
  else []

let list_loop_counters (environment : State.environment) (query : Query.t) locals (body : Mir.body)
    =
  let counters = ref [] in
  let note (loop : Mir.loop) =
    List.iter
      (function
        | Mir.Cost cost -> (
            match
              Conditions.find_obligation_condition
                (Conditions.decide environment query ~substitution:Types.no_substitution
                   cost.holds_when)
            with
            | None -> ()
            | Some condition -> (
                match Costs.find_resource cost ~locals with
                | Some resource ->
                    counters :=
                      ( {
                          Costs.resource;
                          counting = Costs.classify_counting cost;
                          amortized = false;
                        },
                        condition )
                      :: !counters
                | None -> Facts.raise_unsupported Whole_definition Calls_target))
        | Invariant _ | Decreases _ -> ())
      loop.clauses
  in
  let rec visit (block : Mir.block) =
    List.iter
      (fun (statement : Mir.statement) ->
        (match statement.kind with
        | While { loop; _ } | For { loop; _ } -> note loop
        | Basic _ | Choose _ | Assert_by_bit_vector _ | Fork _ | Provide _ | Resume _ | Yield _
        | Jump _ ->
            ());
        List.iter visit (Mir.list_nested_blocks statement))
      block.statements
  in
  visit body.code;
  List.rev !counters

let deduplicate counters =
  List.fold_left
    (fun distinct counter -> if List.mem counter distinct then distinct else distinct @ [ counter ])
    [] counters

let count (symbolic_state : State.symbolic_state) (sources : (Costs.counter * Types.condition) list)
    =
  let counters = deduplicate (List.map fst sources) in
  State.set_costs
    ~conditional_counters:
      (List.filter (fun counter -> not (List.mem (counter, []) sources)) counters)
    symbolic_state
    (List.map (fun counter -> (counter, Costs.zero)) counters)

let spend (symbolic_state : State.symbolic_state) ?(note = fun _ _ -> ())
    (amount_of : Costs.counter -> Logic.term) =
  State.set_costs symbolic_state
    (List.map
       (fun (counter, term) ->
         let amount = amount_of counter in
         note counter amount;
         (counter, Logic.add term amount))
       symbolic_state.spent)

let declare_unknown_amount (symbolic_state : State.symbolic_state) (counter : Costs.counter) =
  let amount = Facts.declare_fresh symbolic_state "spent" Logic.Int in
  Facts.assume symbolic_state (Logic.less_equal (Costs.least_amount counter.resource) amount);
  amount

let spend_quantifier (symbolic_state : State.symbolic_state) ~count ~mark ~bound
    ~(before : State.symbolic_state) ~(after : State.symbolic_state) =
  spend symbolic_state (fun counter ->
      let spent =
        match (List.assoc_opt counter before.spent, List.assoc_opt counter after.spent) with
        | Some start, Some total -> Costs.since ~start total
        | _ -> Costs.zero
      in
      if
        Query.mentions_fresh_since symbolic_state.query mark spent || Logic.mentions [ bound ] spent
      then declare_unknown_amount symbolic_state counter
      else
        match counter.counting with
        | Units ->
            Logic.add
              (Logic.multiply (Logic.at_least_zero count) (Logic.add spent (Logic.int 1)))
              (Logic.int 1)
        | At_most | Exactly ->
            if spent = Costs.zero then Costs.zero else declare_unknown_amount symbolic_state counter)

let enter_body (symbolic_state : State.symbolic_state) sources ~body =
  count symbolic_state
    (sources
    @
    match body with
    | Some body ->
        list_loop_counters symbolic_state.environment symbolic_state.query symbolic_state.locals
          body
    | None -> [])

type lambda_counters = {
  promised : (Costs.counter * Types.cost_bound) list;
  operand_counters : (Language.Metric.t * Costs.counter) list;
  recursive_costs_mark : int;
}

let enter_lambda (inside : State.symbolic_state) (function_type : Types.function_type)
    (body : Mir.body) =
  let promised =
    List.filter_map
      (fun (cost : Types.cost) ->
        let counting : Costs.counting =
          match cost.bound with
          | Order_of -> Units
          | No_more_than _ -> At_most
          | Exactly_cost _ -> Exactly
        in
        match cost.resource with
        | Metric metric ->
            let counter = { Costs.resource = Metric metric; counting; amortized = false } in
            Some (counter, cost.bound)
        | Calls _ -> None)
      function_type.costs
  in
  let operand_counters =
    List.filter_map
      (fun metric ->
        let counter = Costs.make_operand_counter metric in
        let is_counted =
          List.exists
            (fun ((enclosing : Costs.counter), _) -> enclosing.resource = counter.resource)
            inside.spent
        in
        if is_counted && Option.is_none (Costs.find_stated_operand function_type.costs metric) then
          Some (metric, counter)
        else None)
      Language.Metric.all
  in
  ( {
      promised;
      operand_counters;
      recursive_costs_mark = (read_private_state inside.query).recursive_costs_assumed;
    },
    count inside
      (List.map
         (fun (_, (counter : Costs.counter)) ->
           let is_conditional =
             List.for_all
               (fun ((enclosing : Costs.counter), _) ->
                 enclosing.resource <> counter.resource
                 || List.mem enclosing inside.conditional_counters)
               inside.spent
           in
           (counter, if is_conditional then inside.environment.condition else []))
         operand_counters
      @ List.map (fun (counter, _) -> (counter, [])) promised
      @ list_loop_counters inside.environment inside.query inside.locals body) )

let check_lambda_exits (query : Query.t) counters (exits : State.symbolic_state list) location
    ~type_ ~mark =
  List.iter
    (fun (exit_ : State.symbolic_state) ->
      List.iter
        (fun ((counter : Costs.counter), (bound : Types.cost_bound)) ->
          let spent = lookup_spent exit_ counter in
          let goal =
            match bound with
            | Order_of -> Logic.less_equal spent (Costs.bound (Logic.int 1))
            | No_more_than limit -> Logic.less_equal spent (Logic.Integer limit)
            | Exactly_cost limit -> Logic.equal spent (Logic.Integer limit)
          in
          Obligations.oblige exit_ location
            (Lambda_cost
               {
                 counting =
                   (match counter.counting with Units | At_most -> Upper_bound | Exactly -> Exact);
                 type_;
               })
            goal)
        counters.promised)
    exits;
  let facts =
    Query.list_facts_since query mark
    @ List.map (fun (exit_ : State.symbolic_state) -> exit_.condition) exits
  in
  List.filter_map
    (fun ((metric : Language.Metric.t), counter) ->
      let spent = List.map (fun exit_ -> lookup_spent exit_ counter) exits in
      let most =
        match spent with
        | [] -> Costs.zero
        | first :: rest -> List.fold_left Logic.larger first rest
      in
      Option.map
        (fun bound ->
          ( metric,
            {
              bound;
              obligations =
                List.filter_map
                  (fun ((exit_ : State.symbolic_state), spent) ->
                    Obligations.make_deferred ~holds_when:(read_condition exit_ counter) exit_
                      location
                      (Lambda_call_above_bound { metric })
                      (Logic.less_equal spent bound))
                  (List.combine exits spent);
              emitted = false;
            } ))
        (Costs.find_cost_bound ~varies:(Query.mentions_fresh_since query mark) ~facts most))
    counters.operand_counters

let list_bound_terms bounds = List.map (fun (metric, cost) -> (metric, cost.bound)) bounds

let has_another_cost (query : Query.t) term ~captures ~bounds =
  match Option.bind (find_lambda query term) (fun record -> record.checked_bounds) with
  | Some noted -> noted <> (list_bound_terms bounds, captures)
  | None -> false

let note_lambda (symbolic_state : State.symbolic_state) counters term ~captures ~bounds =
  let private_state = read_private_state symbolic_state.query in
  let assumes_recursive_costs =
    private_state.recursive_costs_assumed > counters.recursive_costs_mark
  in
  let checked_bounds =
    if symbolic_state.makes_obligations then Some (list_bound_terms bounds, captures) else None
  in
  match Tables.Term_table.find_opt private_state.lambdas term with
  | None ->
      Tables.Term_table.replace private_state.lambdas term
        { captures; assumes_recursive_costs; checked_bounds; costs = bounds }
  | Some record ->
      if Option.is_none record.checked_bounds then record.checked_bounds <- checked_bounds;
      if assumes_recursive_costs then record.assumes_recursive_costs <- true;
      List.iter
        (fun (metric, incoming) ->
          match List.assoc_opt metric record.costs with
          | Some existing when existing.bound = incoming.bound ->
              if existing.emitted then
                List.iter (Obligations.emit_deferred symbolic_state.query) incoming.obligations
              else existing.obligations <- existing.obligations @ incoming.obligations
          | Some _ | None ->
              record.costs <- (metric, incoming) :: List.remove_assoc metric record.costs)
        bounds
