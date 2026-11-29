type changed_part = {
  root_key : Locals.local;
  declared_root_type : Types.ty;
  root_description : Catalog.Prover.value;
  fields : string list;
}

type gain = No_gain | Whole_potential | Potential_without_elements | Whole_potential_deducted
type one_iteration_bound = { spent_at_head : Logic.term; bound : Logic.term }

type pending_rule =
  | Clause_bound of { written : Mir.cost; gained_at_head : Logic.term option }
  | Per_iteration of (gain * Logic.term) list

type resolved_rule =
  | Resolved_clause of { written : Mir.cost; gain : gain }
  | Resolved_per_iteration of {
      rules : (gain * Logic.term) list;
      one_iteration_bound : one_iteration_bound option;
    }

type 'rule loop_cost = {
  counter : Costs.counter;
  entry : Logic.term;
  rule : 'rule;
  measure_gained : gain -> Store.t -> Logic.term;
  holds_when : Types.condition;
}

type t = {
  costs : pending_rule loop_cost list;
  mark : int;
  recursive_costs_mark : int;
  changed : changed_part list;
}

type resolved = {
  resolved_costs : resolved_rule loop_cost list;
  mark : int;
  recursive_costs_mark : int;
}

let find_changed_part (env : Env.t) (store : Store.t) (part : changed_part) =
  Option.bind (Locals.find_opt part.root_key store.locals) (fun term ->
      Option.bind (Locals.find_opt part.root_key store.types) (fun root_ty ->
          List.fold_left
            (fun current field ->
              Option.bind current (fun (ty, t) ->
                  Option.map
                    (fun fty -> (fty, Encoding.select_field env ty None field t))
                    (Encoding.find_field_type env ty None field)))
            (Some (root_ty, term))
            part.fields))

let read_declared_part_type (env : Env.t) (part : changed_part) =
  List.fold_left
    (fun declared field ->
      match
        Option.bind (Encoding.find_declared_fields env declared) (List.assoc_opt (None, field))
      with
      | Some field_type -> field_type
      | None ->
          Env.raise_bug "a loop changes the field `%s`, which `%s` does not declare" field
            (Types.show declared))
    part.declared_root_type part.fields

let measure_held_gains env symbols (entry : Store.t) (changed : changed_part list) =
  let held =
    List.filter_map
      (fun part ->
        Option.map
          (fun _ ->
            ( read_declared_part_type env part,
              fun (at : Store.t) -> Option.map snd (find_changed_part env at part) ))
          (find_changed_part env entry part))
      changed
  in
  let sum_held measure (at : Store.t) =
    List.fold_left
      (fun total (ty, read) ->
        match read at with Some term -> Logic.add total (measure ty term) | None -> total)
      Costs.zero held
  in
  let measure_whole = sum_held (Potentials.compute_potential env symbols) in
  let measure_elements = sum_held (Potentials.compute_elements_potential env symbols) in
  lazy
    (let holds_pot = List.exists (fun (ty, _) -> Potentials.has_potential env symbols ty) held in
     let whole_on_entry = measure_whole entry and elements_on_entry = measure_elements entry in
     let rec measure_gained gain (at : Store.t) =
       match gain with
       | No_gain -> Costs.zero
       | Whole_potential -> Logic.subtract (measure_whole at) whole_on_entry
       | Whole_potential_deducted -> Logic.subtract whole_on_entry (measure_whole at)
       | Potential_without_elements ->
           Logic.subtract
             (measure_gained Whole_potential at)
             (Logic.subtract (measure_elements at) elements_on_entry)
     in
     let gains =
       (if holds_pot then [ Whole_potential ] else [])
       @ (No_gain :: (if elements_on_entry = Costs.zero then [] else [ Potential_without_elements ]))
     in
     (gains, measure_gained))

let read_amount (runner : Spec.runner) ~source ~substitution ?(holds_when = []) (at : Store.t)
    (cost : Mir.cost) =
  let formula = match cost.bound with Order_of a | At_most a | Exactly a -> a in
  Spec.eval (Store.to_spec_context runner ~source ~substitution ~holds_when at) formula

let make_clause_bound (counter : Costs.counter) ~since ~amount =
  match counter.counting with
  | Units -> Logic.less_equal since (Costs.bound amount)
  | Exactly -> Logic.equal since amount
  | At_most -> Logic.less_equal since amount

let oblige_clause vc (runner : Spec.runner) ~source ~substitution (at : Store.t) cost
    (written : Mir.cost) ~moment ~since =
  let ev = read_amount runner ~source ~substitution ~holds_when:cost.holds_when at written in
  Vc.emit_evaluated vc ev;
  Vc.emit_assert vc
    (Vc.make_check ~holds_when:cost.holds_when
       (Env.locate runner.env source written.origin)
       (Loop_cost_clause { clause = Env.quote source written.origin; moment })
       (make_clause_bound cost.counter ~since ~amount:ev.term))

let make_count_bound ~(counter : Costs.counter) ~at ~bound =
  if counter.counting = Exactly then Logic.equal at bound else Logic.less_equal at bound

let enter vc tracker ~source ~substitution (store : Store.t) ~(entry : Store.t) clauses ~holds
    ~changed =
  let runner = Charges.runner tracker in
  let env = runner.env and symbols = runner.symbols in
  let held_gains = measure_held_gains env symbols store holds in
  let costs =
    List.map
      (fun (counter : Costs.counter) ->
        let gains, raw_measure = Lazy.force held_gains in
        let measure_gained =
          if counter.amortized then raw_measure
          else fun gain at -> Costs.make_potential_credit (raw_measure gain at)
        in
        let gains =
          if counter.amortized then
            List.filter_map
              (function
                | Whole_potential -> Some Whole_potential_deducted
                | No_gain -> Some No_gain
                | Potential_without_elements | Whole_potential_deducted -> None)
              gains
          else gains
        in
        let written =
          List.find_map
            (function
              | Mir.Cost cost
                when Costs.is_same_resource cost ~locals:store.locals counter
                     && Costs.classify_counting cost = counter.counting ->
                  Some cost
              | Mir.Cost _ | Invariant _ | Decreases _ -> None)
            clauses
        in
        let rule =
          match written with
          | Some written ->
              let gained_at_head =
                if List.mem Whole_potential gains && counter.counting <> Exactly then
                  Some (Symbols.fresh symbols "gained" Logic.Int)
                else None
              in
              Clause_bound { written; gained_at_head }
          | None ->
              Per_iteration
                (List.filter_map
                   (fun gain ->
                     if gain = Potential_without_elements && counter.counting = Exactly then None
                     else Some (gain, Symbols.fresh symbols "per" Logic.Int))
                   gains)
        in
        let is_conditional =
          match written with
          | Some w ->
              Conditions.find_obligation_condition
                (Conditions.decide env ~substitution:Types.no_substitution w.holds_when)
              <> Some []
          | None -> false
        in
        let holds_when =
          if is_conditional || Store.is_conditional_counter store counter then env.condition else []
        in
        { counter; entry = Store.lookup_spent store counter; rule; measure_gained; holds_when })
      (List.map fst store.costs.spent)
  in
  List.iter
    (fun cost ->
      match cost.rule with
      | Clause_bound { written; _ } ->
          oblige_clause vc runner ~source ~substitution entry cost written ~moment:On_entry
            ~since:Costs.zero
      | Per_iteration _ -> ())
    costs;
  {
    costs;
    mark = Symbols.mark symbols;
    recursive_costs_mark = Charges.count_recursive_costs_assumed tracker;
    changed;
  }

let declare_iterations vc (runner : Spec.runner) loop =
  if
    List.exists
      (fun cost -> match cost.rule with Per_iteration _ -> true | Clause_bound _ -> false)
      loop.costs
  then (
    let iterations = Symbols.fresh runner.symbols "iterations" Logic.Int in
    Vc.emit_assume vc (Logic.less_equal (Logic.int 0) iterations);
    Some iterations)
  else None

let enter_head vc (runner : Spec.runner) ~source ~substitution (head : Store.t) loop ~iterations =
  let iterations = Option.value iterations ~default:Costs.zero in
  let head =
    Store.set_spent head
      (List.map
         (fun cost -> (cost.counter, Symbols.fresh runner.symbols "spent" Logic.Int))
         loop.costs)
  in
  List.iter
    (fun cost ->
      let at_head = Store.lookup_spent head cost.counter in
      match cost.rule with
      | Clause_bound { written; gained_at_head } ->
          let since =
            Logic.add
              (Logic.subtract at_head cost.entry)
              (Option.value gained_at_head ~default:Costs.zero)
          in
          let ev = read_amount runner ~source ~substitution head written in
          Vc.emit_notes vc ev.notes;
          Vc.emit_assumes vc ev.assumptions;
          Vc.emit_assume vc (make_clause_bound cost.counter ~since ~amount:ev.term)
      | Per_iteration rules ->
          List.iter
            (fun (gain, per) ->
              Vc.emit_assume vc
                (make_count_bound ~counter:cost.counter
                   ~at:(Logic.add at_head (cost.measure_gained gain head))
                   ~bound:(Logic.add cost.entry (Logic.multiply iterations per))))
            rules)
    loop.costs;
  head

let is_written_in_home_package (env : Env.t) callee =
  match env.lookups.mir.find_form_origin callee with
  | Some (Written key, _) ->
      Path.compare_package (Path.locate_package key.path) (Path.locate_package env.home.path) = 0
  | Some (Inherited _, _) | None -> false

let explain_unbounded_iteration tracker (head : Store.t) (counter : Costs.counter) ~changed ~parts :
    Catalog.Prover.unbounded =
  let env = (Charges.runner tracker).env in
  let list_call_parts (call : Charges.call_amount) =
    if call.counter = counter then
      List.filter (fun p -> Costs.mentions_part ~part:p call.amount) parts
    else []
  in
  let calls = List.filter (fun c -> list_call_parts c <> []) (Charges.list_call_amounts tracker) in
  let unstated =
    List.fold_left
      (fun acc (c : Charges.call_amount) ->
        if c.states_cost || List.exists (Path.equal c.callee) acc then acc else acc @ [ c.callee ])
      [] calls
  in
  match (counter.resource, unstated, calls) with
  | Metric metric, _ :: _, _ ->
      Unstated_costs
        {
          metric;
          callees = unstated;
          editable = List.filter (is_written_in_home_package env) unstated;
          counts_units = counter.counting = Units;
        }
  | Metric metric, [], call :: _
    when counter.amortized && (not call.counts_potential)
         && List.exists Costs.mentions_potential (list_call_parts call) ->
      Uncounted_potential
        {
          metric;
          callee = call.callee;
          call = call.call;
          is_editable = is_written_in_home_package env call.callee;
        }
  | Metric _, [], call :: _ ->
      let call_parts = list_call_parts call in
      Changing_cost
        {
          is_amortized = List.exists Costs.mentions_potential call_parts;
          call = call.call;
          values =
            List.filter_map
              (fun part ->
                match find_changed_part env head part with
                | Some (_, term)
                  when List.exists (fun p -> Costs.mentions_part ~part:term p) call_parts ->
                    Some { Catalog.Prover.root = part.root_description; fields = part.fields }
                | _ -> None)
              changed;
        }
  | _ -> Unbounded_iteration

let check_iterations ~head_vc ~checks_vc tracker ~source ~substitution loop_at (head : Store.t)
    (loop : t) ~iterations ~iteration_bounds ~facts ~ends ~breaks : resolved =
  let runner = Charges.runner tracker in
  let location = Env.locate runner.env source loop_at in
  let exit_pairs = ends @ breaks in
  let frames = List.map snd exit_pairs in
  let varies = Symbols.mentions_fresh_since loop.mark in
  let assumes_recursive =
    Charges.count_recursive_costs_assumed tracker > loop.recursive_costs_mark
  in
  let constant_count =
    if assumes_recursive then None
    else
      Option.bind iterations (fun iterations ->
          List.find_map
            (fun bound ->
              match Logic.normalize_linear bound with
              | Logic.Integer count when Z.gt count Z.one -> Some (iterations, count)
              | _ -> None)
            iteration_bounds)
  in
  let resolved_costs =
    List.map
      (fun cost ->
        let measure_spent store =
          Costs.since
            ~start:(Store.lookup_spent head cost.counter)
            (Store.lookup_spent store cost.counter)
        in
        let spends_potential =
          List.exists (fun s -> Costs.mentions_potential (measure_spent s)) frames
        in
        let resolved_rule =
          match cost.rule with
          | Clause_bound { written; gained_at_head } ->
              let moves_in_potential () =
                let held_at_head =
                  Costs.list_potentials
                    (Logic.normalize_linear (cost.measure_gained Whole_potential head))
                in
                let is_moved_in term =
                  Costs.mentions_potential term && not (List.mem term held_at_head)
                in
                List.exists (fun s -> Costs.grows_with ~varies:is_moved_in (measure_spent s)) frames
              in
              let gain =
                if Option.is_none gained_at_head || not spends_potential then No_gain
                else if moves_in_potential () then Potential_without_elements
                else Whole_potential
              in
              Option.iter
                (fun gained ->
                  Vc.emit_assume head_vc (Logic.equal gained (cost.measure_gained gain head)))
                gained_at_head;
              let emit_exits moment exits =
                List.iter
                  (fun (guard, exit_store) ->
                    Vc.emit_scope checks_vc (fun inner ->
                        Vc.emit_guard inner guard;
                        oblige_clause inner runner ~source ~substitution exit_store cost written
                          ~moment
                          ~since:
                            (Logic.add
                               (Logic.subtract
                                  (Store.lookup_spent exit_store cost.counter)
                                  cost.entry)
                               (cost.measure_gained gain exit_store))))
                  exits
              in
              emit_exits Catalog.Prover.After_iteration ends;
              emit_exits Catalog.Prover.Where_left breaks;
              Resolved_clause { written; gain }
          | Per_iteration rules -> (
              let all_facts = facts @ List.map fst exit_pairs in
              let measure_most (gain, per) =
                let gained_before = cost.measure_gained gain head in
                let spent =
                  List.map
                    (fun store ->
                      let gained = Logic.subtract (cost.measure_gained gain store) gained_before in
                      if gain = No_gain then measure_spent store
                      else Logic.normalize_linear (Logic.add (measure_spent store) gained))
                    frames
                in
                let candidates =
                  if gain = Potential_without_elements then
                    List.map
                      (fun amt -> Logic.normalize_linear (Costs.take_potential_as_zero amt))
                      spent
                  else spent
                in
                let most =
                  match candidates with
                  | [] -> Costs.zero
                  | first :: rest -> List.fold_left Logic.larger first rest
                in
                (per, spent, most)
              in
              let rec find_bounded unbounded = function
                | [] -> Error unbounded
                | (gain, _) :: rest when gain <> No_gain && not spends_potential ->
                    find_bounded unbounded rest
                | ((gain, _) as rule) :: rest -> (
                    let per, spent, most = measure_most rule in
                    match Costs.find_cost_bound ~varies ~facts:all_facts most with
                    | Some bound -> Ok (gain, per, spent, bound)
                    | None ->
                        find_bounded
                          (if gain = Whole_potential_deducted then unbounded else most :: unbounded)
                          rest)
              in
              match find_bounded [] rules with
              | Ok (gain, per, spent, bound) ->
                  Vc.emit_assume head_vc (Logic.equal per bound);
                  let one_iteration_bound =
                    match constant_count with
                    | Some (iterations, count)
                      when cost.counter.counting = Units && gain = No_gain && not spends_potential
                      ->
                        let spent_at_head = Store.lookup_spent head cost.counter in
                        let b = Logic.add cost.entry (Logic.at_least_zero per) in
                        Vc.emit_assume head_vc
                          Logic.(
                            less_equal iterations (Integer count) ==> less_equal spent_at_head b);
                        Some { spent_at_head; bound = b }
                    | _ -> None
                  in
                  List.iter2
                    (fun (guard, _) spent ->
                      Vc.emit_scope checks_vc (fun inner ->
                          Vc.emit_guard inner guard;
                          Vc.emit_assert inner
                            (Vc.make_check ~holds_when:cost.holds_when location
                               Iteration_above_inferred_bound
                               (make_count_bound ~counter:cost.counter ~at:spent ~bound:per))))
                    exit_pairs spent;
                  Resolved_per_iteration { rules; one_iteration_bound }
              | Error unbounded ->
                  let parts =
                    match
                      List.map (Costs.list_unbounded_parts ~varies ~facts:all_facts) unbounded
                    with
                    | [] -> []
                    | first :: rest ->
                        List.filter (fun part -> List.for_all (List.mem part) rest) first
                  in
                  Vc.emit_assert checks_vc
                    (Vc.make_check ~holds_when:cost.holds_when location
                       (Unbounded_iteration_cost
                          (explain_unbounded_iteration tracker head cost.counter
                             ~changed:loop.changed ~parts))
                       (Logic.Boolean false));
                  Resolved_per_iteration { rules; one_iteration_bound = None })
        in
        { cost with rule = resolved_rule })
      loop.costs
  in
  { resolved_costs; mark = loop.mark; recursive_costs_mark = loop.recursive_costs_mark }

let leave vc tracker ~source ~substitution ~(clause_at : Store.t) (exit_ : Store.t)
    (loop : resolved) ~iterations ~most =
  let runner = Charges.runner tracker in
  let iterations = Option.value iterations ~default:Costs.zero in
  let assumes_recursive =
    Charges.count_recursive_costs_assumed tracker > loop.recursive_costs_mark
  in
  let spent =
    List.map
      (fun cost ->
        let at = Store.lookup_spent exit_ cost.counter in
        match cost.rule with
        | Resolved_clause { written; gain } ->
            let ev = read_amount runner ~source ~substitution clause_at written in
            Vc.emit_notes vc ev.notes;
            Vc.emit_assumes vc ev.assumptions;
            let counted =
              match cost.counter.counting with
              | Units when assumes_recursive -> Costs.bound ev.term
              | Units -> Costs.units ev.term
              | At_most -> Charges.declare_bounded_amount vc runner.symbols ev.term
              | Exactly -> ev.term
            in
            ( cost.counter,
              Logic.add
                (Logic.subtract (Logic.add cost.entry counted) (cost.measure_gained gain clause_at))
                (Costs.since ~start:(Store.lookup_spent clause_at cost.counter) at) )
        | Resolved_per_iteration { rules; one_iteration_bound } -> (
            List.iter
              (fun (gain, per) ->
                let banked = Logic.add at (cost.measure_gained gain exit_) in
                if cost.counter.counting <> Exactly then
                  List.iter
                    (fun bound_iters ->
                      Vc.emit_assume vc
                        Logic.(
                          conjunction
                            [
                              less_equal banked (add cost.entry (multiply iterations per));
                              less_equal (int 0) iterations;
                              less_equal iterations bound_iters;
                              less_equal (int 0) per;
                            ]
                          ==> less_equal banked (add cost.entry (multiply bound_iters per))))
                    most)
              rules;
            ( cost.counter,
              match one_iteration_bound with
              | Some { spent_at_head; bound } ->
                  Logic.add bound (Costs.since ~start:spent_at_head at)
              | None -> at )))
      loop.resolved_costs
  in
  Store.set_spent exit_ spent

let leave_counted vc tracker ~source ~substitution ~clause_at exit_ (loop : resolved) ~iterations
    ~most ~count ~facts =
  let varies = Symbols.mentions_fresh_since loop.mark in
  leave vc tracker ~source ~substitution ~clause_at exit_ loop ~iterations
    ~most:(most @ Costs.list_upper_bounds ~varies ~facts count)
