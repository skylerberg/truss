type call_amount = {
  call : Catalog.Prover.quoted;
  callee : Path.t;
  states_cost : bool;
  counter : Costs.counter;
  amount : Logic.term;
}

type private_state = { mutable call_amounts : call_amount list }

let private_state = Private_state.make_key (fun () -> { call_amounts = [] })
let list_call_amounts query = List.rev (Query.read_private_state query private_state).call_amounts

let is_plain (environment : State.environment) ty =
  Interface.Impls.is_plain environment.lookups.interface ~list_bounds:environment.bounds ty

let declare_bounded_amount (symbolic_state : State.symbolic_state) bound =
  let amount = Facts.declare_fresh symbolic_state "spent" Logic.Int in
  Facts.assume symbolic_state Logic.(less_equal (int 0) amount &&& less_equal amount bound);
  amount

let compute_amount_within (symbolic_state : State.symbolic_state) (counter : Costs.counter) bound =
  match counter.counting with
  | Units -> bound
  | At_most | Exactly -> declare_bounded_amount symbolic_state bound

let compute_promised_amount (symbolic_state : State.symbolic_state) (counter : Costs.counter)
    (bound : Mir.bound) ~evaluate ~is_recursive_call ~exact_target =
  match (bound, counter.counting) with
  | Order_of amount, Units ->
      let amount = evaluate amount in
      if is_recursive_call then
        let hypothesis = Logic.at_least_zero (Costs.bound amount) in
        if counter.resource = Metric Time then Logic.add hypothesis (Logic.int 1) else hypothesis
      else Costs.units (Costs.reduce_constants amount)
  | (At_most amount | Exactly amount), Units -> Logic.at_least_zero (evaluate amount)
  | At_most amount, (At_most | Exactly) -> declare_bounded_amount symbolic_state (evaluate amount)
  | Exactly amount, (At_most | Exactly) ->
      let amount = evaluate amount in
      if exact_target then amount else declare_bounded_amount symbolic_state amount
  | Order_of _, _ -> Counters.declare_unknown_amount symbolic_state counter

let make_may_be_target (symbolic_state : State.symbolic_state) term ty target =
  if term = target then Logic.Boolean true
  else
    match Cost_promises.find_call_target symbolic_state.query target with
    | Some local -> (
        match (ty, Encoding.find_local_type symbolic_state (Core_local local)) with
        | Types.Function _, Some target_type when Encoding.sort_of ty = Encoding.sort_of target_type
          ->
            Logic.equal term target
        | _ -> Logic.Boolean false)
    | None -> Logic.Boolean false

let lambda_captures_target (query : Query.t) lambda target =
  match
    (Counters.find_lambda_captures query lambda, Cost_promises.find_call_target query target)
  with
  | Some captured, Some local -> List.mem local captured
  | _ -> false

let make_reach_formula (symbolic_state : State.symbolic_state) (values : State.passed list) term =
  Logic.disjunction
    (List.map
       (fun (passed : State.passed) ->
         if lambda_captures_target symbolic_state.query passed.term term then Logic.Boolean true
         else make_may_be_target symbolic_state passed.term passed.type_ term)
       values)

type capability_reach = Not_reached | Reached_directly | Reached_through_providers

let join_reach first second =
  match (first, second) with
  | Reached_through_providers, _ | _, Reached_through_providers -> Reached_through_providers
  | Reached_directly, _ | _, Reached_directly -> Reached_directly
  | Not_reached, Not_reached -> Not_reached

let list_providers (enclosing : Mir.provided list list) =
  let rec list = function
    | [] -> []
    | block :: outer ->
        List.map
          (fun provider -> (provider, outer))
          (List.concat_map (fun (provided : Mir.provided) -> provided.provides) block)
        @ list outer
  in
  list enclosing

let find_capability_reach (symbolic_state : State.symbolic_state) ~(uses : Types.capability_set)
    capability =
  let rec reach enclosing uses =
    let providers = list_providers enclosing in
    let find_provider used =
      List.find_opt
        (fun ((provider : Mir.provided_capability), _) -> Path.equal provider.capability used)
        providers
    in
    let reach_through ((provider : Mir.provided_capability), outer) =
      match
        Interface.Definition.find_impl_interface symbolic_state.environment.lookups.interface
          provider.impl
      with
      | Some impl ->
          if
            reach outer (Types.substitute_capabilities provider.arguments impl.impl_uses)
            = Not_reached
          then Not_reached
          else Reached_through_providers
      | None -> Facts.raise_bug "the provided `%s` has no interface" (Path.show provider.impl)
    in
    List.fold_left
      (fun reached (used : Types.capability) ->
        join_reach reached
          (match used with
          | Built_in _ ->
              if used = Types.make_capability capability then Reached_directly else Not_reached
          | Capability path -> (
              match find_provider path with
              | Some provider -> reach_through provider
              | None -> if Path.equal path capability then Reached_directly else Not_reached)
          | Capability_parameter _ | Capability_projection _ | Capability_variable _ ->
              List.fold_left
                (fun reached provider -> join_reach reached (reach_through provider))
                (match find_provider capability with
                | Some _ -> Not_reached
                | None -> Reached_directly)
                providers
          | Capability_error _ -> Facts.raise_bug "the prover reads a capability with an error"
          | Capability_unless _ | Capability_unless_values _ ->
              Facts.raise_bug "a capability's base has a condition"))
      Not_reached
      (List.map Types.find_base (Types.list_capabilities uses))
  in
  reach symbolic_state.provided uses

let compute_capability_amount (symbolic_state : State.symbolic_state) ~uses capability counter
    ~direct =
  match find_capability_reach symbolic_state ~uses capability with
  | Not_reached -> Costs.zero
  | Reached_through_providers -> Counters.declare_unknown_amount symbolic_state counter
  | Reached_directly -> direct ()

let passes_lambda_assuming_recursive_costs (query : Query.t) (values : State.passed list) =
  List.exists
    (fun (passed : State.passed) -> Counters.assumes_recursive_costs query passed.term)
    values

let compute_callee_amount ?(method_cost : (Language.Metric.t -> Logic.term) option)
    ?capability_method ?(is_recursive = false) ?(clauses : State.clauses list = []) ?bind_state
    (query : Query.t) (after : State.symbolic_state) ~uses ~(values : State.passed list)
    (counter : Costs.counter) =
  let unknown () = Counters.declare_unknown_amount after counter in
  match (capability_method, counter.resource) with
  | Some (capability, name), Calls (Capability counted | Capability_method (counted, _)) ->
      compute_capability_amount after ~uses counted counter ~direct:(fun () ->
          match counter.resource with
          | _ when not (Path.equal counted capability) -> unknown ()
          | Calls (Capability_method (_, method_)) when method_ <> name -> Costs.zero
          | Calls _ | Metric _ -> Logic.int 1)
  | Some _, Calls (Through _) -> Costs.zero
  | _ -> (
      if is_recursive && counter.counting = Units then Counters.note_recursive_cost_assumed query;
      let is_recursive_call =
        is_recursive && counter.counting = Units && Cost_promises.is_bounded query counter
      in
      let bind_state = Option.value bind_state ~default:(fun _ -> after) in
      let list_matching_costs (clauses : State.clauses) =
        let symbolic_state = bind_state clauses in
        let all_costs =
          if counter.counting = Units then clauses.costs @ clauses.expected_costs else clauses.costs
        in
        List.filter_map
          (fun (cost : Mir.cost) ->
            if Costs.is_same_resource cost ~locals:symbolic_state.locals counter then
              Some (symbolic_state, cost)
            else None)
          all_costs
      in
      let compute_amount ((symbolic_state : State.symbolic_state), (cost : Mir.cost)) =
        let exact_target =
          match (cost.resource, counter.resource) with
          | Calls (Capability _), Calls (Capability_method _) -> false
          | _ -> true
        in
        compute_promised_amount after counter cost.bound
          ~evaluate:(fun amount -> snd (Validity.read_specification symbolic_state amount))
          ~is_recursive_call ~exact_target
      in
      let find_first_clauses () =
        List.find_map
          (fun clauses -> match list_matching_costs clauses with [] -> None | costs -> Some costs)
          clauses
      in
      if
        counter.counting = Units && (not is_recursive_call)
        && passes_lambda_assuming_recursive_costs query values
      then unknown ()
      else
        match counter.resource with
        | Calls (Capability capability | Capability_method (capability, _)) ->
            compute_capability_amount after ~uses capability counter ~direct:(fun () ->
                match find_first_clauses () with
                | Some (clause :: _) -> compute_amount clause
                | Some [] | None -> unknown ())
        | Calls (Through term) -> (
            match make_reach_formula after values term with
            | Logic.Boolean false -> Costs.zero
            | reaches -> (
                let receiving =
                  List.filter_map
                    (fun (passed : State.passed) ->
                      if passed.term = term then Some passed.position else None)
                    values
                in
                let captured =
                  List.exists
                    (fun (passed : State.passed) -> lambda_captures_target query passed.term term)
                    values
                in
                match find_first_clauses () with
                | Some clauses
                  when (not captured)
                       && List.length clauses >= List.length receiving
                       && receiving <> [] ->
                    List.fold_left
                      (fun total clause -> Logic.add total (compute_amount clause))
                      Costs.zero clauses
                | _ -> Costs.make_conditional_amount reaches (unknown ())))
        | Metric _ -> (
            match find_first_clauses () with
            | Some (clause :: rest) ->
                List.fold_left
                  (fun least clause -> Logic.smaller least (compute_amount clause))
                  (compute_amount clause) rest
            | Some [] | None -> (
                match (method_cost, counter.resource, counter.counting) with
                | Some compute_cost, Metric Time, Units ->
                    Logic.add (compute_cost Time) (Logic.int 1)
                | Some compute_cost, Metric ((Allocations | Allocated_bytes) as metric), _ ->
                    compute_amount_within after counter (compute_cost metric)
                | _ -> unknown ())))

let compute_intrinsic_amount (symbolic_state : State.symbolic_state) operation
    (values : State.passed list) (counter : Costs.counter) =
  let cost = Intrinsic.classify_cost operation in
  let unknown () = Counters.declare_unknown_amount symbolic_state counter in
  match counter.resource with
  | Metric Time -> (
      match (cost.time, counter.counting) with
      | Constant_time, _ -> Costs.zero
      | Linear_in position, Units -> (
          match
            Option.bind
              (List.find_opt (fun (passed : State.passed) -> passed.position = position) values)
              (fun passed ->
                Option.map
                  (fun element -> (element, passed.term))
                  (Encoding.find_storage_element passed.type_))
          with
          | Some (element, term) ->
              Models.make_sequence_length element
                (Intrinsics.make_buffer_model Storage element term)
          | None -> unknown ())
      | (Linear_in _ | Unbounded_time), _ -> unknown ())
  | Metric (Allocations | Allocated_bytes) -> (
      match cost.allocations with No_allocations -> Costs.zero | Unknown_allocations -> unknown ())
  | Calls _ -> Costs.zero

let make_callback_cost (symbolic_state : State.symbolic_state) (metric : Language.Metric.t)
    (ty : Types.ty) term =
  let stated_by_type =
    match ty with
    | Types.Function { costs; _ } -> Costs.find_stated_operand costs metric
    | _ -> None
  in
  match stated_by_type with
  | Some stated -> stated
  | None ->
      let sort = Encoding.sort_of ty in
      let symbol = Logic.Symbol.Callback_cost { metric; sort } in
      let cost = Logic.Apply (symbol, [ term ]) in
      let least = Costs.least_amount (Metric metric) in
      let stated_by_its_signature =
        match term with
        | Logic.Symbol (Function_value { callee; _ }) ->
            Option.bind (Contracts.read_signature symbolic_state.environment callee)
              (fun (signature : Types.signature) ->
                Costs.find_stated_operand signature.costs metric)
        | _ -> None
      in
      let known_cost =
        match stated_by_its_signature with
        | Some _ as stated -> stated
        | None -> Counters.read_lambda_cost symbolic_state.query term metric
      in
      (match known_cost with
      | None ->
          Facts.add_theorem symbolic_state ~because:(Specifies cost) (Logic.less_equal least cost)
      | Some value -> Facts.define symbolic_state cost (Logic.larger least value));
      cost

let compute_function_value_amount (symbolic_state : State.symbolic_state) ~location
    (function_type : Types.function_type) callee_term ~values (counter : Costs.counter) =
  let compute_call_amount metric =
    let make_cost () =
      make_callback_cost symbolic_state metric (Types.Function function_type) callee_term
    in
    match (Costs.list_stated_bounds function_type.costs metric, counter.counting) with
    | Order_of :: _, Units -> Logic.int 1
    | Exactly_cost amount :: _, (At_most | Exactly) -> Logic.Integer amount
    | _, (Units | At_most) -> compute_amount_within symbolic_state counter (make_cost ())
    | _, Exactly ->
        let cost = make_cost () in
        if cost <> Costs.zero then
          Obligations.oblige
            ~holds_when:(Counters.read_condition symbolic_state counter)
            symbolic_state location
            (Upper_bound_in_exact_cost { metric; call = { at = location; callee = None } })
            (Logic.equal cost Costs.zero);
        cost
  in
  match counter.resource with
  | _
    when counter.counting = Units
         && passes_lambda_assuming_recursive_costs symbolic_state.query values ->
      Counters.declare_unknown_amount symbolic_state counter
  | Metric metric -> compute_call_amount metric
  | Calls (Through term) ->
      if lambda_captures_target symbolic_state.query callee_term term then
        Counters.declare_unknown_amount symbolic_state counter
      else
        Costs.make_conditional_amount
          (make_may_be_target symbolic_state callee_term (Types.Function function_type) term)
          (Logic.int 1)
  | Calls (Capability capability | Capability_method (capability, _)) ->
      compute_capability_amount symbolic_state ~uses:function_type.uses capability counter
        ~direct:(fun () -> Counters.declare_unknown_amount symbolic_state counter)

let is_indirect (environment : State.environment) (ty : Types.ty) variant =
  match (ty, variant) with
  | Types.Named { path; _ }, Some variant -> (
      match Interface.Definition.find_interface environment.lookups.interface path with
      | Some (Interface.Environment.Type_interface { shape = Sum variants; _ }) ->
          List.exists
            (fun (written : Types.variant) -> written.variant_name = variant && written.indirect)
            variants
      | _ -> false)
  | _ -> false

let compute_construction_amount (environment : State.environment) (ty : Types.ty) variant
    (counter : Costs.counter) =
  match counter.resource with
  | Metric (Allocations | Allocated_bytes) when not (is_indirect environment ty variant) ->
      Costs.zero
  | Metric Allocations -> Logic.int 1
  | Metric Allocated_bytes when counter.counting = Units -> Logic.int 1
  | Metric Allocated_bytes -> Logic.Symbol (Logic.Symbol.Block_bytes { type_ = ty; variant })
  | Metric Time | Calls _ -> Costs.zero

let make_static_state (symbolic_state : State.symbolic_state) source ~substitution =
  State.make_clause_state (State.enter_top_level symbolic_state) source ~substitution

let is_static ~has_own_generics (amount : Mir.formula) =
  if has_own_generics then Option.is_some (Contracts.find_integer_literal amount)
  else
    let reads_a_parameter = ref false in
    Mir.iter_formula_places
      (fun _ (place : Mir.place) ->
        match place.root with
        | Local local when List.mem local amount.parameters -> reads_a_parameter := true
        | Local _ | Constant _ | Literal _ -> ())
      amount;
    (not !reads_a_parameter)
    && not
         (Contracts.mentions_specification amount (function
           | Result | Entry _ | Visited | Final_result | Ghost _ -> true
           | Identical _ | Applied _ | Method_cost _ | Map _ | Quantified _ | Ghost_call _ -> false))

let find_static_bound (symbolic_state : State.symbolic_state) (metric : Language.Metric.t)
    (clauses : State.clauses) ~has_own_generics ~substitution =
  let counter = Costs.make_operand_counter metric in
  let substitution = Types.combine_substitutions substitution clauses.bindings in
  let all_costs =
    if counter.counting = Units then clauses.costs @ clauses.expected_costs else clauses.costs
  in
  List.find_map
    (fun (cost : Mir.cost) ->
      if
        (not (Costs.is_same_resource cost ~locals:Locals.empty counter))
        || not
             (Conditions.holds_here symbolic_state.environment symbolic_state.query ~substitution
                cost.holds_when)
      then None
      else
        match (counter.counting, cost.bound) with
        | (Units, Order_of amount | (At_most | Exactly), (At_most amount | Exactly amount))
          when is_static ~has_own_generics amount ->
            let bound =
              snd
                (Validity.read_specification
                   (make_static_state symbolic_state clauses.callee ~substitution)
                   amount)
            in
            if Query.mentions_hidden_field symbolic_state.query bound then None
            else
              Some
                (match counter.counting with
                | Units -> Costs.reduce_constants bound
                | At_most | Exactly -> bound)
        | (Units | At_most | Exactly), (Order_of _ | At_most _ | Exactly _) -> None)
    all_costs

let rec drop_parameter_branches parameter_symbols (term : Logic.term) =
  if not (Logic.mentions parameter_symbols term) then Some term
  else
    match term with
    | Logic.Operation (((Add | Subtract | Multiply | Negate) as operation), arguments) ->
        let bounded = List.filter_map (drop_parameter_branches parameter_symbols) arguments in
        if List.length bounded = List.length arguments then
          Some (Logic.Operation (operation, bounded))
        else None
    | Logic.Operation (Ite, [ _; left; right ]) -> (
        match
          ( drop_parameter_branches parameter_symbols left,
            drop_parameter_branches parameter_symbols right )
        with
        | Some left, Some right -> Some (Logic.larger left right)
        | _ -> None)
    | _ -> None

let find_body_cost (symbolic_state : State.symbolic_state) (metric : Language.Metric.t) path
    (signature : Types.signature) ~substitution =
  let has_mut_parameter =
    (match signature.receiver with Some (Language.Mode.Mut, _) -> true | _ -> false)
    || List.exists
         (fun (parameter : Types.parameter_info) -> parameter.mode = Language.Mode.Mut)
         signature.parameters
  in
  match
    ( has_mut_parameter || symbolic_state.environment.lookups.list_recursion_group path <> [],
      signature.output,
      Contracts.find_source symbolic_state.environment.lookups path,
      Mir.read_code symbolic_state.environment.lookups.mir path )
  with
  | false, Types.Returns declared_output, Some (source, _, _), Some { form = code; _ } -> (
      let counter = Costs.make_operand_counter metric in
      let base = make_static_state symbolic_state source ~substitution in
      let result_type = Types.substitute_erased substitution declared_output in
      let start, parameter_symbols =
        List.fold_left
          (fun (inside, parameter_symbols) parameter ->
            match code.body.locals.(parameter) with
            | { kind = Source { local; _ }; type_; _ } ->
                let ty = Types.substitute_erased substitution type_ in
                let term = Encoding.arrive inside "parameter" ty in
                Validity.assume_valid inside ty term;
                let inside = State.bind inside (Core_local local) ty term
                and parameter_symbols =
                  match term with
                  | Logic.Symbol symbol -> symbol :: parameter_symbols
                  | _ -> parameter_symbols
                in
                (inside, parameter_symbols)
            | { kind = Temporary | Lent _; _ } -> (inside, parameter_symbols))
          (base, []) code.body.parameters
      in
      let start =
        State.set_costs ~conditional_counters:[] (State.snapshot_entry start)
          [ (counter, Costs.zero) ]
      in
      let find_spent () =
        match
          Lambdas.run_lambda_body
            (Ghost_state.enter ~obliges_witnesses:false start code)
            ~lambdas:code.lambdas code.body ~type_:result_type
        with
        | Some (finished, _) ->
            Option.bind (List.assoc_opt counter finished.spent) (fun spent ->
                Option.map
                  (fun bound ->
                    match counter.counting with
                    | Units -> Costs.reduce_constants bound
                    | At_most | Exactly -> bound)
                  (drop_parameter_branches parameter_symbols spent))
        | None -> None
      in
      match find_spent () with
      | Some bound when Query.mentions_hidden_field symbolic_state.query bound -> None
      | spent -> spent)
  | _ -> None

let find_method_cost_bound (symbolic_state : State.symbolic_state) (metric : Language.Metric.t)
    (method_ : Path.t) ~trait_arguments self_type =
  match method_ with
  | Method { owner = trait; name } -> (
      if Well_known.is Copyable trait then
        if is_plain symbolic_state.environment self_type then
          Some (Costs.least_amount (Metric metric))
        else None
      else
        let reference : Types.trait_reference = { trait; trait_arguments; associated = [] } in
        match Encoding.find_impl symbolic_state.environment reference self_type with
        | Some (impl, substitution) -> (
            let path = Path.Method { owner = impl; name } in
            match Contracts.read_signature symbolic_state.environment path with
            | Some (signature : Types.signature) -> (
                let impl_generics =
                  match
                    Interface.Definition.find_impl_interface
                      symbolic_state.environment.lookups.interface impl
                  with
                  | Some interface -> interface.impl_generics
                  | None -> []
                in
                let has_own_generics =
                  signature.capability_parameters <> []
                  || List.exists
                       (fun (generic : Types.generic) ->
                         not
                           (List.exists
                              (fun (impl_generic : Types.generic) ->
                                impl_generic.generic = generic.generic)
                              impl_generics))
                       signature.generics
                in
                let stated_bound =
                  Option.bind
                    (Contracts.find_method_contract symbolic_state.environment reference name
                       (Impl { impl; substitution }))
                    (fun contract ->
                      List.find_map
                        (fun (clauses : State.clauses) ->
                          find_static_bound symbolic_state metric clauses ~has_own_generics
                            ~substitution:
                              (if clauses.inherited then
                                 Contracts.make_trait_substitution
                                   symbolic_state.environment.lookups reference self_type
                               else substitution))
                        (Contracts.list_clause_sets contract))
                in
                match (stated_bound, impl) with
                | Some bound, _ -> Some bound
                | None, Impl { trait = { path = trait; _ }; _ }
                  when (not has_own_generics)
                       && (Well_known.is Equal trait || Well_known.is Hash trait
                         || Well_known.is Ordered trait || Well_known.is Default trait) ->
                    find_body_cost symbolic_state metric path signature ~substitution
                | None, _ -> None)
            | None -> None)
        | None -> None)
  | _ -> None

let make_method_cost (symbolic_state : State.symbolic_state) (metric : Language.Metric.t)
    (method_ : Path.t) ~trait_arguments self_type =
  let symbol = Logic.Symbol.Method_cost { metric; method_; trait_arguments; self_type } in
  Facts.run_once_at_top_level symbolic_state (Method_cost_bound symbol) (fun top_level ->
      let least = Costs.least_amount (Metric metric) in
      Query.add_theorem top_level.query ~because:(Specifies (Logic.Symbol symbol))
        (Logic.less_equal least (Logic.Symbol symbol));
      match find_method_cost_bound top_level metric method_ ~trait_arguments self_type with
      | Some bound ->
          Query.add_theorem top_level.query ~because:Generalizes_an_execution
            (Logic.less_equal (Logic.Symbol symbol) (Logic.larger bound least))
      | None -> Counters.note_unbounded_method_cost top_level.query symbol method_ ~self_type);
  Logic.Symbol symbol

let compute_method_cost (symbolic_state : State.symbolic_state) (metric : Language.Metric.t)
    (callee : Callee.t) =
  match callee.target with
  | Definition { trait_method = Some { trait; name; self_type; _ }; _ } ->
      make_method_cost symbolic_state metric
        (Path.Method { owner = trait.trait; name })
        ~trait_arguments:trait.trait_arguments self_type
  | Definition _ | Function_value | Intrinsic _ ->
      Facts.raise_unsupported Whole_definition (Metric_of_non_trait_method metric)

let has_method_cost (environment : State.environment) (definition : Callee.definition) =
  match definition.trait_method with
  | Some { evidence = Bound | Derived_for_tuple _; _ } -> true
  | Some { evidence = Impl _ | Derived_for_view _; _ } -> (
      match Contracts.read_signature environment definition.path with
      | Some (signature : Types.signature) -> Types.terminates signature.uses
      | None -> true)
  | None -> false

let find_sequence_model (environment : State.environment) (query : Query.t) (ty : Types.ty) =
  match Encoding.find_storage_element ty with
  | Some element -> Some (element, fun term -> Intrinsics.make_buffer_model Storage element term)
  | None -> (
      match ty with
      | Types.Named { path; arguments = [ Types.Type element; Types.Value _ ] }
        when Well_known.find_builtin_type path = Some Array ->
          Option.map
            (fun model_of -> (element, model_of))
            (Models.find_model_function environment query ty
               ~model:(Encoding.make_sequence_type element))
      | _ ->
          Option.bind (Encoding.find_storage_wrapper ~visible_only:false environment ty)
            (fun (_, _, element) ->
              Option.map
                (fun model_of -> (element, model_of))
                (Models.find_model_function environment query ty
                   ~model:(Encoding.make_sequence_type element))))

let spend_copy ?literal (symbolic_state : State.symbolic_state) ~(declared : Types.ty) term =
  let ty = Types.erase_views declared in
  let literal =
    match (literal, ty) with
    | Some (Language.Literal.Elements _), Types.Named { arguments = [ Types.Type element ]; _ }
      when not (is_plain symbolic_state.environment element) ->
        None
    | literal, _ -> literal
  in
  if symbolic_state.spent = [] || is_plain symbolic_state.environment ty then symbolic_state
  else
    let declare_copy_cost_of metric copied =
      make_method_cost symbolic_state metric
        (Well_known.make_method_path Copyable_copy)
        ~trait_arguments:[] copied
    in
    let declare_copy_cost metric = declare_copy_cost_of metric ty in
    let compute_elements_cost metric =
      Option.map
        (fun (element, model_of) ->
          let declared_element =
            match Types.strip_view declared with
            | Types.Named { arguments = Types.Type declared_element :: _; _ }
              when Types.equal (Types.erase_views declared_element) element ->
                declared_element
            | _ -> element
          in
          let per_element =
            if is_plain symbolic_state.environment declared_element then
              Costs.least_amount (Metric metric)
            else declare_copy_cost_of metric element
          in
          Logic.multiply (Models.make_sequence_length element (model_of term)) per_element)
        (find_sequence_model symbolic_state.environment symbolic_state.query ty)
    in
    Counters.spend symbolic_state (fun (counter : Costs.counter) ->
        let make_unknown () = Counters.declare_unknown_amount symbolic_state counter in
        match (literal, counter.resource, counter.counting) with
        | None, Metric Time, Units -> (
            match compute_elements_cost Time with
            | Some cost -> Logic.add cost (Logic.int 1)
            | None -> Logic.add (declare_copy_cost Time) (Logic.int 1))
        | Some _, Metric Time, Units -> Logic.int 1
        | Some literal, Metric (Allocations | Allocated_bytes), Units
        | Some literal, Metric Allocations, _ ->
            Logic.int (match literal with Text "" | Elements [] -> 0 | Text _ | Elements _ -> 1)
        | Some (Text text), Metric Allocated_bytes, (At_most | Exactly) ->
            Logic.int (String.length text)
        | Some (Elements _), Metric Allocated_bytes, (At_most | Exactly) -> make_unknown ()
        | Some _, Calls _, _ -> Costs.zero
        | None, Metric Allocations, _ ->
            let cost =
              match compute_elements_cost Allocations with
              | Some cost -> Logic.add cost (Logic.int 1)
              | None -> declare_copy_cost Allocations
            in
            compute_amount_within symbolic_state counter cost
        | None, Metric Allocated_bytes, _ ->
            compute_amount_within symbolic_state counter (declare_copy_cost Allocated_bytes)
        | _, Metric Time, (At_most | Exactly) | None, Calls _, _ -> make_unknown ())

let spend_wait_for_tasks (symbolic_state : State.symbolic_state) =
  Counters.spend symbolic_state (fun (counter : Costs.counter) ->
      match counter.resource with
      | Metric Time -> Counters.declare_unknown_amount symbolic_state counter
      | Metric (Allocations | Allocated_bytes) | Calls _ -> Costs.zero)

let spend_contract_call (after : State.symbolic_state) (site : Invocation.site) (callee : Callee.t)
    (definition : Callee.definition) (contract : State.contract) (values : State.passed list)
    ~is_recursive ~bind_state =
  let declared_clauses = Contracts.list_clause_sets contract in
  let method_cost =
    lazy
      (if has_method_cost after.environment definition then
         Some (fun metric -> compute_method_cost after metric callee)
       else None)
  in
  let list_metric_costs metric =
    List.concat_map
      (fun (clauses : State.clauses) ->
        List.filter
          (fun (cost : Mir.cost) -> cost.resource = Metric metric)
          (clauses.costs @ clauses.expected_costs))
      declared_clauses
  in
  let note_amount (counter : Costs.counter) amount =
    match counter.resource with
    | Metric metric when Facts.is_home after ->
        let private_state = Query.read_private_state after.query private_state in
        private_state.call_amounts <-
          {
            call = Facts.quote after.source site.origin;
            callee = definition.path;
            states_cost = Option.is_some (Lazy.force method_cost) || list_metric_costs metric <> [];
            counter;
            amount;
          }
          :: private_state.call_amounts
    | Metric _ | Calls _ -> ()
  in
  Counters.spend after ~note:note_amount (fun counter ->
      compute_callee_amount ?method_cost:(Lazy.force method_cost)
        ?capability_method:definition.capability_method ~is_recursive ~clauses:declared_clauses
        ~bind_state after.query after ~uses:callee.uses ~values counter)

let spend_call_without_a_contract (symbolic_state : State.symbolic_state) (callee : Callee.t) values
    =
  let capability_method =
    match callee.target with
    | Definition { capability_method; _ } -> capability_method
    | Function_value | Intrinsic _ -> None
  in
  Counters.spend symbolic_state
    (compute_callee_amount ?capability_method symbolic_state.query symbolic_state ~uses:callee.uses
       ~values)

let spend_indirect_call ~(after : State.symbolic_state) ~location function_type called values =
  Counters.spend after (compute_function_value_amount after ~location function_type called ~values)

let spend_intrinsic (symbolic_state : State.symbolic_state) operation values =
  Counters.spend symbolic_state (compute_intrinsic_amount symbolic_state operation values)
