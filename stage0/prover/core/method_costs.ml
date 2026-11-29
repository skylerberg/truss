let is_plain (env : Env.t) ty =
  Interface.Impls.is_plain env.lookups.interface ~list_bounds:env.bounds ty

let find_integer_literal (formula : Mir.formula) =
  match formula.value with
  | { statements = []; value = Some (Immediate { value = Integer value; _ }) } -> Some value
  | _ -> None

let mentions_specification (formula : Mir.formula) predicate =
  let matched = ref false in
  let rec visit_block (block : Mir.block) =
    List.iter
      (fun (statement : Mir.statement) ->
        (match statement.kind with
        | Basic (Assign { value = Specification spec; _ }) when predicate spec -> matched := true
        | _ -> ());
        List.iter visit_block (Mir.list_nested_blocks statement))
      block.statements
  in
  visit_block formula.value;
  !matched

let is_static ~has_own_generics (amount : Mir.formula) =
  if has_own_generics then Option.is_some (find_integer_literal amount)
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
         (mentions_specification amount (function
           | Result | Entry _ | Visited | Final_result -> true
           | Identical _ | Applied _ | Method_cost _ | Map _ | Quantified _ -> false))

let find_static_bound (env : Env.t) ~eval_formula (metric : Language.Metric.t)
    (clauses : Contracts.clauses) ~has_own_generics ~substitution ~self_type =
  let counter = Costs.make_operand_counter metric in
  let substitution = Types.combine_substitutions substitution clauses.bindings in
  List.find_map
    (fun (cost : Mir.cost) ->
      if
        cost.amortized
        || (not (Costs.is_same_resource cost ~locals:Locals.empty counter))
        || Option.is_none
             (Conditions.find_obligation_condition
                (Conditions.decide env ~substitution cost.holds_when))
      then None
      else
        match (counter.counting, cost.bound) with
        | (Units, Order_of amount | (At_most | Exactly), (At_most amount | Exactly amount))
          when is_static ~has_own_generics amount -> (
            try
              let bound, _ =
                eval_formula ~source:clauses.callee ~substitution
                  ~self:(Some (self_type, Logic.Symbol (Symbols.make_variable "static.self")))
                  ~locals:[] ~result:None ~binders:[] amount
              in
              Some
                (match counter.counting with
                | Units -> Costs.reduce_constants bound
                | At_most | Exactly -> bound)
            with Env.Unsupported _ -> None)
        | (Units | At_most | Exactly), (Order_of _ | At_most _ | Exactly _) -> None)
    clauses.costs

let find_method_cost_bound (env : Env.t) (symbols : Symbols.t) ~eval_formula ~eval_body_cost
    (metric : Language.Metric.t) (method_ : Path.t) ~trait_arguments self_type =
  let holds ty = Potentials.may_hold_potential env symbols ty in
  let includes_created_potential = metric = Time in
  match method_ with
  | Method { owner = trait; name } -> (
      if Well_known.is Copyable trait then
        if is_plain env self_type && not (holds self_type) then
          Some (Vc.pure (Costs.least_amount (Metric metric)))
        else None
      else
        let reference : Types.trait_reference = { trait; trait_arguments; associated = [] } in
        match Encoding.find_impl env reference self_type with
        | Some (impl, substitution) -> (
            let path = Path.Method { owner = impl; name } in
            match Interface.Impls.read_signature env.lookups.interface path with
            | Some (signature : Types.signature) -> (
                let impl_generics =
                  match Interface.Definition.find_impl_interface env.lookups.interface impl with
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
                let creates_no_potential =
                  List.for_all
                    (fun (parameter : Types.parameter_info) ->
                      parameter.mode <> Language.Mode.Mut
                      || not
                           (holds
                              (Encoding.substitute_declared_type env substitution parameter.type_)))
                    signature.parameters
                  && (match signature.receiver with
                    | Some (Mut, ty) ->
                        not (holds (Encoding.substitute_declared_type env substitution ty))
                    | _ -> true)
                  &&
                  match signature.output with
                  | Returns ty ->
                      not (holds (Encoding.substitute_declared_type env substitution ty))
                  | Lends (_, part) ->
                      not (holds (Encoding.substitute_declared_type env substitution part))
                in
                let stated_bound =
                  if includes_created_potential && not creates_no_potential then None
                  else
                    Option.bind
                      (Contracts.find_method_contract env reference name
                         (Impl { impl; substitution }))
                      (fun contract ->
                        List.find_map
                          (fun (clauses : Contracts.clauses) ->
                            find_static_bound env ~eval_formula metric clauses ~has_own_generics
                              ~substitution:
                                (if clauses.inherited then
                                   Contracts.make_trait_substitution env.lookups reference self_type
                                 else substitution)
                              ~self_type)
                          (Contracts.list_clause_sets contract))
                in
                match (stated_bound, impl) with
                | Some bound, _ -> Some (Vc.pure bound)
                | None, Impl { trait = { path = trait; _ }; _ }
                  when (not has_own_generics)
                       && (Well_known.is Equal trait || Well_known.is Hash trait
                         || Well_known.is Ordered trait || Well_known.is Default trait) ->
                    eval_body_cost metric path signature ~substitution ~self_type
                | None, _ -> None)
            | None -> None)
        | None -> None)
  | _ -> None

let make_method_cost (metric : Language.Metric.t) (method_ : Path.t) ~trait_arguments self_type =
  Logic.Symbol (Logic.Symbol.Method_cost { metric; method_; trait_arguments; self_type })

let axioms_for_method_cost (env : Env.t) (symbols : Symbols.t) ~eval_formula ~eval_body_cost
    (metric : Language.Metric.t) (method_ : Path.t) ~trait_arguments self_type =
  let symbol = Logic.Symbol.Method_cost { metric; method_; trait_arguments; self_type } in
  let least = Costs.least_amount (Metric metric) in
  let lower_bound = Logic.less_equal least (Logic.Symbol symbol) in
  match
    find_method_cost_bound env symbols ~eval_formula ~eval_body_cost metric method_ ~trait_arguments
      self_type
  with
  | Some (ev : Vc.evaluated) ->
      ( lower_bound
        :: Logic.less_equal (Logic.Symbol symbol) (Logic.larger ev.term least)
        :: ev.assumptions,
        ev.notes,
        false )
  | None -> ([ lower_bound ], [], true)

let compute_method_cost (metric : Language.Metric.t) (callee : Callee.t) =
  match callee.target with
  | Definition { trait_method = Some { trait; name; self_type; _ }; _ } ->
      make_method_cost metric
        (Path.Method { owner = trait.trait; name })
        ~trait_arguments:trait.trait_arguments self_type
  | Definition _ | Function_value | Intrinsic _ ->
      Env.raise_unsupported Whole_definition (Metric_of_non_trait_method metric)

let has_method_cost (env : Env.t) (definition : Callee.definition) =
  match definition.trait_method with
  | Some { evidence = Bound; _ } -> true
  | Some { evidence = Impl _ | Derived_for_view _; _ } -> (
      match Interface.Impls.read_signature env.lookups.interface definition.path with
      | Some (signature : Types.signature) -> Types.terminates signature.uses
      | None -> true)
  | None -> false

let make_callback_cost (metric : Language.Metric.t) (ty : Types.ty) term =
  let stated_by_type =
    match ty with
    | Types.Function { costs; _ } -> Costs.find_stated_operand costs metric
    | _ -> None
  in
  match stated_by_type with
  | Some stated -> stated
  | None ->
      let sort = Encoding.sort_of ty in
      Logic.Apply (Logic.Symbol.Callback_cost { metric; sort }, [ term ])

let axioms_for_callback_cost (env : Env.t) ~find_lambda_cost (metric : Language.Metric.t)
    (sort : Logic.sort) term : Logic.term list =
  let symbol = Logic.Symbol.Callback_cost { metric; sort } in
  let cost = Logic.Apply (symbol, [ term ]) in
  let least = Costs.least_amount (Metric metric) in
  let stated_by_signature =
    match term with
    | Logic.Symbol (Function_value { callee; _ }) ->
        Option.bind (Interface.Impls.read_signature env.lookups.interface callee)
          (fun (signature : Types.signature) -> Costs.find_stated_operand signature.costs metric)
    | _ -> None
  in
  let known_cost =
    match stated_by_signature with
    | Some _ as stated -> stated
    | None -> find_lambda_cost term metric
  in
  match known_cost with
  | None -> [ Logic.less_equal least cost ]
  | Some value -> [ Logic.equal cost (Logic.larger least value) ]
