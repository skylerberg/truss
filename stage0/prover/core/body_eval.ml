let eval_initializer (runner : Spec.runner) ~source ~substitution (code : Mir.t) =
  try
    let init_runner =
      { runner with induction_bound = None; find_induction_premise = None; check_spec_call = None }
    in
    let vc, out =
      Vc.build (fun builder ->
          Lower.lower_body builder init_runner ~lambda_costs:(Charges.create_lambda_costs ())
            ~source ~substitution ~is_ghost:false ~lambdas:code.lambdas ~termination:None
            Store.empty code.body)
    in
    Option.map (Vc.flatten_to_evaluated vc) (Places.merge_return_values out.exits.returns)
  with Env.Unsupported _ -> None

let rec drop_parameter_branches parameter_symbols (term : Logic.term) =
  if not (Logic.mentions parameter_symbols term) then Some term
  else
    match term with
    | Logic.Operation (((Add | Subtract | Multiply | Negate) as op), args) ->
        let bounded = List.filter_map (drop_parameter_branches parameter_symbols) args in
        if List.length bounded = List.length args then Some (Logic.Operation (op, bounded))
        else None
    | Logic.Operation (Ite, [ _; left; right ]) -> (
        match
          ( drop_parameter_branches parameter_symbols left,
            drop_parameter_branches parameter_symbols right )
        with
        | Some left_bound, Some right_bound -> Some (Logic.larger left_bound right_bound)
        | _ -> None)
    | _ -> None

let eval_body_cost (runner : Spec.runner) metric path (signature : Types.signature) ~substitution
    ~self_type:_ =
  let env = runner.env in
  let has_mut =
    (match signature.receiver with Some (Language.Mode.Mut, _) -> true | _ -> false)
    || List.exists
         (fun (param : Types.parameter_info) -> param.mode = Language.Mode.Mut)
         signature.parameters
  in
  match
    ( has_mut || env.lookups.list_recursion_group path <> [],
      signature.output,
      Env.find_source env.lookups path,
      Mir.read_code env.lookups.mir path )
  with
  | false, Types.Returns declared_output, Some (source, _, _), Some { form = code; _ } -> (
      try
        let counter = Costs.make_operand_counter metric in
        let lambda_costs = Charges.create_lambda_costs () in
        let result_type = Encoding.substitute_type env substitution declared_output in
        let base_store, param_syms =
          List.fold_left
            (fun (store, syms) param_id ->
              match code.body.locals.(param_id) with
              | { kind = Source { local; _ }; type_; _ } ->
                  let ty = Encoding.substitute_type env substitution type_ in
                  let sym =
                    Symbols.fresh_constant runner.symbols "parameter" (Encoding.sort_of ty)
                  in
                  (Store.bind store (Locals.Core_local local) ty (Logic.Symbol sym), sym :: syms)
              | { kind = Temporary | Lent _; _ } -> (store, syms))
            (Store.init_costs Store.empty [ (counter, []) ], [])
            code.body.parameters
        in
        let store = Store.snapshot_old base_store in
        let tracker =
          Charges.create_tracker runner ~lambda_costs ~substitution ~promises:[]
            ~body:(Some code.body)
        in
        let body_vc, out =
          Vc.build (fun builder ->
              Locals.iter
                (fun key term ->
                  Option.iter
                    (fun ty -> Vc.emit_assume builder (Validity_theory.make_valid_term env ty term))
                    (Locals.find_opt key store.types))
                store.locals;
              Lower.lower_body builder runner ~lambda_costs ~source ~substitution ~is_ghost:false
                ~lambdas:code.lambdas ~charges:tracker ~termination:None store code.body)
        in
        let spents =
          List.map
            (fun ({ edge; value; _ } : Places.return_exit) ->
              let raw = Store.lookup_spent edge.store counter in
              match (metric, value) with
              | Language.Metric.Time, Some res ->
                  Logic.add raw (Potentials.compute_potential env runner.symbols result_type res)
              | _ -> raw)
            out.exits.returns
        in
        match spents with
        | [] -> None
        | first :: rest ->
            let most = List.fold_left Logic.larger first rest in
            Option.map
              (fun bound ->
                let bound =
                  match counter.counting with
                  | Units -> Costs.reduce_constants bound
                  | At_most | Exactly -> bound
                in
                Vc.flatten_to_evaluated body_vc bound)
              (drop_parameter_branches param_syms most)
      with Env.Unsupported _ -> None)
  | _ -> None
