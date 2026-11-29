let rec zip_prefix left right =
  match (left, right) with
  | left_head :: left_tail, right_head :: right_tail ->
      (left_head, right_head) :: zip_prefix left_tail right_tail
  | _ -> []

let axioms_for_limited_link ~fn_symbol ~limited_symbol sorts =
  let parameters =
    List.mapi (fun index sort -> (Symbols.make_variable "linked" ~numbers:[ index ], sort)) sorts
  in
  let inputs = List.map (fun (sym, _) -> Logic.Symbol sym) parameters in
  let applied = Logic.Apply (fn_symbol, inputs) in
  Logic.forall ~trigger:[ applied ]
    (parameters, Logic.equal applied (Logic.Apply (limited_symbol, inputs)))

let holds_inductive_type (env : Env.t) ty =
  env.inductive_heads <> []
  &&
  match Mir.Size_change.classify_holding env.lookups.interface ~heads:env.inductive_heads ty with
  | Whole | Within -> true
  | Absent | Consumed | Out_of_reach _ -> false

let makes_inductive_values (env : Env.t) ~generics ~substitution
    (assumptions : Mir.Call_edges.assumption list) =
  let lookups : Mir.Call_edges.lookups =
    { interface = env.lookups.interface; mir = env.lookups.mir }
  in
  let holds = holds_inductive_type env in
  List.exists
    (fun (generic : Types.generic) ->
      match Types.find_argument generic.generic substitution with
      | Some (Type argument) when holds argument ->
          Option.is_some (Mir.Size_change.find_value_maker lookups generics generic.generic)
      | _ -> false)
    generics
  || List.exists
       (fun (assumption : Mir.Call_edges.assumption) ->
         holds (fst assumption.assumed)
         &&
         match
           ( assumption.parameter,
             Interface.Definition.find_impl_interface env.lookups.interface assumption.assumer )
         with
         | Some parameter, Some impl ->
             Option.is_some (Mir.Size_change.find_value_maker lookups impl.impl_generics parameter)
         | _ -> true)
       assumptions

let make_inductive_rank ty term = Logic.Apply (Logic.Symbol.Rank (Types.erase_views ty), [ term ])

let find_law_induction_premise (env : Env.t) ~induction_bound (clauses : Contracts.clauses)
    ~substitution ~inputs =
  if env.inductive_heads = [] then Some (Logic.Boolean true)
  else
    let interface = env.lookups.interface in
    let generics =
      match Interface.Impls.read_signature interface clauses.callee.definition with
      | Some signature -> signature.generics
      | None -> []
    in
    let impls, assumptions =
      Mir.Call_edges.list_impls_of_bounds interface
        (Interface.Impls.list_required_bounds generics substitution)
    in
    let assumes_group_laws = List.exists (Env.is_in_proof_cycle env) impls in
    let in_proof_group =
      List.exists (Path.equal clauses.callee.definition) (env.lookups.list_proof_group env.node)
    in
    if not (assumes_group_laws || in_proof_group) then Some (Logic.Boolean true)
    else if
      (assumes_group_laws && makes_inductive_values env ~generics ~substitution assumptions)
      || List.length inputs < List.length clauses.parameters
    then None
    else
      Option.bind induction_bound (fun bound ->
          let compared =
            List.map
              (fun ((parameter : Mir.parameter), input) ->
                let ty = Encoding.substitute_type env substitution parameter.type_ in
                match
                  ( Mir.Size_change.classify_holding interface ~heads:env.inductive_heads ty,
                    assumes_group_laws )
                with
                | Whole, true -> Some (Logic.less (make_inductive_rank ty input) bound)
                | (Whole | Within), _ ->
                    Some (Logic.less_equal (make_inductive_rank ty input) bound)
                | Out_of_reach _, true -> None
                | (Absent | Consumed), _ | Out_of_reach _, false -> Some (Logic.Boolean true))
              (zip_prefix clauses.parameters inputs)
          in
          if List.mem None compared then None
          else Some (Logic.conjunction (List.filter_map Fun.id compared)))

let needs_can_call (env : Env.t) (definition : Callee.definition) (contract : Contracts.contract) =
  let entry_clauses = Contracts.select_precondition_clauses contract in
  let entry_substitution = definition.substitution_of entry_clauses in
  let dummy = Logic.Symbol (Symbols.make_variable "argument") in
  List.exists
    (fun (parameter : Mir.parameter) ->
      let ty = Encoding.substitute_type env entry_substitution parameter.type_ in
      Validity_theory.make_valid_term env ty dummy <> Logic.Boolean true)
    entry_clauses.parameters

let axioms_for_contract (env : Env.t) (symbols : Symbols.t) ~eval_formula ~induction_bound
    ~find_induction_premise ~note_undecided (definition : Callee.definition)
    (contract : Contracts.contract) (function_symbol : Logic.symbol)
    (can_call_symbol : Logic.symbol) : Logic.term list * Logic.term list =
  let make_validity ty term = Validity_theory.make_valid_term env ty term in
  let declare = Symbols.declare symbols in
  let entry_clauses = Contracts.select_precondition_clauses contract in
  let entry_substitution = definition.substitution_of entry_clauses in
  let parameters = entry_clauses.parameters in
  let binders =
    List.mapi
      (fun index (parameter : Mir.parameter) ->
        let ty = Encoding.substitute_type env entry_substitution parameter.type_ in
        let symbol = Symbols.make_variable "argument" ~numbers:[ index ] in
        (symbol, Encoding.sort_of ty, make_validity ty (Logic.Symbol symbol)))
      parameters
  in
  let binder_sorts = List.map (fun (symbol, sort, _) -> (symbol, sort)) binders in
  let arg_sorts = List.map snd binder_sorts in
  let argument_terms = List.map (fun (symbol, _, _) -> Logic.Symbol symbol) binders in
  let applied = Logic.Apply (function_symbol, argument_terms) in
  let valid_args = Logic.conjunction (List.map (fun (_, _, valid) -> valid) binders) in
  let uses_can_call = valid_args <> Logic.Boolean true in
  let can_call = Logic.Apply (can_call_symbol, argument_terms) in
  let can_call_intro =
    if not uses_can_call then []
    else (
      declare (Logic.Function (can_call_symbol, arg_sorts, Logic.Bool));
      [ Logic.forall ~trigger:[ can_call ] (binder_sorts, Logic.( ==> ) valid_args can_call) ])
  in
  let result_type =
    match Env.read_signature env definition.declaration with
    | Some { output = Returns ty | Lends (_, ty); _ } ->
        Some (Encoding.substitute_type env definition.declaration_substitution ty)
    | None -> None
  in
  let is_triggered =
    contract.result_kind = `Returns
    && match result_type with Some ty -> not (Types.equal ty Types.unit) | None -> false
  in
  let trigger = if is_triggered then [ applied ] else [] in
  let bind_for_clauses (clauses : Contracts.clauses) =
    let substitution = definition.substitution_of clauses in
    let matched_args =
      match (parameters, argument_terms) with
      | { local = Self; _ } :: _, _ :: rest
        when not
               (List.exists (fun (param : Mir.parameter) -> param.local = Self) clauses.parameters)
        ->
          rest
      | _ -> argument_terms
    in
    let self, locals =
      List.fold_left
        (fun (self, locals) ((parameter : Mir.parameter), term) ->
          let ty = Encoding.substitute_type env substitution parameter.type_ in
          match parameter.local with
          | Self -> (Some (ty, term), locals)
          | local -> (self, (Locals.Core_local local, ty, term) :: locals))
        (None, [])
        (zip_prefix clauses.parameters matched_args)
    in
    (substitution, matched_args, self, List.rev locals)
  in
  let eval_conditional ~source ~substitution ~self ~locals ~result (formula : Mir.formula) =
    match Conditions.decide env ~substitution formula.holds_when with
    | Elsewhere (Some undecided) ->
        note_undecided undecided;
        `Skipped
    | Elsewhere None -> `Skipped
    | Always | In_run _ -> (
        try `Evaluated (eval_formula ~source ~substitution ~self ~locals ~result ~binders formula)
        with Env.Unsupported _ -> `Unsupported)
  in
  let eval_requirement_list (clauses : Contracts.clauses) requirements =
    let substitution, _, self, locals = bind_for_clauses clauses in
    List.fold_left
      (fun acc (requirement : Mir.requirement) ->
        match acc with
        | None -> None
        | Some collected -> (
            match
              eval_conditional ~source:clauses.callee ~substitution ~self ~locals ~result:None
                requirement.clause
            with
            | `Skipped -> acc
            | `Unsupported -> None
            | `Evaluated (term, assumptions) ->
                Some (Logic.conjunction (term :: assumptions) :: collected)))
      (Some []) requirements
    |> Option.map List.rev
  in
  let cond_use_requirements =
    List.concat_map
      (fun (conditional : Mir.conditional_use) -> conditional.unless)
      contract.callee_clauses.conditional_uses
  in
  match
    ( eval_requirement_list entry_clauses entry_clauses.requires,
      eval_requirement_list contract.callee_clauses cond_use_requirements )
  with
  | None, _ | _, None -> (can_call_intro, [])
  | Some entry_reqs, Some cond_reqs -> (
      let call_premise = if uses_can_call then can_call else Logic.Boolean true in
      let base_premise = Logic.conjunction (call_premise :: (entry_reqs @ cond_reqs)) in
      let recursion_group = env.lookups.list_recursion_group definition.path in
      let evaluated_ensures =
        List.concat_map
          (fun (clauses : Contracts.clauses) ->
            let substitution, matched_args, self, locals = bind_for_clauses clauses in
            let law_ind =
              find_law_induction_premise env ~induction_bound clauses ~substitution
                ~inputs:matched_args
            in
            let rec_ind =
              if Env.is_in_recursion_group env definition.path then
                find_induction_premise ~callee:definition.path clauses ~substitution
                  ~inputs:matched_args
              else Some (Logic.Boolean true)
            in
            match (law_ind, rec_ind) with
            | Some law, Some recursive ->
                let ind_premise = Logic.( &&& ) law recursive in
                List.filter_map
                  (fun ensured ->
                    match
                      eval_conditional ~source:clauses.callee ~substitution ~self ~locals
                        ~result:(Some applied) ensured
                    with
                    | `Evaluated (term, assumptions) -> Some (ind_premise, term, assumptions)
                    | `Skipped | `Unsupported -> None)
                  clauses.ensures
            | _ -> [])
          (Contracts.list_clause_sets contract)
      in
      let mentions_recursion_group term =
        Logic.exists_subterm
          (function
            | Logic.Symbol sym | Apply (sym, _) -> (
                sym = function_symbol
                ||
                match sym with
                | Logic.Symbol.Function { callee; _ } ->
                    List.exists (Path.equal callee) recursion_group
                | _ -> false)
            | _ -> false)
          term
      in
      let definition_body =
        match (is_triggered, result_type, evaluated_ensures) with
        | ( true,
            Some res_ty,
            [ (Logic.Boolean true, Logic.Operation (Equal, [ left; right ]), assumptions) ] )
          when Encoding.find_bounds res_ty = None && not (mentions_recursion_group base_premise) ->
            let defined_by body =
              if mentions_recursion_group body || not (Logic.has_quantifier body) then None
              else Some (res_ty, body, assumptions)
            in
            if left = applied then defined_by right
            else if right = applied then defined_by left
            else None
        | _ -> None
      in
      match definition_body with
      | Some (res_ty, body, assumptions) ->
          let unspecified = Logic.Symbol.Unspecified function_symbol in
          let result_sort = Encoding.sort_of res_ty in
          declare (Logic.Function (unspecified, arg_sorts, result_sort));
          declare
            (Logic.Definition
               {
                 symbol = function_symbol;
                 parameters = binder_sorts;
                 result = result_sort;
                 body = Logic.ite base_premise body (Logic.Apply (unspecified, argument_terms));
               });
          let assume_axioms =
            if not uses_can_call then []
            else
              match Logic.nest_under_conditions assumptions with
              | Logic.Boolean true -> []
              | nested ->
                  [
                    Logic.forall ~trigger:[ can_call ]
                      (binder_sorts, Logic.( ==> ) base_premise nested);
                  ]
          in
          (can_call_intro @ assume_axioms, [ body ])
      | None ->
          let result_valid_axioms =
            match Option.map (fun ty -> make_validity ty applied) result_type with
            | Some valid_result when valid_result <> Logic.Boolean true ->
                [ Logic.forall ~trigger (binder_sorts, Logic.( ==> ) base_premise valid_result) ]
            | _ -> []
          in
          let ensures_axioms =
            List.map
              (fun (ind_premise, term, assumptions) ->
                let non_recursive_assumes =
                  List.filter
                    (function
                      | Logic.Apply (Logic.Symbol.Can_call { callee; _ }, _) ->
                          not (List.exists (Path.equal callee) recursion_group)
                      | _ -> true)
                    assumptions
                in
                let conclusion =
                  Logic.conjunction [ Logic.nest_under_conditions non_recursive_assumes; term ]
                in
                Logic.forall ~trigger
                  (binder_sorts, Logic.( ==> ) (Logic.( &&& ) base_premise ind_premise) conclusion))
              evaluated_ensures
          in
          (can_call_intro @ result_valid_axioms @ ensures_axioms, []))

let read_trait_laws (env : Env.t) (trait : Path.t) : (Env.source * Mir.law list) option =
  Option.bind (Env.find_source env.lookups trait) (fun (source, _, _) ->
      let contract_part = env.lookups.mir.read_contract_part source.key in
      if contract_part.laws = [] then None else Some (source, contract_part.laws))

let bound_law_parameters (env : Env.t) bound_params ~below =
  match below with
  | None -> Some (Logic.Boolean true)
  | Some bound ->
      let compared =
        List.map
          (fun (_, symbol, ty, _, _) ->
            match
              Mir.Size_change.classify_holding env.lookups.interface ~heads:env.inductive_heads ty
            with
            | Whole | Within ->
                Some (Logic.less (make_inductive_rank ty (Logic.Symbol symbol)) bound)
            | Out_of_reach _ -> None
            | Absent | Consumed -> Some (Logic.Boolean true))
          bound_params
      in
      if List.mem None compared then None
      else Some (Logic.conjunction (List.filter_map Fun.id compared))

let list_group_functions (env : Env.t) term =
  let applied = ref [] and group = env.lookups.list_proof_group env.node in
  Logic.iter_subterms
    (fun ~bound:_ -> function
      | Logic.Apply ((Logic.Symbol.Function { callee; _ } as sym), _)
        when List.exists (Path.equal callee) group ->
          applied := sym :: !applied
      | _ -> ())
    term;
  List.sort_uniq compare !applied

let axioms_for_trait_laws (env : Env.t) ~eval_formula ~with_limiting ?below
    ~(trait : Types.trait_reference) ~(for_type : Types.ty) () : Logic.term list =
  let for_type = Types.erase_views for_type in
  match read_trait_laws env trait.trait with
  | None -> []
  | Some (trait_source, laws) ->
      let substitution = Contracts.make_trait_substitution env.lookups trait for_type in
      let build_one_law (law : Mir.law) =
        try
          let bound_params =
            List.mapi
              (fun index (local, param_ty) ->
                let ty = Encoding.substitute_type env substitution param_ty in
                let label = Option.value ~default:"law" (Mir.find_local_name local) in
                let symbol = Symbols.make_variable label ~numbers:[ index ] in
                ( local,
                  symbol,
                  ty,
                  Encoding.sort_of ty,
                  Validity_theory.make_valid_term env ty (Logic.Symbol symbol) ))
              law.parameters
          in
          match bound_law_parameters env bound_params ~below with
          | None -> (None, [])
          | Some smaller ->
              let binders =
                List.map (fun (_, sym, _, sort, valid) -> (sym, sort, valid)) bound_params
              in
              let binder_sorts = List.map (fun (_, sym, _, sort, _) -> (sym, sort)) bound_params in
              let locals =
                List.map
                  (fun (local, sym, ty, _, _) -> (Locals.Core_local local, ty, Logic.Symbol sym))
                  bound_params
              in
              let eval_law =
                eval_formula ~source:trait_source ~substitution ~self:None ~locals ~result:None
                  ~binders
              in
              let req_results = List.map eval_law law.requires in
              let states_term, states_assumes = eval_law law.states in
              let valid_terms = List.map (fun (_, _, _, _, valid) -> valid) bound_params in
              let premise =
                Logic.conjunction (smaller :: (valid_terms @ List.map fst req_results))
              in
              let trigger_axioms =
                List.filter_map
                  (function
                    | Logic.Apply (Logic.Symbol.Can_call { callee; type_arguments }, args) as assume
                      ->
                        let fn_trigger =
                          Logic.Apply (Logic.Symbol.Function { callee; type_arguments }, args)
                        in
                        if
                          List.for_all
                            (fun (sym, _) -> Logic.mentions [ sym ] fn_trigger)
                            binder_sorts
                        then
                          Some
                            (Logic.forall ~trigger:[ fn_trigger ]
                               (binder_sorts, Logic.( ==> ) premise assume))
                        else None
                    | _ -> None)
                  (List.concat_map snd req_results @ states_assumes)
              in
              let fact = Logic.forall (binder_sorts, Logic.( ==> ) premise states_term) in
              (Some fact, trigger_axioms @ [ fact ])
        with Env.Unsupported _ -> (None, [])
      in
      List.concat_map
        (fun (law : Mir.law) ->
          let fact_opt, axioms = build_one_law law in
          let limited_axioms =
            match fact_opt with
            | Some fact when Option.is_some below -> (
                match list_group_functions env fact with
                | [] -> []
                | fns -> snd (with_limiting fns (fun () -> build_one_law law)))
            | _ -> []
          in
          axioms @ limited_axioms)
        laws

let list_law_holes_for_bound (env : Env.t) ~(trait : Types.trait_reference) ~(for_type : Types.ty) =
  match (Encoding.find_impl env trait for_type, read_trait_laws env trait.trait) with
  | Some (impl, _), Some (_, laws) ->
      List.concat_map
        (fun (law : Mir.law) -> Contracts.list_law_holes env.lookups impl trait for_type law.name)
        laws
  | _ -> []

let list_bound_law_requests (env : Env.t) ~induction_bound ~(trait : Types.trait_reference)
    ~(for_type : Types.ty) =
  let for_type = Types.erase_views for_type in
  let is_self_proven required =
    match env.proven_laws with
    | Some (proven_trait, proven_type) ->
        Interface.Impls.is_same_trait proven_trait required
        && Types.equal (Types.erase_views proven_type) for_type
    | None -> false
  in
  let is_provided_method_of_law (required : Types.trait_reference) =
    match (env.current, for_type) with
    | Path.Method { owner; _ }, Types.Parameter self
      when Path.equal owner required.trait && Types.is_self_parameter self -> (
        match read_trait_laws env required.trait with
        | None -> false
        | Some (_, laws) ->
            let lookups : Mir.Call_edges.lookups =
              { interface = env.lookups.interface; mir = env.lookups.mir }
            in
            List.exists
              (fun (law : Mir.law) ->
                List.exists
                  (fun formula ->
                    List.exists
                      (fun (dep : Mir.Call_edges.dependency) -> Path.equal dep.path env.current)
                      (Mir.Call_edges.list_formula_dependencies lookups Types.no_substitution
                         formula))
                  (law.requires @ [ law.states ]))
              laws)
    | _ -> false
  in
  List.filter_map
    (fun (required : Types.trait_reference) ->
      let impls, assumptions =
        Mir.Call_edges.list_impls_of_bounds env.lookups.interface [ (for_type, required) ]
      in
      let is_cyclic_or_self =
        is_self_proven required
        || is_provided_method_of_law required
        || List.exists
             (fun impl -> Path.equal impl env.node || Env.is_in_proof_cycle env impl)
             impls
      in
      if not is_cyclic_or_self then Some (required, for_type, None, true)
      else
        match induction_bound with
        | Some bound
          when not
                 (makes_inductive_values env ~generics:[] ~substitution:Types.no_substitution
                    assumptions) ->
            Some (required, for_type, Some bound, false)
        | _ -> None)
    (Interface.Properties.list_bound_closure env.lookups.interface ~self:for_type trait)

let list_assumed_bounds (env : Env.t) =
  let generics =
    match env.current with
    | Method { owner; _ } -> (
        (match Interface.Definition.find_impl_interface env.lookups.interface owner with
          | Some iface -> iface.impl_generics
          | None -> [])
        @
        match Interface.Impls.read_signature env.lookups.interface env.current with
        | Some signature -> signature.generics
        | None -> [])
    | _ -> (
        match Interface.Definition.find_interface env.lookups.interface env.current with
        | Some
            (Function_interface signature | Test_interface signature | Theorem_interface signature)
          ->
            signature.generics
        | Some (Impl_interface iface) -> iface.impl_generics
        | Some (Law_proof_interface { generics; _ }) -> generics
        | Some (Type_interface iface) -> iface.type_generics
        | _ -> [])
  in
  Option.to_list env.proven_laws
  @ List.concat_map
      (fun (generic : Types.generic) ->
        List.map
          (fun trait -> (trait, Types.Parameter generic.generic))
          (Interface.Properties.Bounds.list env.bounds generic.generic))
      generics
