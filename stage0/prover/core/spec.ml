type induction_premise_finder =
  callee:Path.t ->
  Contracts.clauses ->
  substitution:Types.substitution ->
  inputs:Logic.term list ->
  Logic.term option

type spec_call_checker =
  origin:Core.origin -> Callee.t -> (int * Types.ty * Logic.term) list -> Vc.check list

type runner = {
  env : Env.t;
  symbols : Symbols.t;
  eval_spec : in_axiom:bool -> context -> Mir.formula -> Vc.evaluated;
  induction_bound : Logic.term option;
  find_induction_premise : induction_premise_finder option;
  check_spec_call : spec_call_checker option;
}

and context = {
  runner : runner;
  source : Env.source;
  substitution : Types.substitution;
  locals : Logic.term Locals.t;
  types : Types.ty Locals.t;
  old_locals : Logic.term Locals.t;
  result : Logic.term option;
  final_result : Logic.term option;
  visited : Logic.term option;
  lambdas : Mir.body array;
  binders : (Logic.symbol * Logic.sort * Logic.term) list;
  holds_when : Types.condition;
  evaluating_requires : Path.t list;
  limiting : Logic.symbol list;
}

type evaluated = Vc.evaluated = {
  term : Logic.term;
  assumptions : Logic.term list;
  checks : Vc.check list;
  notes : Vc.note list;
}

type requirement_result = { evaluated : Vc.evaluated; check : Vc.check }

let bind_clauses (runner : runner) (clauses : Contracts.clauses) ~substitution ~entries ~exits
    ~result ?final_result ?(binders = []) () : context =
  let locals, old_locals, types =
    List.fold_left
      (fun (locals, old_locals, types) (index, (parameter : Mir.parameter)) ->
        let ty = Encoding.substitute_type runner.env substitution parameter.type_ in
        let key = Locals.Core_local parameter.local in
        let entry = List.assoc_opt index entries in
        let exit_val = List.assoc_opt index exits in
        let types = Locals.add key ty types in
        let old_locals =
          match entry with Some term -> Locals.add key term old_locals | None -> old_locals
        in
        let locals =
          match (exit_val, entry) with
          | Some term, _ | None, Some term -> Locals.add key term locals
          | None, None -> locals
        in
        (locals, old_locals, types))
      (Locals.empty, Locals.empty, Locals.empty)
      (List.mapi (fun index parameter -> (index, parameter)) clauses.parameters)
  in
  {
    runner;
    source = clauses.callee;
    substitution;
    locals;
    types;
    old_locals;
    result;
    final_result;
    visited = None;
    lambdas = [||];
    binders;
    holds_when = [];
    evaluating_requires = [];
    limiting = [];
  }

let eval (ctx : context) (formula : Mir.formula) : evaluated =
  ctx.runner.eval_spec ~in_axiom:false ctx formula

let eval_formula (runner : runner) ?(in_axiom = true) ?(limiting = []) ~source ~substitution ~self
    ~locals ~result ~binders (formula : Mir.formula) =
  let all_locals =
    match self with
    | Some (ty, term) -> (Locals.Core_local Self, ty, term) :: locals
    | None -> locals
  in
  let local_map =
    List.fold_left (fun map (key, _, term) -> Locals.add key term map) Locals.empty all_locals
  in
  let type_map =
    List.fold_left (fun map (key, ty, _) -> Locals.add key ty map) Locals.empty all_locals
  in
  let ev =
    runner.eval_spec ~in_axiom
      {
        runner;
        source;
        substitution;
        locals = local_map;
        types = type_map;
        old_locals = local_map;
        result;
        final_result = None;
        visited = None;
        lambdas = formula.lambdas;
        binders;
        holds_when = formula.holds_when;
        evaluating_requires = [];
        limiting;
      }
      formula
  in
  (ev.term, ev.assumptions, ev.notes)

let eval_requirements ~location ~callee_path ~(entry_clauses : Contracts.clauses) ~entry_sub
    ~(req_ctx : context) ~(callee_clauses : Contracts.clauses) ~callee_sub ~(callee_ctx : context)
    ~filter_capability =
  let env = req_ctx.runner.env in
  let req_ctx = { req_ctx with evaluating_requires = callee_path :: req_ctx.evaluating_requires } in
  let callee_ctx =
    { callee_ctx with evaluating_requires = callee_path :: callee_ctx.evaluating_requires }
  in
  let undecided_notes = ref [] in
  let eval_one (clauses : Contracts.clauses) sub ctx make_obligation (req : Mir.requirement) =
    match Conditions.decide env ~substitution:sub req.clause.holds_when with
    | Elsewhere (Some undecided) ->
        if undecided <> [] then undecided_notes := Vc.Undecided undecided :: !undecided_notes;
        None
    | Elsewhere None -> None
    | Always | In_run _ ->
        let ev = eval ctx req.clause in
        let check =
          Vc.make_check
            ~cited:(clauses.callee.key, req.clause.origin)
            ~holds_when:(Types.substitute_condition sub req.clause.holds_when)
            location (make_obligation req) ev.term
        in
        Some { evaluated = ev; check }
  in
  let reqs =
    List.filter_map
      (eval_one entry_clauses entry_sub req_ctx (fun req ->
           Catalog.Prover.Precondition_may_fail
             {
               clause = Env.quote entry_clauses.callee req.clause.origin;
               call = { at = location; callee = Some callee_path };
             }))
      entry_clauses.requires
  in
  let cond_uses =
    List.concat_map
      (fun (conditional : Mir.conditional_use) ->
        let capabilities =
          Types.list_capabilities
            (Types.substitute_capabilities callee_sub
               (Types.make_capability_set [ conditional.capability ]))
          |> List.filter filter_capability
        in
        match capabilities with
        | [] -> []
        | capability :: _ ->
            List.filter_map
              (eval_one callee_clauses callee_sub callee_ctx (fun req ->
                   Catalog.Prover.Precondition_may_use
                     {
                       capability = Types.find_base capability;
                       clause = Env.quote callee_clauses.callee req.clause.origin;
                       call = { at = location; callee = Some callee_path };
                     }))
              conditional.unless)
      callee_clauses.conditional_uses
  in
  (reqs, cond_uses, List.rev !undecided_notes)

let inspect_lend_mentions (formula : Mir.formula) =
  let has_final = ref false in
  let has_result = ref false in
  let has_post_self = ref false in
  let check_place (place : Mir.place) =
    match place.root with
    | Local local -> (
        match formula.locals.(local).kind with
        | Source { local = Self; _ } -> has_post_self := true
        | _ -> ())
    | Constant _ | Literal _ -> ()
  in
  let check_operand = function
    | Mir.Use { place; _ } | Borrow { place; _ } | Take { place; _ } -> check_place place
    | Immediate _ -> ()
  in
  Mir.iter_formula
    (fun (statement : Mir.statement) ->
      match statement.kind with
      | Basic (Assign { value = Specification Final_result; _ }) -> has_final := true
      | Basic (Assign { value = Specification Result; _ }) -> has_result := true
      | Basic (Assign { value = Operand op | Copy op | Not op | Convert { value = op; _ }; _ }) ->
          check_operand op
      | Basic (Assign { value = Compare { left; right; _ }; _ }) ->
          check_operand left;
          check_operand right
      | Basic (Assign { value = Operation { operands; _ }; _ }) -> List.iter check_operand operands
      | Basic (Assign { value = Construct { fields; _ }; _ }) ->
          List.iter (fun (_, op) -> check_operand op) fields
      | Basic (Assign { value = Is_variant { place; _ }; _ }) -> check_place place
      | Basic (Assign { value = Specification (Identical (l, r)); _ }) ->
          check_operand l;
          check_operand r
      | Basic (Assign { value = Specification (Applied { arguments; _ }); _ }) ->
          List.iter check_operand arguments
      | Basic (Call { call; _ }) ->
          List.iter (fun (arg : Mir.argument) -> check_operand arg.value) call.arguments
      | _ -> ())
    formula;
  Option.iter check_operand formula.value.value;
  (!has_final, !has_result, !has_post_self)

let holds_where_lent (formula : Mir.formula) =
  let has_final, _, _ = inspect_lend_mentions formula in
  not has_final

let holds_at_lend_end (formula : Mir.formula) =
  let has_final, has_result, has_post_self = inspect_lend_mentions formula in
  has_final || ((not has_result) && has_post_self)
