type check = {
  obligation : Catalog.Prover.obligation;
  location : Obligation.location;
  cited : (Resolve.Names.key * Core.origin) option;
  holds_when : Types.condition;
  guarded_by : Types.capability option;
  goal : Logic.term;
  assumed : Logic.term list;
  is_proven_by_evaluation : bool;
  is_bit_vector : bool;
  isolated : Logic.term list option;
  cost_comparison : (Logic.term * Logic.term) option;
}

type note =
  | Hole of Resolve.Names.key * Obligation.location
  | Undecided of Types.condition
  | Withheld of Logic.symbol * Path.t
  | Register_contract of {
      definition : Callee.definition;
      contract : Contracts.contract;
      function_symbol : Logic.symbol;
      can_call_symbol : Logic.symbol;
    }
  | Register_laws of { trait : Types.trait_reference; for_type : Types.ty }
  | Register_constant of {
      symbol : Logic.symbol;
      path : Path.t;
      substitution : Types.substitution;
      try_inline : bool;
    }
  | Register_sequence_elements of Types.ty
  | Quantifier_facts of Logic.term * Logic.term list

type arm = { guard : Logic.term; body : block }

and stmt =
  | Assume of Logic.term
  | Guard of Logic.term
  | Assert of check
  | Branch of arm list
  | Scope of block
  | Note of note

and block = stmt list

type evaluated = {
  term : Logic.term;
  assumptions : Logic.term list;
  checks : check list;
  notes : note list;
}

let pure term = { term; assumptions = []; checks = []; notes = [] }

let make_evaluated ?(assumptions = []) ?(checks = []) ?(notes = []) term =
  { term; assumptions; checks; notes }

let make_check ?cited ?(holds_when = []) ?guarded_by ?(assumed = [])
    ?(is_proven_by_evaluation = false) ?(is_bit_vector = false) ?isolated ?cost_comparison location
    obligation goal =
  {
    obligation;
    location;
    cited;
    holds_when;
    guarded_by;
    goal;
    assumed;
    is_proven_by_evaluation;
    is_bit_vector;
    isolated;
    cost_comparison;
  }

let assume = function Logic.Boolean true -> [] | fact -> [ Assume fact ]

let assume_all facts =
  List.filter_map (function Logic.Boolean true -> None | fact -> Some (Assume fact)) facts

let assert_check check = [ Assert check ]
let assert_all checks = List.map (fun check -> Assert check) checks
let scope = function [] -> [] | body -> [ Scope body ]

let isolate_guards = function
  | [] -> []
  | body -> [ Branch [ { guard = Logic.Boolean true; body } ] ]

let rec has_hole (block : block) =
  List.exists
    (function
      | Note (Hole _) -> true
      | Scope inner -> has_hole inner
      | Branch arms -> List.exists (fun (arm : arm) -> has_hole arm.body) arms
      | Assume _ | Guard _ | Assert _ | Note _ -> false)
    block

let rec cite_checks ~cited_key (block : block) : block =
  List.concat_map
    (function
      | Assert { obligation = Assertion_may_fail _; is_bit_vector = false; _ } -> []
      | Assert check ->
          let cited =
            match (check.cited, check.location) with
            | Some _, _ -> check.cited
            | None, Obligation.Node origin -> Some (cited_key, origin)
            | None, Whole_definition -> None
          in
          [ Assert { check with cited; location = Whole_definition } ]
      | Scope inner -> scope (cite_checks ~cited_key inner)
      | Branch arms -> (
          match
            List.map (fun (arm : arm) -> { arm with body = cite_checks ~cited_key arm.body }) arms
          with
          | [] -> []
          | mapped -> [ Branch mapped ])
      | (Assume _ | Guard _ | Note _) as stmt -> [ stmt ])
    block

let export_assumptions ~include_asserts (block : block) =
  let qualify local_path fact =
    match (local_path, fact) with
    | _, Logic.Boolean true -> None
    | [], fact -> Some fact
    | conditions, fact -> Some (Logic.( ==> ) (Logic.conjunction (List.rev conditions)) fact)
  in
  let rec walk local_path acc = function
    | [] -> List.rev acc
    | Assume fact :: rest ->
        let acc = match qualify local_path fact with Some f -> f :: acc | None -> acc in
        walk local_path acc rest
    | Guard (Logic.Boolean true) :: rest -> walk local_path acc rest
    | Guard cond :: rest -> walk (cond :: local_path) acc rest
    | Assert check :: rest ->
        let extras =
          if (not include_asserts) || check.holds_when <> [] then []
          else
            let goal_part =
              if Option.is_none check.isolated && check.goal <> Logic.Boolean false then
                [ check.goal ]
              else []
            in
            goal_part @ check.assumed
        in
        let acc =
          List.fold_left
            (fun acc fact -> match qualify local_path fact with Some f -> f :: acc | None -> acc)
            acc extras
        in
        walk local_path acc rest
    | Branch arms :: rest ->
        let acc =
          List.fold_left
            (fun acc (arm : arm) ->
              let arm_facts = walk [] [] arm.body in
              List.fold_left
                (fun acc fact ->
                  match qualify (arm.guard :: local_path) fact with
                  | Some f -> f :: acc
                  | None -> acc)
                acc arm_facts)
            acc arms
        in
        walk local_path acc rest
    | (Scope _ | Note _) :: rest -> walk local_path acc rest
  in
  walk [] [] block

let flatten_to_evaluated (block : block) (term : Logic.term) : evaluated =
  let qualify local_path fact =
    match local_path with
    | [] -> fact
    | conditions -> Logic.( ==> ) (Logic.conjunction (List.rev conditions)) fact
  in
  let rec walk ~path ~facts (stmts : block) =
    let rec step path local_path facts exported checks collected_notes = function
      | [] -> (List.rev exported, List.rev checks, List.rev collected_notes)
      | Note item :: rest ->
          step path local_path facts exported checks (item :: collected_notes) rest
      | Assume (Logic.Boolean true) :: rest | Guard (Logic.Boolean true) :: rest ->
          step path local_path facts exported checks collected_notes rest
      | Assume fact :: rest ->
          step path local_path (fact :: facts)
            (qualify local_path fact :: exported)
            checks collected_notes rest
      | Guard cond :: rest ->
          step (cond :: path) (cond :: local_path) facts exported checks collected_notes rest
      | Assert check :: rest ->
          let closed =
            if Option.is_some check.isolated then check
            else
              let premise = Logic.conjunction (List.rev path @ List.rev facts) in
              { check with goal = Logic.( ==> ) premise check.goal }
          in
          step path local_path facts exported (closed :: checks) collected_notes rest
      | Scope inner :: rest ->
          let _, inner_checks, inner_notes = walk ~path ~facts inner in
          step path local_path facts exported
            (List.rev_append inner_checks checks)
            (List.rev_append inner_notes collected_notes)
            rest
      | Branch arms :: rest ->
          let incoming_facts = facts in
          let facts, exported, checks, collected_notes =
            List.fold_left
              (fun (facts, exported, checks, collected_notes) ({ guard; body } : arm) ->
                let arm_assumes, arm_checks, arm_notes =
                  walk ~path:(guard :: path) ~facts:incoming_facts body
                in
                let guarded = List.map (fun fact -> Logic.( ==> ) guard fact) arm_assumes in
                let exported_guarded = List.map (qualify local_path) guarded in
                ( List.rev_append guarded facts,
                  List.rev_append exported_guarded exported,
                  List.rev_append arm_checks checks,
                  List.rev_append arm_notes collected_notes ))
              (facts, exported, checks, collected_notes)
              arms
          in
          step path local_path facts exported checks collected_notes rest
    in
    step path [] facts [] [] [] stmts
  in
  let assumptions, checks, notes = walk ~path:[] ~facts:[] block in
  { term; assumptions; checks; notes }

let top_guards (block : block) : Logic.term =
  Logic.conjunction (List.filter_map (function Guard cond -> Some cond | _ -> None) block)

type builder = stmt list ref

let build fn =
  let acc = ref [] in
  let value = fn acc in
  (List.rev !acc, value)

let build_block fn = fst (build fn)
let emit_stmt builder stmt = builder := stmt :: !builder
let emit_block builder block = List.iter (emit_stmt builder) block

let emit_assume builder = function
  | Logic.Boolean true -> ()
  | fact -> emit_stmt builder (Assume fact)

let emit_assumes builder facts = List.iter (emit_assume builder) facts

let emit_guard builder = function
  | Logic.Boolean true -> ()
  | cond -> emit_stmt builder (Guard cond)

let emit_assert builder check = emit_stmt builder (Assert check)
let emit_asserts builder checks = List.iter (emit_assert builder) checks
let emit_note builder item = emit_stmt builder (Note item)
let emit_notes builder items = List.iter (emit_note builder) items

let emit_evaluated builder (ev : evaluated) =
  emit_notes builder ev.notes;
  emit_asserts builder ev.checks;
  emit_assumes builder ev.assumptions

let emit_scope builder fn =
  match build_block fn with [] -> () | inner -> emit_stmt builder (Scope inner)

let emit_branch builder = function [] -> () | arms -> emit_stmt builder (Branch arms)
