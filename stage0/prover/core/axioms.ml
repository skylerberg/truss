type contract_entry = {
  definition : Callee.definition;
  contract : Contracts.contract;
  function_symbol : Logic.symbol;
  can_call_symbol : Logic.symbol;
}

type constant_entry = { path : Path.t; substitution : Types.substitution; try_inline : bool }

module Law_request_table = Hashtbl.Make (Structural_key.Make (struct
  type t = Types.trait_reference * Types.ty * Logic.term option
end))

type t = {
  runner : Spec.runner;
  lambda_costs : Charges.lambda_costs;
  contracts : contract_entry Tables.Symbol_table.t;
  constants : constant_entry Tables.Symbol_table.t;
  withheld : Path.t Tables.Symbol_table.t;
  unbounded_method_costs : (Path.t * Types.ty) Tables.Symbol_table.t;
  symbol_cache : (Logic.term list * Logic.term list) Tables.Symbol_table.t;
  term_cache : Logic.term list Tables.Term_table.t;
  law_cache : (Logic.term * Logic.symbol list) list Law_request_table.t;
  sequence_elements : unit Tables.Type_table.t;
  quantifier_facts : Logic.term list Tables.Term_table.t;
  mutable law_bounds : (Types.trait_reference * Types.ty) list;
  mutable law_requests : (Types.trait_reference * Types.ty * Logic.term option) list;
  mutable holes : (Resolve.Names.key * Obligation.location) list;
  mutable undecided : Types.condition list;
  mutable evaluated_constants : Path.t list;
}

let max_closure_depth = 16
let max_drain_rounds = 16
let max_head_instantiations = 16
let max_derived_type_margin = 48
let max_order_terms = 24
let max_power_bits = 4096
let add_unique items item = if List.mem item items then items else item :: items

let rec type_size = function
  | Types.Named { arguments; _ } -> arguments_type_size 1 arguments
  | Projection { base; trait; _ } -> arguments_type_size (1 + type_size base) trait.trait_arguments
  | Function { inputs; output; _ } ->
      List.fold_left (fun total (_, ty) -> total + type_size ty) (1 + type_size output) inputs
  | Parameter _ | Never | Integer | Variable _ | Hole | Error _ -> 1

and arguments_type_size initial arguments =
  List.fold_left
    (fun total -> function Types.Type arg -> total + type_size arg | Value _ -> total + 1)
    initial arguments

let symbol_type_size : Logic.symbol -> int = function
  | Function { type_arguments; _ }
  | Limited { type_arguments; _ }
  | Can_call { type_arguments; _ }
  | Constant { type_arguments; _ } ->
      arguments_type_size 0 type_arguments
  | Valid ty
  | Rank ty
  | Model ty
  | Capacity ty
  | Sequence_range ty
  | Potential_measure ty
  | Potential ty ->
      type_size ty
  | Field { type_; _ } -> type_size type_
  | Method_cost { trait_arguments; self_type; _ } ->
      arguments_type_size (type_size self_type) trait_arguments
  | _ -> 0

let symbol_path : Logic.symbol -> Path.t option = function
  | Function { callee; _ } | Limited { callee; _ } | Can_call { callee; _ } -> Some callee
  | Constant { path; _ } | Evaluated (Constant_value path) -> Some path
  | Method_cost { method_; _ } -> Some method_
  | Valid ty | Rank ty | Model ty | Capacity ty | Sequence_range ty | Potential_measure ty -> (
      match Types.erase_views ty with Types.Named { path; _ } -> Some path | _ -> None)
  | _ -> None

let register_symbol_entry table cache symbol entry =
  if not (Tables.Symbol_table.mem table symbol) then (
    Tables.Symbol_table.add table symbol entry;
    Tables.Symbol_table.remove cache.symbol_cache symbol)

let rec register_note cache (note : Vc.note) =
  match note with
  | Hole (key, location) -> cache.holes <- add_unique cache.holes (key, location)
  | Undecided condition -> cache.undecided <- add_unique cache.undecided condition
  | Withheld (symbol, path) -> Tables.Symbol_table.replace cache.withheld symbol path
  | Register_contract { definition; contract; function_symbol; can_call_symbol } ->
      let entry = { definition; contract; function_symbol; can_call_symbol } in
      register_symbol_entry cache.contracts cache can_call_symbol entry;
      register_symbol_entry cache.contracts cache function_symbol entry
  | Register_laws { trait; for_type } -> add_law_bound cache ~trait ~for_type
  | Register_constant { symbol; path; substitution; try_inline } ->
      (match symbol with
      | Logic.Symbol.Evaluated (Constant_value eval_path) ->
          cache.evaluated_constants <- add_unique cache.evaluated_constants eval_path
      | _ -> ());
      register_symbol_entry cache.constants cache symbol { path; substitution; try_inline }
  | Register_sequence_elements element ->
      let element = Types.erase_views element in
      if not (Tables.Type_table.mem cache.sequence_elements element) then (
        Tables.Type_table.add cache.sequence_elements element ();
        List.iter
          (Tables.Symbol_table.remove cache.symbol_cache)
          [
            Encoding.make_sequence_at_symbol element;
            Encoding.make_sequence_length_symbol element;
            Logic.Symbol.Sequence_range element;
          ];
        Tables.Symbol_table.filter_map_inplace
          (fun symbol value ->
            match symbol with
            | Logic.Symbol.Field { type_; _ } when Types.equal (Types.erase_views type_) element ->
                None
            | _ -> Some value)
          cache.symbol_cache)
  | Quantifier_facts (term, facts) -> Tables.Term_table.replace cache.quantifier_facts term facts

and add_law_bound cache ~trait ~for_type =
  let for_type = Types.erase_views for_type in
  if not (List.mem (trait, for_type) cache.law_bounds) then (
    cache.law_bounds <- (trait, for_type) :: cache.law_bounds;
    List.iter
      (fun (req_trait, req_type, below, record_holes) ->
        if record_holes then
          List.iter
            (fun hole -> cache.holes <- add_unique cache.holes hole)
            (Contract_theory.list_law_holes_for_bound cache.runner.env ~trait:req_trait
               ~for_type:req_type);
        cache.law_requests <- add_unique cache.law_requests (req_trait, req_type, below))
      (Contract_theory.list_bound_law_requests cache.runner.env
         ~induction_bound:cache.runner.induction_bound ~trait ~for_type))

let create (runner : Spec.runner) ~lambda_costs =
  let cache =
    {
      runner;
      lambda_costs;
      contracts = Tables.Symbol_table.create 16;
      constants = Tables.Symbol_table.create 16;
      withheld = Tables.Symbol_table.create 4;
      unbounded_method_costs = Tables.Symbol_table.create 8;
      symbol_cache = Tables.Symbol_table.create 64;
      term_cache = Tables.Term_table.create 16;
      law_cache = Law_request_table.create 16;
      sequence_elements = Tables.Type_table.create 8;
      quantifier_facts = Tables.Term_table.create 8;
      law_bounds = [];
      law_requests = [];
      holes = [];
      undecided = [];
      evaluated_constants = [];
    }
  in
  List.iter
    (fun (trait, for_type) -> add_law_bound cache ~trait ~for_type)
    (Contract_theory.list_assumed_bounds runner.env);
  cache

let make_formula_evaluator cache ~get_limiting : Validity_theory.formula_evaluator =
 fun ~source ~substitution ~self ~locals ~result ~binders formula ->
  let term, assumes, notes =
    Spec.eval_formula cache.runner ~in_axiom:true ~limiting:(get_limiting ()) ~source ~substitution
      ~self ~locals ~result ~binders formula
  in
  List.iter (register_note cache) notes;
  (term, assumes)

let sequence_axioms cache element =
  Sequence_theory.axioms_for_sequence cache.runner.env
    ~include_ranges:(Tables.Type_table.mem cache.sequence_elements (Types.erase_views element))
    element

let normalize_match_symbol : Logic.symbol -> Logic.symbol option = function
  | Function { callee; type_arguments }
  | Limited { callee; type_arguments }
  | Can_call { callee; type_arguments } ->
      Some (Logic.Symbol.Function { callee; type_arguments })
  | ( Constant _ | Evaluated _ | Equal _ | Model _ | Capacity _ | Sequence_range _ | Potential _
    | Potential_measure _ | Method_cost _ | Callback_cost _ ) as symbol ->
      Some symbol
  | _ -> None

let collect_match_symbols term =
  let symbols = ref [] in
  Logic.iter_subterms
    (fun ~bound -> function
      | (Logic.Symbol sym | Apply (sym, _) | Is (sym, _)) when not (List.mem_assoc sym bound) ->
          Option.iter
            (fun normalized -> symbols := add_unique !symbols normalized)
            (normalize_match_symbol sym)
      | _ -> ())
    term;
  !symbols

let compute_law_axioms cache ((trait, for_type, below) as key) =
  match Law_request_table.find_opt cache.law_cache key with
  | Some entries -> entries
  | None ->
      Law_request_table.replace cache.law_cache key [];
      let active_limiting = ref [] in
      let eval_formula = make_formula_evaluator cache ~get_limiting:(fun () -> !active_limiting) in
      let with_limiting symbols action =
        let previous = !active_limiting in
        active_limiting := symbols;
        Fun.protect ~finally:(fun () -> active_limiting := previous) action
      in
      let axioms =
        Contract_theory.axioms_for_trait_laws cache.runner.env ~eval_formula ~with_limiting ?below
          ~trait ~for_type ()
      in
      let entries = List.map (fun axiom -> (axiom, collect_match_symbols axiom)) axioms in
      Law_request_table.replace cache.law_cache key entries;
      entries

let is_sequence_symbol callee =
  Path.equal callee (Well_known.make_method_path Sequence_length)
  || Path.equal callee (Well_known.make_method_path Index_at)

let compute_symbol_axioms cache (symbol : Logic.symbol) : Logic.term list * Logic.term list =
  match Tables.Symbol_table.find_opt cache.symbol_cache symbol with
  | Some cached -> cached
  | None ->
      Tables.Symbol_table.replace cache.symbol_cache symbol ([], []);
      let env = cache.runner.env and symbols = cache.runner.symbols in
      let eval_formula = make_formula_evaluator cache ~get_limiting:(fun () -> []) in
      let result =
        match symbol with
        | Logic.Symbol.Can_call _ | Function _ ->
            let array_axioms =
              match symbol with
              | Logic.Symbol.Function
                  {
                    callee = Method { owner = Impl _; name = "model"; _ };
                    type_arguments = Types.Type ty :: _;
                  } -> (
                  match Sequence_theory.axioms_for_array_model_symbol symbol ty with
                  | Some (elem, axiom) -> axiom :: sequence_axioms cache elem
                  | None -> [])
              | Logic.Symbol.Function { callee; type_arguments = [ Types.Type elem ] }
                when is_sequence_symbol callee ->
                  sequence_axioms cache elem
              | _ -> []
            in
            let contract_axioms, extra_scan =
              match Tables.Symbol_table.find_opt cache.contracts symbol with
              | None -> ([], [])
              | Some { definition; contract; function_symbol; can_call_symbol } -> (
                  match Tables.Symbol_table.find_opt cache.symbol_cache function_symbol with
                  | Some cached when symbol <> function_symbol -> cached
                  | _ ->
                      let find_induction_premise =
                        Option.value cache.runner.find_induction_premise
                          ~default:(fun ~callee:_ _ ~substitution:_ ~inputs:_ ->
                            Some (Logic.Boolean true))
                      in
                      let computed =
                        Contract_theory.axioms_for_contract env symbols
                          ~eval_formula:
                            (make_formula_evaluator cache ~get_limiting:(fun () ->
                                 [ function_symbol ]))
                          ~induction_bound:cache.runner.induction_bound ~find_induction_premise
                          ~note_undecided:(fun condition ->
                            cache.undecided <- add_unique cache.undecided condition)
                          definition contract function_symbol can_call_symbol
                      in
                      Tables.Symbol_table.replace cache.symbol_cache function_symbol computed;
                      computed)
            in
            (array_axioms @ contract_axioms, extra_scan)
        | _ ->
            let axioms =
              match symbol with
              | Logic.Symbol.Named_term inner -> [ Logic.equal (Logic.Symbol symbol) inner ]
              | Valid ty -> Validity_theory.axioms_for_valid env ~eval_formula ty
              | Field { type_; variant; field }
                when Tables.Type_table.mem cache.sequence_elements (Types.erase_views type_)
                     && not (Contracts.has_invariants env type_) ->
                  Sequence_theory.axioms_for_element_field env type_ ~variant ~field
              | Rank ty ->
                  snd (Arithmetic_theory.axioms_for_rank env ~declare:(Symbols.declare symbols) ty)
              | Sequence_range elem -> sequence_axioms cache elem
              | Model ty | Capacity ty ->
                  let elem_opt, model_axioms = Sequence_theory.axioms_for_model env ty in
                  model_axioms @ Option.fold ~none:[] ~some:(sequence_axioms cache) elem_opt
              | Constant _ | Evaluated (Constant_value _) -> (
                  let eval_const { path; substitution; try_inline } =
                    let const_axioms, const_notes =
                      Arithmetic_theory.axioms_for_constant env symbols
                        ~eval_initializer:(Body_eval.eval_initializer cache.runner)
                        ~path ~substitution ~try_inline symbol
                    in
                    List.iter (register_note cache) const_notes;
                    const_axioms
                  in
                  match (Tables.Symbol_table.find_opt cache.constants symbol, symbol) with
                  | Some entry, _ -> eval_const entry
                  | None, Evaluated (Constant_value path) ->
                      eval_const { path; substitution = Types.no_substitution; try_inline = false }
                  | None, _ -> [])
              | Limited { callee; type_arguments } ->
                  Option.fold ~none:[]
                    ~some:(fun arg_sorts ->
                      [
                        Contract_theory.axioms_for_limited_link
                          ~fn_symbol:(Logic.Symbol.Function { callee; type_arguments })
                          ~limited_symbol:symbol arg_sorts;
                      ])
                    (Symbols.find_argument_sorts symbols symbol)
              | Potential_measure elem -> Potentials.axioms_for_potential_measure env symbols elem
              | Method_cost { metric; method_; trait_arguments; self_type } ->
                  let cost_axioms, cost_notes, is_unbounded =
                    Method_costs.axioms_for_method_cost env symbols ~eval_formula
                      ~eval_body_cost:(Body_eval.eval_body_cost cache.runner)
                      metric method_ ~trait_arguments self_type
                  in
                  List.iter (register_note cache) cost_notes;
                  if is_unbounded then
                    Tables.Symbol_table.replace cache.unbounded_method_costs symbol
                      (method_, self_type);
                  cost_axioms
              | sym when sym = Costs.credit_symbol ->
                  Arithmetic_theory.axioms_for_potential_credit symbols sym
              | _ -> []
            in
            (axioms, [])
      in
      Tables.Symbol_table.replace cache.symbol_cache symbol result;
      result

let memoize_term cache key compute =
  match Tables.Term_table.find_opt cache.term_cache key with
  | Some axioms -> axioms
  | None ->
      Tables.Term_table.replace cache.term_cache key [];
      let axioms = compute () in
      Tables.Term_table.replace cache.term_cache key axioms;
      axioms

let close cache ~facts ~goal =
  let seen_symbols = Tables.Symbol_table.create 64 in
  let seen_match_symbols = Tables.Symbol_table.create 32 in
  let seen_terms = Tables.Term_table.create 16 in
  let seen_powers = Tables.Term_table.create 8 in
  let seen_logs = Tables.Term_table.create 8 in
  let seen_axioms = Tables.Term_table.create 64 in
  let head_counts = Tables.Path_table.create 32 in
  let type_size_limit = ref max_derived_type_margin in
  let emitted = ref [] in
  let queue = Queue.create () in
  let enqueue depth term = if depth <= max_closure_depth then Queue.push (depth, term) queue in
  let emit ~depth ~scan axiom =
    match axiom with
    | Logic.Boolean true -> ()
    | axiom when not (Tables.Term_table.mem seen_axioms axiom) ->
        Tables.Term_table.add seen_axioms axiom ();
        emitted := axiom :: !emitted;
        if scan then enqueue (depth + 1) axiom
    | _ -> ()
  in
  let emit_ground = emit ~depth:0 ~scan:false in
  let expand_symbol depth sym =
    let sym_axioms, extra_scan = compute_symbol_axioms cache sym in
    List.iter (emit ~depth ~scan:true) sym_axioms;
    List.iter (enqueue (depth + 1)) extra_scan
  in
  let can_expand_symbol depth sym =
    let size = symbol_type_size sym in
    if depth = 0 then (
      type_size_limit := max !type_size_limit (size + max_derived_type_margin);
      true)
    else if depth > max_closure_depth || size > !type_size_limit then false
    else
      match symbol_path sym with
      | None -> true
      | Some head ->
          let count = Option.value ~default:0 (Tables.Path_table.find_opt head_counts head) in
          if count >= max_head_instantiations then false
          else (
            Tables.Path_table.replace head_counts head (count + 1);
            true)
  in
  let rec add_power base exponent ~with_step =
    let key = Logic.Apply (Logic.Symbol.Integer_power, [ base; exponent ]) in
    match Tables.Term_table.find_opt seen_powers key with
    | Some (_, _, true) -> ()
    | Some (_, _, false) when not with_step -> ()
    | existing -> (
        if existing = None && Tables.Term_table.length seen_powers < max_order_terms then
          Tables.Term_table.iter
            (fun _ (other_base, other_exp, _) ->
              if other_base = base then
                emit_ground (Arithmetic_theory.make_power_order base exponent other_exp))
            seen_powers;
        Tables.Term_table.replace seen_powers key (base, exponent, with_step);
        let basic, (step_axiom, previous) = Arithmetic_theory.make_power_facts base exponent in
        if existing = None then List.iter emit_ground basic;
        if with_step then (
          emit_ground step_axiom;
          add_power base previous ~with_step:false);
        match (base, exponent) with
        | Logic.Integer base_value, Logic.Integer exp_value
          when Z.sign exp_value >= 0
               && Z.leq exp_value (Z.of_int 256)
               && (Z.equal base_value Z.zero
                  || Z.equal (Z.abs base_value) Z.one
                  || Z.numbits (Z.abs base_value) * Z.to_int exp_value <= max_power_bits) ->
            emit_ground (Logic.equal key (Logic.Integer (Z.pow base_value (Z.to_int exp_value))))
        | _ -> ())
  in
  let rec add_log arg ~halving =
    match Tables.Term_table.find_opt seen_logs arg with
    | Some true -> ()
    | Some false when not halving -> ()
    | existing -> (
        if existing = None && Tables.Term_table.length seen_logs < max_order_terms then
          Tables.Term_table.iter
            (fun other _ -> emit_ground (Arithmetic_theory.make_log_order arg other))
            seen_logs;
        Tables.Term_table.replace seen_logs arg halving;
        let log_axioms, half = Arithmetic_theory.make_log_facts arg ~halving in
        List.iter emit_ground log_axioms;
        Option.iter (fun half -> add_log half ~halving:false) half;
        match arg with
        | Logic.Integer limit ->
            emit_ground
              (Logic.equal
                 (Logic.Apply (Logic.Symbol.Integer_log, [ arg ]))
                 (Logic.int (if Z.sign limit <= 0 then 0 else Z.numbits limit)))
        | _ -> ())
  in
  let expand_term depth key compute =
    if not (Tables.Term_table.mem seen_terms key) then (
      Tables.Term_table.add seen_terms key ();
      List.iter (emit ~depth ~scan:true) (memoize_term cache key compute))
  in
  let scan_term depth term =
    Logic.iter_subterms
      (fun ~bound subterm ->
        let is_closed expr = not (Logic.mentions (List.map fst bound) expr) in
        let visit_symbol sym =
          if not (List.mem_assoc sym bound) then (
            Option.iter
              (fun normalized -> Tables.Symbol_table.replace seen_match_symbols normalized ())
              (normalize_match_symbol sym);
            if (not (Tables.Symbol_table.mem seen_symbols sym)) && can_expand_symbol depth sym then (
              Tables.Symbol_table.add seen_symbols sym ();
              expand_symbol depth sym))
        in
        match subterm with
        | Logic.Symbol sym | Is (sym, _) -> visit_symbol sym
        | Apply (sym, args) -> (
            visit_symbol sym;
            match (sym, args) with
            | Logic.Symbol.Integer_power, [ base; exp ] when is_closed subterm ->
                add_power base exp ~with_step:true
            | Integer_log, [ arg ] when is_closed subterm -> add_log arg ~halving:true
            | Potential declared, [ arg ]
              when is_closed subterm && (depth = 0 || type_size declared <= !type_size_limit) ->
                expand_term depth subterm (fun () ->
                    Potentials.axioms_for_potential cache.runner.env cache.runner.symbols
                      ~eval_formula:(make_formula_evaluator cache ~get_limiting:(fun () -> []))
                      declared arg)
            | Callback_cost { metric; sort }, [ arg ] when is_closed subterm ->
                expand_term depth subterm (fun () ->
                    Method_costs.axioms_for_callback_cost cache.runner.env
                      ~find_lambda_cost:(Charges.find_lambda_cost cache.lambda_costs)
                      metric sort arg)
            | _ -> ())
        | Integer _ | Boolean _ | Bits _ | Operation _ | Forall _ | Exists _ -> ())
      term
  in
  List.iter (enqueue 0) facts;
  enqueue 0 goal;
  let rec drain round =
    while not (Queue.is_empty queue) do
      let depth, term = Queue.pop queue in
      scan_term depth term
    done;
    if round < max_drain_rounds then (
      let added = ref false in
      Tables.Symbol_table.iter
        (fun sym () ->
          if not (Tables.Symbol_table.mem cache.symbol_cache sym) then (
            expand_symbol round sym;
            added := true))
        seen_symbols;
      List.iter
        (fun request ->
          List.iter
            (fun (axiom, match_syms) ->
              if
                (not (Tables.Term_table.mem seen_axioms axiom))
                && (match_syms = []
                   || List.exists (Tables.Symbol_table.mem seen_match_symbols) match_syms)
              then (
                emit ~depth:round ~scan:true axiom;
                added := true))
            (compute_law_axioms cache request))
        cache.law_requests;
      if !added then drain (round + 1))
  in
  drain 0;
  List.rev !emitted

let add_quantifier_facts cache term =
  if Tables.Term_table.length cache.quantifier_facts = 0 then term
  else
    let rec walk positive term =
      let facts =
        Logic.conjunction
          (Option.value ~default:[] (Tables.Term_table.find_opt cache.quantifier_facts term))
      in
      match term with
      | Logic.Forall (symbols, trigger, body) when positive ->
          Logic.Forall (symbols, trigger, Logic.( ==> ) facts (walk positive body))
      | Logic.Exists (symbols, body) when not positive ->
          Logic.Exists (symbols, Logic.( &&& ) facts (walk positive body))
      | Logic.Operation (((And | Or) as operator), parts) ->
          Logic.Operation (operator, List.map (walk positive) parts)
      | Logic.Operation (Implies, [ premise; conclusion ]) ->
          Logic.Operation (Implies, [ walk (not positive) premise; walk positive conclusion ])
      | Logic.Operation (Ite, [ condition; then_; else_ ]) ->
          Logic.Operation (Ite, [ condition; walk positive then_; walk positive else_ ])
      | Logic.Operation (Not, [ inner ]) -> Logic.Operation (Not, [ walk (not positive) inner ])
      | term -> term
    in
    walk true term

let list_holes cache = List.sort_uniq compare cache.holes
let list_undecided cache = List.rev cache.undecided
let list_evaluated_constants cache = List.rev cache.evaluated_constants
let find_withheld cache symbol = Tables.Symbol_table.find_opt cache.withheld symbol

let list_unbounded_method_costs cache term =
  List.sort_uniq compare
    (List.filter_map
       (Tables.Symbol_table.find_opt cache.unbounded_method_costs)
       (Logic.list_free_constants term))
