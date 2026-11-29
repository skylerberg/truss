type access_region = Single of Logic.term | Slice of { start : Logic.term; stop : Logic.term }

type callback_context = {
  cb_source : Env.source;
  cb_substitution : Types.substitution;
  cb_locals : Logic.term Locals.t;
  cb_types : Types.ty Locals.t;
}

type callable_knowledge =
  | Lambda_body of {
      body : int;
      captures : (Core.local * Types.ty * Logic.term * bool) list;
      type_ : Types.ty;
    }
  | Named_function of { path : Path.t; instantiation : Types.instantiation; type_ : Types.ty }
  | Callback_parameter of {
      name : string;
      contract : Mir.callback;
      inherited : callback_context option;
    }
  | Unknown_callable

type passed_arg = {
  position : int;
  mode : Language.Mode.t;
  place : Mir.place option;
  type_ : Types.ty;
  declared_type : Types.ty;
  term : Logic.term;
}

type lend_target =
  | Storage_element of {
      storage_place : Mir.place;
      storage_type : Types.ty;
      element_type : Types.ty;
      index : Logic.term;
      origin : Core.origin;
      location : Obligation.location;
    }
  | Contract_call of {
      origin : Core.origin;
      location : Obligation.location;
      callee : Callee.t;
      definition : Callee.definition;
      contract : Contracts.contract;
      passed_args : passed_arg list;
      lent_term : Logic.term;
      part_type : Types.ty;
      declared_part_type : Types.ty;
      is_recursive : bool;
    }

and active_lend = { part_key : Locals.local; part_type : Types.ty; target : lend_target }

and element_access = {
  node : Core.id;
  region : access_region;
  guard : Logic.term;
  origin : Core.origin;
}

and cost_state = {
  spent : (Costs.counter * Logic.term) list;
  conditional_counters : Costs.counter list;
}

and t = {
  locals : Logic.term Locals.t;
  types : Types.ty Locals.t;
  old_locals : Logic.term Locals.t;
  aliases : (Logic.term * Mir.place) list Locals.t;
  changed_in_place : Mir.local list;
  valid_terms : (Types.ty * Logic.term) list;
  visited : Logic.term option;
  active_lends : active_lend list;
  element_accesses : element_access list;
  callables : (Logic.term * callable_knowledge) list;
  costs : cost_state;
  provided_blocks : Mir.provided list list;
}

let empty =
  {
    locals = Locals.empty;
    types = Locals.empty;
    old_locals = Locals.empty;
    aliases = Locals.empty;
    changed_in_place = [];
    valid_terms = [];
    visited = None;
    active_lends = [];
    element_accesses = [];
    callables = [];
    costs = { spent = []; conditional_counters = [] };
    provided_blocks = [];
  }

let init_costs store sources =
  let spent, conditional_counters =
    List.fold_left
      (fun (spent, conds) (counter, holds_when) ->
        let spent =
          if List.mem_assoc counter spent then spent else (counter, Logic.int 0) :: spent
        in
        let conds = if holds_when = [] || List.mem counter conds then conds else counter :: conds in
        (spent, conds))
      (store.costs.spent, store.costs.conditional_counters)
      sources
  in
  { store with costs = { spent; conditional_counters } }

let spend store delta =
  match store.costs.spent with
  | [] -> store
  | entries ->
      let spent =
        List.map
          (fun (counter, total) ->
            match delta counter with
            | Logic.Integer amount when Z.equal amount Z.zero -> (counter, total)
            | added -> (counter, Logic.add total added))
          entries
      in
      { store with costs = { store.costs with spent } }

let lookup_spent store counter =
  match List.assoc_opt counter store.costs.spent with
  | Some amount -> amount
  | None -> Env.raise_bug "a store is asked for the amount of a counter that it does not count"

let set_spent store spent = { store with costs = { store.costs with spent } }
let is_conditional_counter store counter = List.mem counter store.costs.conditional_counters

let push_provided store provided =
  { store with provided_blocks = provided :: store.provided_blocks }

let bind store key ty term =
  { store with locals = Locals.add key term store.locals; types = Locals.add key ty store.types }

let with_visited store visited = { store with visited }
let add_lend store lend = { store with active_lends = lend :: store.active_lends }

let pop_lends predicate store =
  let matching, remaining = List.partition predicate store.active_lends in
  (matching, { store with active_lends = remaining })

let pop_lends_for_locals store keys =
  if keys = [] then ([], store) else pop_lends (fun lend -> List.mem lend.part_key keys) store

let pop_all_lends store = (store.active_lends, { store with active_lends = [] })

let record_element_access store access =
  { store with element_accesses = access :: store.element_accesses }

let record_callable store term knowledge =
  { store with callables = (term, knowledge) :: List.remove_assoc term store.callables }

let find_callable store term = List.assoc_opt term store.callables
let snapshot_old store = { store with old_locals = store.locals }

let mark_changed store local =
  if List.mem local store.changed_in_place then store
  else { store with changed_in_place = local :: store.changed_in_place }

let is_changed store local = List.mem local store.changed_in_place

let note_valid store ty term =
  let ty = Types.erase_views ty in
  if List.mem (ty, term) store.valid_terms then store
  else { store with valid_terms = (ty, term) :: store.valid_terms }

let is_known_valid store ty term = List.mem (Types.erase_views ty, term) store.valid_terms

let remove_locals store keys =
  List.fold_left
    (fun acc key ->
      { acc with locals = Locals.remove key acc.locals; aliases = Locals.remove key acc.aliases })
    store keys

let merge ?vc ?symbols ~condition left right =
  let types =
    Locals.merge
      (fun _ a b -> match (a, b) with Some t, _ -> Some t | None, b -> b)
      left.types right.types
  in
  let locals =
    Locals.merge
      (fun id left_val right_val ->
        match (left_val, right_val) with
        | Some a, Some b when a = b -> Some a
        | Some a, Some b -> (
            match (vc, symbols) with
            | Some vc, Some symbols -> (
                match (a, b) with
                | Logic.Boolean _, Logic.Boolean _ -> Some (Logic.ite condition a b)
                | _ ->
                    let sort =
                      match Locals.find_opt id types with
                      | Some ty -> Encoding.sort_of ty
                      | None -> Logic.Int
                    in
                    let joined = Symbols.fresh symbols "joined" sort in
                    Vc.emit_assume vc (Logic.( ==> ) condition (Logic.equal joined a));
                    Vc.emit_assume vc (Logic.( ==> ) (Logic.not_ condition) (Logic.equal joined b));
                    Some joined)
            | _ -> Some (Logic.ite condition a b))
        | Some a, None -> Some a
        | None, Some b -> Some b
        | None, None -> None)
      left.locals right.locals
  in
  let aliases =
    Locals.merge
      (fun _ a b ->
        match (a, b) with
        | Some xs, Some ys when xs = ys -> Some xs
        | Some xs, Some ys ->
            let guard_list c xs = List.map (fun (g, p) -> (Logic.( &&& ) c g, p)) xs in
            Some (guard_list condition xs @ guard_list (Logic.not_ condition) ys)
        | Some xs, None -> Some xs
        | None, Some ys -> Some ys
        | None, None -> None)
      left.aliases right.aliases
  in
  let changed_in_place =
    List.fold_left
      (fun acc local -> if List.mem local acc then acc else local :: acc)
      left.changed_in_place right.changed_in_place
  in
  let valid_terms = List.filter (fun entry -> List.mem entry right.valid_terms) left.valid_terms in
  let callables =
    List.fold_left
      (fun acc (term, knowledge) ->
        if List.mem_assoc term acc then acc else (term, knowledge) :: acc)
      left.callables right.callables
  in
  let list_renamings incoming_locals =
    Locals.fold
      (fun id joined acc ->
        match Locals.find_opt id incoming_locals with
        | Some incoming when incoming != joined && incoming <> joined -> (incoming, joined) :: acc
        | _ -> acc)
      locals []
  in
  let spent =
    Costs.join_spent left.costs.spent
      ~paths:
        [
          (condition, list_renamings left.locals, left.costs.spent);
          (Logic.not_ condition, list_renamings right.locals, right.costs.spent);
        ]
      ~name:Fun.id
  in
  let conditional_counters =
    List.fold_left
      (fun acc c -> if List.mem c acc then acc else c :: acc)
      left.costs.conditional_counters right.costs.conditional_counters
  in
  let guard_accesses c = List.map (fun a -> { a with guard = Logic.( &&& ) c a.guard }) in
  {
    left with
    locals;
    types;
    aliases;
    changed_in_place;
    valid_terms;
    element_accesses =
      guard_accesses condition left.element_accesses
      @ guard_accesses (Logic.not_ condition) right.element_accesses;
    callables;
    costs = { spent; conditional_counters };
  }

let havoc_parts vc (env : Env.t) (symbols : Symbols.t) store
    (parts : (Locals.local * string list) list) =
  let grouped =
    List.fold_left
      (fun acc (key, fields) ->
        match List.assoc_opt key acc with
        | Some existing -> (key, fields :: existing) :: List.remove_assoc key acc
        | None -> (key, [ fields ]) :: acc)
      [] parts
  in
  let havoc_value label ~entry_valid ty =
    let fresh = Symbols.fresh symbols label (Encoding.sort_of ty) in
    Vc.emit_assume vc (Encoding.make_in_range ty fresh);
    let valid_fresh = Validity_theory.make_valid_term env ty fresh in
    (match entry_valid with
    | None -> Vc.emit_assume vc valid_fresh
    | Some cond -> Vc.emit_assume vc (Logic.( ==> ) cond valid_fresh));
    fresh
  in
  List.fold_left
    (fun store (key, field_lists) ->
      match (Locals.find_opt key store.types, Locals.find_opt key store.locals) with
      | Some ty, Some current ->
          let is_valid = is_known_valid store ty current in
          let entry_valid =
            if is_valid then None else Some (Validity_theory.make_valid_term env ty current)
          in
          if not (List.exists (( = ) []) field_lists) then
            let next, valids =
              List.fold_left
                (fun (value, valids) fields ->
                  let replaced = ref None in
                  match
                    Encoding.replace_part env ty value fields (fun part_ty _ ->
                        let fresh = havoc_value "loop.part" ~entry_valid part_ty in
                        if is_valid then replaced := Some (part_ty, fresh);
                        fresh)
                  with
                  | Some next ->
                      (next, Option.fold ~none:valids ~some:(fun p -> p :: valids) !replaced)
                  | None ->
                      let fresh = havoc_value "loop.havoc" ~entry_valid ty in
                      (fresh, if is_valid then (ty, fresh) :: valids else valids))
                (current, []) field_lists
            in
            List.fold_left (fun s (t, v) -> note_valid s t v) (bind store key ty next) valids
          else
            let fresh = havoc_value "loop.havoc" ~entry_valid ty in
            let bound = bind store key ty fresh in
            if is_valid then note_valid bound ty fresh else bound
      | Some ty, None ->
          let fresh = havoc_value "loop.havoc" ~entry_valid:None ty in
          note_valid (bind store key ty fresh) ty fresh
      | None, _ -> store)
    store grouped

let keep_core_locals map =
  Locals.filter
    (fun key _ -> match key with Locals.Core_local _ -> true | Mir_local _ -> false)
    map

let strip_mir_locals store =
  {
    store with
    locals = keep_core_locals store.locals;
    types = keep_core_locals store.types;
    old_locals = keep_core_locals store.old_locals;
    aliases = keep_core_locals store.aliases;
  }

let to_spec_context (runner : Spec.runner) ~source ~substitution ?result ?final_result
    ?(holds_when = []) store : Spec.context =
  let stripped = strip_mir_locals store in
  {
    runner;
    source;
    substitution;
    locals = stripped.locals;
    types = stripped.types;
    old_locals = stripped.old_locals;
    result;
    final_result;
    visited = store.visited;
    lambdas = [||];
    binders = [];
    holds_when;
    evaluating_requires = [];
    limiting = [];
  }
