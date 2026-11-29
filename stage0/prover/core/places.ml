type spec_state = {
  in_axiom : bool;
  result : Logic.term option;
  final_result : Logic.term option;
  binders : (Logic.symbol * Logic.sort * Logic.term) list;
  holds_when : Types.condition;
  evaluating_requires : Path.t list;
  limiting : Logic.symbol list;
  expected_sort : Logic.sort;
}

type context = {
  runner : Spec.runner;
  lambda_costs : Charges.lambda_costs;
  source : Env.source;
  substitution : Types.substitution;
  is_ghost : bool;
  spec : spec_state option;
  lambdas : Mir.body array;
  charges : Charges.tracker option;
  termination : Termination.t option;
  infos : Mir.local_info array;
  provided_mut : Mir.place list;
  bound_vars : Logic.symbol list;
}

type exit_edge = { path : Logic.term list; store : Store.t }
type return_exit = { edge : exit_edge; value : Logic.term option; origin : Core.origin }

type yield_exit = {
  edge : exit_edge;
  mode : Language.Mode.t;
  value : Logic.term;
  yielded : Mir.yielded;
  origin : Core.origin;
}

type cancel_exit = {
  edge : exit_edge;
  winner : Mir.local;
  number : int;
  returned_key : Locals.local option;
}

type exits = {
  breaks : exit_edge list;
  continues : exit_edge list;
  returns : return_exit list;
  yields : yield_exit list;
  cancels : cancel_exit list;
}

type outcome = { fallthrough : Store.t option; exits : exits }
type block_outcome = { value : (Store.t * Logic.term) option; exits : exits }

type pending_write = {
  inv_vc : Vc.block;
  commit_vc : Vc.block;
  valid_roots : (Types.ty * Logic.term) list;
}

let make_context ?lambda_costs ?(is_ghost = false) ?spec ?(lambdas = [||]) ?charges ?termination
    runner ~source ~substitution ~infos =
  {
    runner;
    lambda_costs = Option.value lambda_costs ~default:(Charges.create_lambda_costs ());
    source;
    substitution;
    is_ghost;
    spec;
    lambdas;
    charges;
    termination;
    infos;
    provided_mut = [];
    bound_vars = [];
  }

let empty_pending_write = { inv_vc = []; commit_vc = []; valid_roots = [] }

let combine_pending_writes writes =
  {
    inv_vc = List.concat_map (fun w -> w.inv_vc) writes;
    commit_vc = List.concat_map (fun w -> w.commit_vc) writes;
    valid_roots = List.concat_map (fun w -> w.valid_roots) writes;
  }

let finalize_write vc store pending =
  Vc.emit_block vc pending.inv_vc;
  Vc.emit_block vc pending.commit_vc;
  List.fold_left (fun s (ty, term) -> Store.note_valid s ty term) store pending.valid_roots

let empty_exits = { breaks = []; continues = []; returns = []; yields = []; cancels = [] }

let has_exits (exits : exits) =
  exits.breaks <> [] || exits.continues <> [] || exits.returns <> [] || exits.yields <> []
  || exits.cancels <> []

let continue_with store = { fallthrough = Some store; exits = empty_exits }
let terminated = { fallthrough = None; exits = empty_exits }
let empty_block_outcome = { value = None; exits = empty_exits }

let map_exit_edges fn (exits : exits) =
  {
    breaks = List.map fn exits.breaks;
    continues = List.map fn exits.continues;
    returns = List.map (fun (r : return_exit) -> { r with edge = fn r.edge }) exits.returns;
    yields = List.map (fun (y : yield_exit) -> { y with edge = fn y.edge }) exits.yields;
    cancels = List.map (fun (c : cancel_exit) -> { c with edge = fn c.edge }) exits.cancels;
  }

let guard_exits cond exits =
  if cond = Logic.Boolean true then exits
  else map_exit_edges (fun edge -> { edge with path = cond :: edge.path }) exits

let append_exits (first : exits) (second : exits) =
  {
    breaks = first.breaks @ second.breaks;
    continues = first.continues @ second.continues;
    returns = first.returns @ second.returns;
    yields = first.yields @ second.yields;
    cancels = first.cancels @ second.cancels;
  }

let map_exit_stores fn exits =
  map_exit_edges (fun edge -> { edge with store = fn edge.store }) exits

let merge_exit_stores = function
  | [] -> None
  | [ (_, store) ] -> Some store
  | (_, first) :: rest ->
      Some (List.fold_left (fun acc (cond, s) -> Store.merge ~condition:cond s acc) first rest)

let merge_return_values (returns : return_exit list) =
  let pairs =
    List.filter_map
      (fun (ret : return_exit) ->
        Option.map (fun value -> (Logic.conjunction ret.edge.path, value)) ret.value)
      returns
  in
  match List.rev pairs with
  | [] -> None
  | (_, last) :: rest ->
      Some (List.fold_left (fun acc (cond, value) -> Logic.ite cond value acc) last rest)

let resolve_aliases (ctx : context) (store : Store.t) (place : Mir.place) =
  let rec resolve seen (place : Mir.place) =
    match place.root with
    | Local local -> (
        let key = Locals.make_key ctx.infos local in
        if List.mem key seen then [ (Logic.Boolean true, place) ]
        else
          match Locals.find_opt key store.aliases with
          | Some bound ->
              List.concat_map
                (fun (bound_on, bound_place) ->
                  List.map
                    (fun (cond, (resolved : Mir.place)) ->
                      ( Logic.( &&& ) bound_on cond,
                        { resolved with projections = resolved.projections @ place.projections } ))
                    (resolve (key :: seen) bound_place))
                bound
          | None -> [ (Logic.Boolean true, place) ])
    | Constant _ | Literal _ -> [ (Logic.Boolean true, place) ]
  in
  resolve [] place

let find_operand_origin : Mir.operand -> Core.origin option = function
  | Use { origin; _ } | Borrow { origin; _ } | Take { origin; _ } -> Some origin
  | Immediate _ -> None

let note_element_access vc (ctx : context) (store : Store.t) ~node ~origin
    ?(guard = Logic.Boolean true) region =
  let access_vc, store =
    Disjointness.note_access ctx.runner.env ~source:ctx.source ~is_ghost:ctx.is_ghost store ~node
      ~origin ~guard region
  in
  Vc.emit_block vc access_vc;
  store

let should_track_accesses (ctx : context) =
  (not ctx.is_ghost) && Option.is_none ctx.spec
  && Env.is_home ctx.runner.env ctx.source
  && ctx.runner.env.lookups.list_must_be_disjoint ctx.source.key <> []

let resolve_range_stop env base_type current start_term = function
  | Some t -> t
  | None -> (
      match Sequences.model_of env base_type current with
      | Some (elem, model) -> Sequences.make_length elem model
      | None -> start_term)

let rec read_root vc (ctx : context) (store : Store.t) = function
  | Mir.Local local -> (
      match Locals.find_opt (Locals.make_key ctx.infos local) store.locals with
      | Some term -> (store, term)
      | None ->
          let kind =
            match ctx.infos.(local).kind with
            | Source { local = Self; _ } -> "self"
            | Source { local = src; _ } -> Option.value (Mir.find_local_name src) ~default:"unnamed"
            | Temporary -> Printf.sprintf "temporary#%d" local
            | Lent _ -> Printf.sprintf "lent#%d" local
          in
          Env.raise_bug "`%s` reads an unbound local `%s`"
            (Resolve.Names.show_key ctx.source.key)
            kind)
  | Constant { path; substitution = const_sub } ->
      let combined = Types.substitute_substitution ctx.substitution const_sub in
      let term, assumes, notes =
        Arithmetic_theory.constant_term ctx.runner.env ctx.runner.symbols path combined
      in
      Vc.emit_notes vc notes;
      Vc.emit_assumes vc assumes;
      (store, term)
  | Literal { value; type_ } ->
      let env = ctx.runner.env in
      let ty = Encoding.substitute_type env ctx.substitution type_ in
      let term, assumes = Sequences.eval_literal env ctx.runner.symbols value ty in
      Vc.emit_assumes vc assumes;
      (Store.note_valid store ty term, term)

and walk_resolved vc (ctx : context) (store : Store.t) ~record_accesses ~guard ~emit_checks
    (place : Mir.place) =
  let env = ctx.runner.env and symbols = ctx.runner.symbols in
  let store, root_term = read_root vc ctx store place.root in
  let _, store, term =
    List.fold_left
      (fun (prefix, store, current) (projection : Mir.projection) ->
        let base_type =
          Encoding.compute_place_type env ctx.substitution ctx.infos
            { place with projections = prefix }
        in
        let next_prefix = prefix @ [ projection ] in
        match projection with
        | Field field | Variant_field { field; _ } ->
            if Encoding.find_constructors env base_type = None then
              Env.raise_unsupported Whole_definition (Hidden_field_of base_type);
            let variant =
              match projection with Variant_field { variant; _ } -> Some variant | _ -> None
            in
            let selected = Encoding.select_field env base_type variant field current in
            (if emit_checks then
               let field_type =
                 Encoding.compute_place_type env ctx.substitution ctx.infos
                   { place with projections = next_prefix }
               in
               Vc.emit_assume vc (Encoding.make_in_range field_type selected));
            (next_prefix, store, selected)
        | Element { node; index; origin; _ } ->
            let idx_term = read_operand vc ctx store index in
            let ev =
              Sequences.read_element env ~source:ctx.source ~origin ~is_ghost:(not emit_checks)
                base_type current idx_term
            in
            if emit_checks then Vc.emit_evaluated vc ev;
            let store =
              if record_accesses then
                note_element_access vc ctx store ~node ~origin ~guard (Store.Single idx_term)
              else store
            in
            (next_prefix, store, ev.term)
        | Range { node; start; stop; origin; _ } ->
            let start_term = read_operand vc ctx store start in
            let stop_opt = Option.map (read_operand vc ctx store) stop in
            let ev =
              Sequences.read_range env symbols ~source:ctx.source ~origin
                ~is_ghost:(not emit_checks) base_type current start_term stop_opt
            in
            if emit_checks then Vc.emit_evaluated vc ev;
            let store =
              if record_accesses then
                let resolved_stop = resolve_range_stop env base_type current start_term stop_opt in
                note_element_access vc ctx store ~node ~origin ~guard
                  (Store.Slice { start = start_term; stop = resolved_stop })
              else store
            in
            (next_prefix, store, ev.term))
      ([], store, root_term) place.projections
  in
  (store, term)

and read_place_inner vc (ctx : context) (store : Store.t) ~record_accesses (place : Mir.place) =
  let track = record_accesses && should_track_accesses ctx in
  if Option.is_some ctx.spec then
    walk_resolved vc ctx store ~record_accesses:false ~guard:(Logic.Boolean true) ~emit_checks:true
      place
  else
    match List.rev (resolve_aliases ctx store place) with
    | [] -> Env.raise_bug "a place with no alias resolution"
    | [ (guard, resolved) ] ->
        walk_resolved vc ctx store ~record_accesses:track ~guard ~emit_checks:true resolved
    | (last_guard, last) :: earlier ->
        let store, last_term =
          walk_resolved vc ctx store ~record_accesses:track ~guard:last_guard ~emit_checks:true last
        in
        List.fold_left
          (fun (s, acc) (cond, resolved) ->
            let s, term =
              walk_resolved vc ctx s ~record_accesses:track ~guard:cond ~emit_checks:true resolved
            in
            (s, Logic.ite cond term acc))
          (store, last_term) earlier

and read_place vc ctx store place = snd (read_place_inner vc ctx store ~record_accesses:false place)

and read_operand_inner vc (ctx : context) (store : Store.t) ~record_accesses = function
  | Mir.Use { place; _ } | Borrow { place; _ } | Take { place; _ } ->
      read_place_inner vc ctx store ~record_accesses place
  | Immediate { value; type_ } ->
      let ty = Encoding.substitute_type ctx.runner.env ctx.substitution type_ in
      let term =
        match value with
        | Unit -> Logic.Apply (Logic.Symbol.Unit, [])
        | Integer number -> Logic.Integer number
        | Boolean truth -> Logic.Boolean truth
        | Float number -> (
            match Encoding.find_float_format ty with
            | Some format -> Operations.make_float_literal format number
            | None -> Env.raise_unsupported Whole_definition Float_literal_without_type)
      in
      (store, term)

and read_operand vc ctx store op = snd (read_operand_inner vc ctx store ~record_accesses:false op)

and read_operand_recording vc ctx store op =
  read_operand_inner vc ctx store ~record_accesses:true op

let record_place_accesses vc (ctx : context) (store : Store.t) (place : Mir.place) =
  if not (should_track_accesses ctx) then store
  else
    List.fold_left
      (fun store (guard, resolved) ->
        fst (walk_resolved vc ctx store ~record_accesses:true ~guard ~emit_checks:false resolved))
      store (resolve_aliases ctx store place)

let expand_validity vc (runner : Spec.runner) ~includes_ranges ~deep ty term =
  let eval_formula ~source ~substitution ~self ~locals ~result ~binders formula =
    let t, assumes, notes =
      Spec.eval_formula runner ~in_axiom:false ~source ~substitution ~self ~locals ~result ~binders
        formula
    in
    Vc.emit_notes vc notes;
    (t, assumes)
  in
  Validity_theory.expand_validity runner.env ~eval_formula ~validating:[] ~includes_invariants:true
    ~includes_ranges ~deep ~binders:[] ty term

let write_resolved_staged vc (ctx : context) (store : Store.t) (place : Mir.place)
    (value : Logic.term) : Store.t * pending_write =
  let env = ctx.runner.env and symbols = ctx.runner.symbols in
  let local =
    match place.root with
    | Local local -> local
    | Constant _ | Literal _ -> Env.raise_unsupported Whole_definition Constant_assignment
  in
  let key = Locals.make_key ctx.infos local in
  let root_ty = Encoding.substitute_type env ctx.substitution ctx.infos.(local).type_ in
  match place.projections with
  | [] -> (Store.bind store key root_ty value, empty_pending_write)
  | projections ->
      let rec rebuild prefix current = function
        | [] -> ([], [], value, [])
        | (projection : Mir.projection) :: rest -> (
            let base_type =
              Encoding.compute_place_type env ctx.substitution ctx.infos
                { place with projections = prefix }
            in
            let next_prefix = prefix @ [ projection ] in
            match projection with
            | Field field | Variant_field { field; _ } ->
                let variant =
                  match projection with Variant_field { variant; _ } -> Some variant | _ -> None
                in
                let inv, commit, after, accesses =
                  rebuild next_prefix
                    (Encoding.select_field env base_type variant field current)
                    rest
                in
                ( inv,
                  commit,
                  Encoding.replace_field env base_type variant field current after,
                  accesses )
            | Element { node; index; origin; _ } ->
                let idx_term = read_operand vc ctx store index in
                let read_ev =
                  Sequences.read_element env ~source:ctx.source ~origin ~is_ghost:true
                    ~assume_valid:(Option.is_none ctx.spec) base_type current idx_term
                in
                Vc.emit_assumes vc read_ev.assumptions;
                let inv, commit, after, accesses = rebuild next_prefix read_ev.term rest in
                let elem_inv_vc =
                  if rest = [] then []
                  else
                    let elem_ty =
                      Encoding.compute_place_type env ctx.substitution ctx.infos
                        { root = place.root; projections = next_prefix }
                    in
                    if Store.is_known_valid store elem_ty after then []
                    else
                      let goal, assumes =
                        expand_validity vc ctx.runner ~includes_ranges:false ~deep:true elem_ty
                          after
                      in
                      match goal with
                      | Logic.Boolean true -> []
                      | _ ->
                          Vc.assume_all assumes
                          @ [
                              Vc.Assert
                                (Vc.make_check
                                   (Env.locate env ctx.source origin)
                                   (Invariant_may_fail { type_ = elem_ty; moment = Element_changed })
                                   goal);
                            ]
                in
                let write_ev =
                  Sequences.write_element env symbols ~source:ctx.source ~origin base_type current
                    idx_term after
                in
                Vc.emit_asserts vc write_ev.bounds_checks;
                Vc.emit_assumes vc write_ev.frame_assumptions;
                let potential_vc =
                  if
                    List.exists
                      (fun ((counter : Costs.counter), _) -> counter.amortized)
                      store.costs.spent
                  then
                    Potentials.assume_element_potential_change env symbols base_type ~before:current
                      ~after:write_ev.term ~replaced:read_ev.term ~written:after
                  else []
                in
                let write_inv = if rest = [] then Vc.assert_all write_ev.invariant_checks else [] in
                ( inv @ elem_inv_vc @ write_inv,
                  commit @ Vc.assume_all write_ev.commit_assumptions @ potential_vc,
                  write_ev.term,
                  (node, origin, Store.Single idx_term) :: accesses )
            | Range { node; start; stop; origin; _ } ->
                let start_term = read_operand vc ctx store start in
                let stop_opt = Option.map (read_operand vc ctx store) stop in
                let read_ev =
                  Sequences.read_range env symbols ~source:ctx.source ~origin ~is_ghost:true
                    base_type current start_term stop_opt
                in
                Vc.emit_assumes vc read_ev.assumptions;
                let inv, commit, after, accesses = rebuild next_prefix read_ev.term rest in
                let write_ev =
                  Sequences.write_range env symbols ~source:ctx.source ~origin base_type current
                    start_term stop_opt after
                in
                Vc.emit_evaluated vc write_ev;
                let resolved_stop = resolve_range_stop env base_type current start_term stop_opt in
                ( inv,
                  commit,
                  write_ev.term,
                  (node, origin, Store.Slice { start = start_term; stop = resolved_stop })
                  :: accesses ))
      in
      let _, current = read_root vc ctx store place.root in
      let inv_vc, commit_vc, updated, accesses = rebuild [] current projections in
      let store =
        List.fold_left
          (fun s (node, origin, region) -> note_element_access vc ctx s ~node ~origin region)
          store accesses
      in
      let store = Store.bind (Store.mark_changed store local) key root_ty updated in
      let valid_roots =
        match projections with Element _ :: _ -> [ (root_ty, updated) ] | _ -> []
      in
      (store, { inv_vc; commit_vc; valid_roots })

let write_place_staged vc (ctx : context) (store : Store.t) (place : Mir.place) (value : Logic.term)
    : Store.t * pending_write =
  let env = ctx.runner.env in
  let alternatives = resolve_aliases ctx store place in
  let after_store, pending =
    match alternatives with
    | [ (_, resolved) ] -> write_resolved_staged vc ctx store resolved value
    | alternatives ->
        let final_store, pendings =
          List.fold_left
            (fun (s, acc) (cond, resolved) ->
              let next, pending = write_resolved_staged vc ctx s resolved value in
              (Store.merge ~condition:cond next s, pending :: acc))
            (store, []) alternatives
        in
        (final_store, combine_pending_writes (List.rev pendings))
  in
  let after_store =
    match ctx.charges with
    | Some tracker when not ctx.is_ghost ->
        Charges.spend_enclosing_change vc tracker ~before:store ~after:after_store alternatives
          ~place_type:(fun _ p -> Encoding.compute_place_type env ctx.substitution ctx.infos p)
          ~read:(fun s p -> snd (Vc.build (fun b -> read_place b ctx s p)))
    | _ -> after_store
  in
  (after_store, pending)

let write_place vc ctx store place value =
  let store, pending = write_place_staged vc ctx store place value in
  finalize_write vc store pending
