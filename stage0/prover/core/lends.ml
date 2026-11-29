let apply_lend vc (ctx : Places.context) ?(is_recursive = false) (store : Store.t) ~origin ~part_key
    ~part_type ~declared_part_type ~mode (callee : Callee.t) (values : Store.passed_arg list) =
  let runner = ctx.runner in
  let env = runner.env and symbols = runner.symbols in
  let location = Env.locate env ctx.source origin in
  match (callee.target, values) with
  | Intrinsic { operation = Lend Storage_at; _ }, [ storage; index ] ->
      let read_ev =
        Sequences.read_storage_element env ~source:ctx.source ~origin ~is_ghost:ctx.is_ghost
          storage.type_ storage.term index.term
      in
      Vc.emit_evaluated vc read_ev;
      let store =
        match (mode, storage.place) with
        | Language.Mode.Mut, Some storage_place ->
            Store.add_lend store
              {
                part_key;
                part_type;
                target =
                  Storage_element
                    {
                      storage_place;
                      storage_type = storage.type_;
                      element_type = part_type;
                      index = index.term;
                      origin;
                      location;
                    };
              }
        | _ -> store
      in
      (store, read_ev.term)
  | Definition ({ contract = Some contract; _ } as definition), _ when mode = Language.Mode.Mut ->
      if not ctx.is_ghost then Capabilities.check_ruled_out_call vc env location callee;
      Calls.register_trait_laws vc definition;
      let store = Calls.check_argument_invariants vc runner store ~location values in
      let entries = Calls.entries_of values in
      Calls.eval_contract_requirements vc runner ~location ~callee_path:definition.path
        ~evaluating_requires:[] ~spec_binders:[]
        ~filter_capability:(Capabilities.requires_conditional_check env ~is_spec:false callee.uses)
        definition contract entries;
      let store, pending_lend, written =
        Calls.havoc_mut vc ctx store values
          ~list_modified:(Contracts.list_modified_parts env definition.path)
      in
      let lent_term = Symbols.fresh symbols "lent" (Encoding.sort_of part_type) in
      Vc.emit_assume vc (Validity_theory.make_valid_term env part_type lent_term);
      ignore
        (Calls.assume_contract_ensures vc runner definition contract ~spec_binders:[] ~entries
           ~exits:(Calls.exits_of entries written) ~result:(Some lent_term)
           ~predicate:Spec.holds_where_lent ());
      let store = Places.finalize_write vc store pending_lend in
      let store =
        Store.add_lend store
          {
            part_key;
            part_type;
            target =
              Contract_call
                {
                  origin;
                  location;
                  callee;
                  definition;
                  contract;
                  passed_args = values;
                  lent_term;
                  part_type;
                  declared_part_type;
                  is_recursive;
                };
          }
      in
      (Store.note_valid store part_type lent_term, lent_term)
  | _ ->
      Calls.apply vc ctx ~is_recursive store ~origin ~result_type:part_type
        ~declared_result_type:declared_part_type callee values

let finish_one_lend vc (ctx : Places.context) (store : Store.t) (lend : Store.active_lend) =
  let runner = ctx.runner in
  let env = runner.env and symbols = runner.symbols in
  match Locals.find_opt lend.part_key store.locals with
  | None -> store
  | Some final_val -> (
      ignore
        (Calls.assert_type_invariant ~deep:true vc runner store
           ~location:
             (match lend.target with
             | Storage_element { location; _ } | Contract_call { location; _ } -> location)
           ~moment:When_lend_ends lend.part_type final_val);
      match lend.target with
      | Storage_element { storage_place; storage_type; index; origin; _ } ->
          let current = Places.read_place vc ctx store storage_place in
          let read_before =
            Sequences.read_element env ~source:ctx.source ~origin ~is_ghost:true
              ~assume_valid:(Option.is_none ctx.spec) storage_type current index
          in
          let write_ev =
            Sequences.write_element env symbols ~source:ctx.source ~origin storage_type current
              index final_val
          in
          Vc.emit_assumes vc write_ev.frame_assumptions;
          Vc.emit_assumes vc write_ev.commit_assumptions;
          if List.exists (fun ((counter : Costs.counter), _) -> counter.amortized) store.costs.spent
          then
            Vc.emit_block vc
              (Potentials.assume_element_potential_change env symbols storage_type ~before:current
                 ~after:write_ev.term ~replaced:read_before.term ~written:final_val);
          Places.write_place vc ctx store storage_place write_ev.term
      | Contract_call
          {
            origin;
            callee;
            definition;
            contract;
            passed_args;
            lent_term;
            declared_part_type;
            is_recursive;
            _;
          } ->
          let entries = Calls.entries_of passed_args in
          let lender = List.filter (fun (arg : Store.passed_arg) -> arg.position = 0) passed_args in
          let store, pending_end, lender_written =
            Calls.havoc_mut vc ctx store lender
              ~list_modified:(Contracts.list_modified_parts env definition.path)
          in
          let exits = Calls.exits_of entries lender_written in
          ignore
            (Calls.assume_contract_ensures vc runner definition contract ~spec_binders:[] ~entries
               ~exits ~result:(Some lent_term) ~final_result:final_val
               ~predicate:Spec.holds_at_lend_end ());
          let store = Places.finalize_write vc store pending_end in
          Calls.spend_contract_call vc ctx store callee passed_args ~origin ~definition ~contract
            ~entries ~changed:exits ~result:lent_term ~result_type:declared_part_type
            ~final:(Some final_val) ~is_recursive)

let finish_lends vc (ctx : Places.context) (store : Store.t) (lends : Store.active_lend list) =
  List.fold_left (finish_one_lend vc ctx) store lends

let lower_dead_locals vc (ctx : Places.context) (store : Store.t) (locals : Mir.local list) =
  let env = ctx.runner.env in
  let store =
    if ctx.is_ghost then store
    else
      List.fold_left
        (fun store local ->
          if Store.is_changed store local then
            let info = ctx.infos.(local) in
            let moment : Catalog.Prover.invariant_moment option =
              match info.kind with
              | Temporary -> Some Built_here
              | Source { is_var = true; local = core_local; _ } ->
                  Some
                    (At_scope_end
                       (match Mir.find_local_name core_local with
                       | Some name -> Named name
                       | None -> Compiler_local))
              | Source { is_var = false; _ } | Lent _ -> None
            in
            match (moment, Locals.find_opt (Locals.make_key ctx.infos local) store.locals) with
            | Some moment, Some term ->
                let ty = Encoding.substitute_type env ctx.substitution info.type_ in
                Calls.assert_type_invariant ~deep:true vc ctx.runner store
                  ~location:(Env.locate env ctx.source info.origin)
                  ~moment ty term
            | _ -> store
          else store)
        store locals
  in
  let keys = List.map (Locals.make_key ctx.infos) locals in
  let popped, store = Store.pop_lends_for_locals store keys in
  let store = finish_lends vc ctx store popped in
  Store.remove_locals store keys

let rec eval_yielded vc (ctx : Places.context) (store : Store.t) (yielded : Mir.yielded) =
  let env = ctx.runner.env in
  match yielded with
  | Part operand -> Places.read_operand vc ctx store operand
  | Built { variant; fields; type_ } -> (
      let ty = Encoding.substitute_type env ctx.substitution type_ in
      let field_terms =
        List.map (fun (name, sub) -> (name, eval_yielded vc ctx store sub)) fields
      in
      match Encoding.find_constructors env ty with
      | Some shape ->
          let shaped = Option.value (List.assoc_opt variant shape) ~default:[] in
          let args =
            List.map
              (fun (name, _) ->
                match List.assoc_opt name field_terms with
                | Some term -> term
                | None ->
                    Env.raise_bug "a yielded construction of %s without field %s" (Types.show ty)
                      name)
              shaped
          in
          Logic.Apply (Encoding.make_constructor_symbol ty variant, args)
      | None -> Symbols.fresh ctx.runner.symbols "yielded" (Encoding.sort_of ty))

let write_yielded vc (runner : Spec.runner) ~source ~substitution ~infos (store : Store.t)
    (yielded : Mir.yielded) (final_val : Logic.term) =
  let ctx = Places.make_context runner ~is_ghost:true ~source ~substitution ~infos in
  let rec write acc value = function
    | Mir.Part (Use { place; _ } | Borrow { place; _ } | Take { place; _ }) ->
        Places.write_place vc ctx acc place value
    | Mir.Part (Immediate _) -> acc
    | Mir.Built { variant; fields; type_ } ->
        let ty = Encoding.substitute_type runner.env substitution type_ in
        List.fold_left
          (fun acc (name, sub) ->
            write acc (Encoding.select_field runner.env ty variant name value) sub)
          acc fields
  in
  write store final_val yielded
