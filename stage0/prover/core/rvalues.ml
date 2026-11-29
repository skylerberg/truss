let lower vc (ctx : Places.context) (store : Store.t) (value : Mir.rvalue) ~origin ~result_type =
  let env = ctx.runner.env and symbols = ctx.runner.symbols in
  let location = Env.locate env ctx.source origin in
  let is_spec = Option.is_some ctx.spec in
  let read op = Places.read_operand vc ctx store op in
  match value with
  | Compare { comparison; left; right } ->
      let left_ty = Encoding.substitute_type env ctx.substitution (Mir.extract_operand_type left) in
      (store, Operations.compare_terms left_ty comparison (read left) (read right))
  | Not inner -> (store, Logic.not_ (read inner))
  | Is_variant { place; variant } ->
      let ty = Encoding.compute_place_type env ctx.substitution ctx.infos place in
      if Encoding.find_constructors env ty = None then
        Env.raise_unsupported location (Hidden_variant_of ty);
      ( store,
        Logic.Is
          (Encoding.make_constructor_symbol ty (Some variant), Places.read_place vc ctx store place)
      )
  | Value_parameter parameter ->
      let rec resolve (value : Types.value) =
        match value with
        | Known number -> Logic.Integer number
        | Value_parameter p -> (
            match Types.find_argument p ctx.substitution with
            | Some (Types.Value argument) when argument <> Value_parameter p -> resolve argument
            | _ -> Logic.Symbol (Logic.Symbol.Generic_value { owner = p.owner; name = p.name }))
        | Value_variable _ -> Env.raise_unsupported Whole_definition Unsolved_size
        | Value_error _ -> Env.raise_bug "a value parameter with an error"
      in
      (store, resolve (Value_parameter parameter))
  | Convert { conversion = Widen | To_integer | To_view; value; _ } -> (store, read value)
  | Convert { conversion = From_integer; value; _ } ->
      let ev =
        Operations.convert_from_integer ~is_spec env ~source:ctx.source ~origin result_type
          (read value)
      in
      Vc.emit_evaluated vc ev;
      (store, ev.term)
  | Operation { operation; operands; type_arguments } ->
      let types =
        match
          List.filter_map
            (function
              | Types.Type ty -> Some (Encoding.substitute_type env ctx.substitution ty) | _ -> None)
            type_arguments
        with
        | [] -> [ result_type ]
        | types -> types
      in
      let res =
        Operations.eval_primitive ~is_spec env symbols ~source:ctx.source ~origin operation types
          (List.map read operands) ~arguments:(List.map Places.find_operand_origin operands)
          ~fallback:(fun () ->
            Symbols.fresh symbols
              (if is_spec then "spec_op" else "result")
              (Encoding.sort_of result_type))
      in
      Vc.emit_evaluated vc res;
      (store, res.term)
  | Construct { variant; fields; type_ } ->
      let ty = Encoding.substitute_type env ctx.substitution type_ in
      if Types.equal ty Types.unit then (store, Logic.Apply (Logic.Symbol.Unit, []))
      else
        let field_terms = List.map (fun (n, op) -> (n, read op)) fields in
        let built, shaped_fields =
          match Encoding.find_constructors env ty with
          | Some shape ->
              let shaped = Option.value (List.assoc_opt variant shape) ~default:[] in
              let args =
                List.map
                  (fun (n, _) ->
                    match List.assoc_opt n field_terms with
                    | Some term -> term
                    | None ->
                        Env.raise_bug "a construction of %s without its field %s" (Types.show ty) n)
                  shaped
              in
              (Logic.Apply (Encoding.make_constructor_symbol ty variant, args), Some shaped)
          | None -> (Symbols.fresh symbols "built" (Encoding.sort_of ty), None)
        in
        if is_spec then (store, built)
        else
          let fields_known_valid =
            match shaped_fields with
            | Some shaped ->
                List.for_all
                  (fun (name, field_ty) ->
                    (not (Contracts.has_deep_validity env field_ty))
                    ||
                    match List.assoc_opt name field_terms with
                    | Some term -> Store.is_known_valid store field_ty term
                    | None -> false)
                  shaped
            | None -> false
          in
          let goal, assumes =
            Places.expand_validity vc ctx.runner ~includes_ranges:false ~deep:false ty built
          in
          let valid_fact =
            if fields_known_valid then [ Validity_theory.make_valid_term env ty built ] else []
          in
          Vc.emit_assumes vc assumes;
          if goal <> Logic.Boolean true then
            Vc.emit_assert vc
              (Vc.make_check ~assumed:valid_fact location
                 (Invariant_may_fail { type_ = ty; moment = Built_here })
                 goal)
          else Vc.emit_assumes vc valid_fact;
          let store = if fields_known_valid then Store.note_valid store ty built else store in
          let store =
            match ctx.charges with
            | Some tracker when not ctx.is_ghost ->
                Charges.spend_declared_potential vc tracker
                  (Charges.spend_construction tracker store ty variant)
                  ty built
            | _ -> store
          in
          (store, built)
  | Array elements ->
      let term, assumes = Sequences.build_array env symbols result_type (List.map read elements) in
      Vc.emit_assumes vc assumes;
      (store, term)
  | Function_value { path; instantiation; _ } ->
      let type_arguments =
        List.map
          (function
            | Types.Type ty -> Types.Type (Encoding.substitute_type env ctx.substitution ty)
            | other -> other)
          instantiation.type_arguments
      in
      let fn_val_sym = Logic.Symbol.Function_value { callee = path; type_arguments } in
      Symbols.declare symbols (Logic.Constant (fn_val_sym, Encoding.sort_of result_type));
      (store, Logic.Symbol fn_val_sym)
  | Operand operand ->
      if is_spec then (store, read operand) else Places.read_operand_recording vc ctx store operand
  | Copy copied_operand ->
      let store, term =
        if is_spec then (store, read copied_operand)
        else Places.read_operand_recording vc ctx store copied_operand
      in
      let store =
        match ctx.charges with
        | Some tracker when (not is_spec) && not ctx.is_ghost ->
            let declared =
              Encoding.substitute_declared_type env ctx.substitution
                (Mir.extract_operand_type copied_operand)
            in
            let literal =
              match copied_operand with
              | Borrow { place = { root = Literal { value; _ }; projections = [] }; _ } ->
                  Some value
              | _ -> None
            in
            Charges.spend_copy ?literal vc tracker store ~declared term
        | _ -> store
      in
      (store, term)
  | Specification Result -> (
      match Option.bind ctx.spec (fun s -> s.result) with
      | Some result -> (store, result)
      | None ->
          Env.raise_bug "`%s` reads `result` outside an `ensures`"
            (Resolve.Names.show_key ctx.source.key))
  | Specification (Entry local) -> (
      match Locals.find_opt (Locals.make_key ctx.infos local) store.old_locals with
      | Some term -> (store, term)
      | None ->
          Env.raise_bug "`%s` reads the entry value of an unbound local"
            (Resolve.Names.show_key ctx.source.key))
  | Specification (Identical (first, second)) ->
      let l = read first and r = read second in
      let in_axiom = match ctx.spec with Some s -> s.in_axiom | None -> false in
      (if not in_axiom then
         let first_ty =
           Encoding.substitute_type env ctx.substitution (Mir.extract_operand_type first)
         in
         Option.iter
           (fun elem -> Vc.emit_assume vc (Sequence_theory.make_extensionality symbols elem l r))
           (Encoding.find_sequence_type_element first_ty));
      (store, Logic.equal l r)
  | Specification (Applied { function_; arguments; unconverted }) -> (
      let values = List.map read arguments in
      match (function_, values, unconverted) with
      | Log, [ arg ], [ unconverted_ty ] ->
          let ty = Encoding.substitute_type env ctx.substitution unconverted_ty in
          let log = Encoding.make_log_term arg in
          Option.iter
            (fun (_, high) ->
              Vc.emit_assume vc
                Logic.(less_equal arg (Integer high) ==> less_equal log (int (Z.numbits high))))
            (Encoding.find_bounds ty);
          (store, log)
      | Power, [ base; exponent ], _ -> (store, Encoding.make_power_term base exponent)
      | Callback_cost metric, [ fn_term ], _ ->
          let fn_ty =
            Encoding.substitute_type env ctx.substitution
              (Mir.extract_operand_type (List.hd arguments))
          in
          (store, Method_costs.make_callback_cost metric fn_ty fn_term)
      | Callback_ensures, _ :: _, _ ->
          let sorts =
            List.map
              (fun op ->
                Encoding.sort_of
                  (Encoding.substitute_type env ctx.substitution (Mir.extract_operand_type op)))
              arguments
          in
          (store, Logic.Apply (Logic.Symbol.Callback_ensures sorts, values))
      | _ -> Env.raise_unsupported location Specification_function)
  | Specification Visited -> (
      match store.visited with
      | Some visited -> (store, visited)
      | None ->
          Env.raise_bug "`%s` reads `visited` outside a `for` loop"
            (Resolve.Names.show_key ctx.source.key))
  | Specification (Map entries) ->
      let evaluated_entries =
        List.map
          (fun (k, v) ->
            (read k, read v, Option.value (Places.find_operand_origin k) ~default:origin))
          entries
      in
      let ev =
        Sequences.eval_map env symbols ~source:ctx.source ~origin result_type evaluated_entries
      in
      Vc.emit_evaluated vc ev;
      (store, ev.term)
  | Specification Final_result -> (
      match Option.bind ctx.spec (fun s -> s.final_result) with
      | Some final -> (store, final)
      | None ->
          Env.raise_bug "`%s` reads `final(result)` outside a lending `ensures`"
            (Resolve.Names.show_key ctx.source.key))
  | Specification (Method_cost { metric; method_ }) ->
      let callee =
        Callee.resolve env ctx.substitution method_ ~lends:None ~uses:Types.no_capabilities
      in
      (store, Method_costs.compute_method_cost metric callee)
  | Lambda _ -> Env.raise_unsupported location Unreadable_function_value
  | Specification (Quantified _) -> Env.raise_unsupported location Specification_function
