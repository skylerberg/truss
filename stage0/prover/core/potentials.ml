let make_held_potential ty term =
  let symbol = Logic.Symbol.Potential ty in
  Logic.Apply (symbol, [ term ])

type buffer = {
  kind : Language.Builtin_type.t;
  element : Types.ty;
  model_of : Logic.term -> Logic.term;
}

type state = {
  holds_potential : bool Tables.Type_table.t;
  buffers : buffer option Tables.Type_table.t;
}

let state =
  Private_state.make_key (fun () ->
      { holds_potential = Tables.Type_table.create 16; buffers = Tables.Type_table.create 16 })

let compute_buffer (environment : State.environment) (query : Query.t) (ty : Types.ty) =
  match Encoding.find_storage_element ty with
  | Some element ->
      Some
        {
          kind = Storage;
          element;
          model_of = (fun term -> Intrinsics.make_buffer_model Storage element term);
        }
  | None -> (
      match ty with
      | Types.Named { path; arguments = [ Types.Type element; Types.Value _ ] }
        when Well_known.find_builtin_type path = Some Array ->
          Option.map
            (fun model_of -> { kind = Array; element; model_of })
            (Models.find_model_function environment query ty
               ~model:(Encoding.make_sequence_type element))
      | _ ->
          Option.bind (Encoding.find_storage_wrapper ~visible_only:false environment ty)
            (fun (_, _, element) ->
              Option.map
                (fun model_of -> { kind = Storage; element; model_of })
                (Models.find_model_function environment query ty
                   ~model:(Encoding.make_sequence_type element))))

let find_buffer (environment : State.environment) (query : Query.t) (ty : Types.ty) =
  let buffers = (Query.read_state query state).buffers in
  match Tables.Type_table.find_opt buffers ty with
  | Some buffer -> buffer
  | None ->
      let buffer = compute_buffer environment query ty in
      Tables.Type_table.replace buffers ty buffer;
      buffer

let make_potential_measure (query : Query.t) element =
  let symbol = Logic.Symbol.Potential_measure element in
  let measure = Intrinsics.measure_type element in
  let term = Logic.Symbol symbol in
  Query.run_once query (Potential_of term) begin fun () ->
      let each = Logic.Symbol.Variable { label = "potential.element"; numbers = [] } in
      Query.add_theorem query ~because:(Defines term)
        (Logic.forall
           ( [ (each, Encoding.sort_of element) ],
             Logic.equal
               (Callbacks.apply_function measure term [ Logic.Symbol each ])
               (make_held_potential element (Logic.Symbol each)) ))
    end;
  term

let sum_element_potentials (query : Query.t) element sequence =
  Intrinsics.make_sequence_sum element sequence (make_potential_measure query element)

let choose_by_variant ty term shape compute_variant =
  match shape with
  | [ (None, fields) ] -> compute_variant (None, fields)
  | variants -> (
      match List.rev variants with
      | last :: earlier ->
          List.fold_left
            (fun otherwise ((variant, _) as one) ->
              Logic.ite
                (Logic.Is (Encoding.make_constructor_symbol ty variant, term))
                (compute_variant one) otherwise)
            (compute_variant last) earlier
      | [] -> Costs.zero)

let find_declared_element (declared : Types.ty) ~(erased : Types.ty) =
  match declared with
  | Types.Named { arguments = Types.Type element :: _; _ }
    when Types.equal (Types.erase_views element) erased ->
      element
  | _ -> erased

let find_potential_clause (environment : State.environment) (ty : Types.ty) =
  match Validity.find_type_clauses environment ty with
  | Some (source, { potential = Some potential; _ }) -> Some (source, potential)
  | _ -> None

let compute_declared_potential (frame : State.frame) (ty : Types.ty) term =
  match find_potential_clause frame.environment ty with
  | Some (source, written) ->
      snd
        (Validity.read_specification
           (Validity.make_type_frame frame source ty ~self:(Some term))
           written)
  | None -> Costs.zero

let rec has_potential (environment : State.environment) (query : Query.t) ?(seen = [])
    (declared : Types.ty) =
  if seen <> [] then holds_potential_type environment query ~seen declared
  else
    let holds_potential = (Query.read_state query state).holds_potential in
    match Tables.Type_table.find_opt holds_potential declared with
    | Some holds -> holds
    | None ->
        let holds = holds_potential_type environment query ~seen declared in
        Tables.Type_table.replace holds_potential declared holds;
        holds

and holds_potential_type (environment : State.environment) (query : Query.t) ~seen
    (declared : Types.ty) =
  let ty = Types.erase_views declared in
  if Types.is_view declared || List.exists (Types.equal declared) seen then false
  else
    match ty with
    | Parameter _ ->
        not
          (Interface.Impls.is_plain environment.lookups.interface ~list_bounds:environment.bounds ty)
    | Named _ when find_potential_clause environment ty <> None -> true
    | Named _ when Option.is_some (find_buffer environment query ty) -> (
        match find_buffer environment query ty with
        | Some { kind = Storage; _ } -> true
        | Some { element; _ } ->
            has_potential environment query ~seen:(declared :: seen)
              (find_declared_element declared ~erased:element)
        | None -> false)
    | Types.Named _ when Types.find_builtin ty = None -> (
        match Encoding.find_declared_fields environment declared with
        | Some fields ->
            List.exists
              (fun (_, field_type) ->
                has_potential environment query ~seen:(declared :: seen) field_type)
              fields
        | None -> false)
    | Types.Named { arguments; _ } ->
        if
          List.exists
            (function
              | Types.Type element -> has_potential environment query ~seen:(ty :: seen) element
              | _ -> false)
            arguments
        then Facts.raise_unsupported Whole_definition Potential_of_elements
        else false
    | _ -> false

and compute_potential (frame : State.frame) ?(seen = []) (declared : Types.ty) term =
  if not (has_potential frame.environment frame.query declared) then Costs.zero
  else begin
    let ty = Types.erase_views declared in
    let held = make_held_potential declared term in
    if not (Logic.mentions frame.bound term) then
      Facts.run_once_at_top_level frame (Potential_of held) begin fun top_level ->
          Facts.add_theorem top_level
            ~because:(match ty with Named { path; _ } -> Proven_by path | _ -> Lemma)
            Logic.(
              Validity.make_validity top_level ~assuming:true ty term ==> less_equal (int 0) held);
          match
            ( find_potential_clause top_level.environment ty,
              Encoding.find_constructors top_level.environment ty )
          with
          | None, None when Option.is_some (find_buffer top_level.environment top_level.query ty)
            -> (
              match find_buffer top_level.environment top_level.query ty with
              | Some { kind; element; model_of } ->
                  let sequence = model_of term in
                  let slack = Intrinsics.make_buffer_slack ty term in
                  let length = Models.make_sequence_length element sequence in
                  (match (ty, kind) with
                  | Types.Named { path; _ }, _ when Well_known.find_builtin_type path = Some Storage
                    ->
                      let capacity = Intrinsics.make_buffer_capacity element term in
                      Facts.add_theorem top_level ~because:(Specifies capacity)
                        (Logic.less_equal (Logic.int 0) capacity);
                      let saved = Logic.subtract (Logic.multiply (Logic.int 2) length) capacity in
                      Facts.define top_level slack
                        (Logic.ite (Logic.greater_equal saved (Logic.int 0)) saved (Logic.int 0))
                  | _, Array -> Facts.define top_level slack (Logic.int 0)
                  | _ ->
                      Facts.add_theorem top_level ~because:(Specifies slack)
                        Logic.(
                          less_equal (int 0) slack &&& less_equal slack (multiply (int 2) length)));
                  let elements =
                    if
                      has_potential top_level.environment top_level.query
                        (find_declared_element declared ~erased:element)
                    then sum_element_potentials top_level.query element sequence
                    else Costs.zero
                  in
                  Facts.define top_level held (Logic.add slack elements)
              | None -> ())
          | _, Some shape -> (
              try
                let declared_potential = compute_declared_potential top_level ty term in
                let parts =
                  choose_by_variant ty term shape
                    (compute_parts_potential top_level ~seen declared term)
                in
                Facts.define top_level held (Logic.add declared_potential parts)
              with Facts.Unsupported _ -> ())
          | _ -> ()
        end;
    match
      (find_potential_clause frame.environment ty, Encoding.find_constructors frame.environment ty)
    with
    | None, Some [ (None, fields) ] -> (
        try compute_parts_potential frame ~seen declared term (None, fields)
        with Facts.Unsupported _ -> held)
    | _ -> held
  end

and compute_parts_potential (frame : State.frame) ~seen declared term (variant, fields) =
  let ty = Types.erase_views declared in
  let declared_fields =
    Option.value ~default:[] (Encoding.find_declared_fields frame.environment declared)
  in
  List.fold_left
    (fun total (field, erased_field_type) ->
      let field_type =
        Option.value ~default:erased_field_type (List.assoc_opt (variant, field) declared_fields)
      in
      if has_potential frame.environment frame.query field_type then
        let part = Encoding.select_field frame.environment ty variant field term in
        Logic.add total
          (if List.exists (Types.equal field_type) (declared :: seen) then
             make_held_potential field_type part
           else compute_potential frame ~seen:(declared :: seen) field_type part)
      else total)
    Costs.zero fields

let compute_elements_potential (environment : State.environment) (query : Query.t)
    (declared : Types.ty) term =
  let rec sum_elements ~enclosing (declared : Types.ty) term =
    if not (has_potential environment query declared) then Costs.zero
    else
      let ty = Types.erase_views declared in
      match Encoding.find_constructors environment ty with
      | Some shape -> (
          let declared_fields =
            Option.value ~default:[] (Encoding.find_declared_fields environment declared)
          in
          let sum_fields (variant, fields) =
            List.fold_left
              (fun total (field, erased_field_type) ->
                let field_type =
                  Option.value ~default:erased_field_type
                    (List.assoc_opt (variant, field) declared_fields)
                in
                if List.exists (Types.equal field_type) (declared :: enclosing) then total
                else
                  Logic.add total
                    (sum_elements ~enclosing:(declared :: enclosing) field_type
                       (Encoding.select_field environment ty variant field term)))
              Costs.zero fields
          in
          try choose_by_variant ty term shape sum_fields with Facts.Unsupported _ -> Costs.zero)
      | None -> (
          match (find_potential_clause environment ty, find_buffer environment query ty) with
          | None, Some { element; model_of; _ }
            when has_potential environment query (find_declared_element declared ~erased:element) ->
              sum_element_potentials query element (model_of term)
          | _ -> Costs.zero)
  in
  sum_elements ~enclosing:[] declared term

let has_declared_potential (environment : State.environment) ty =
  Option.is_some (find_potential_clause environment ty)

let compute_arguments_potential_change ~(before : State.frame) ~(after : State.frame)
    (values : State.passed list) ~changed =
  List.fold_left
    (fun total (passed : State.passed) ->
      match passed.mode with
      | Language.Mode.Mut -> (
          match List.assoc_opt passed.position changed with
          | Some later ->
              Logic.add total
                (Logic.subtract
                   (compute_potential after passed.declared_type later)
                   (compute_potential before passed.declared_type passed.term))
          | None -> total)
      | Own -> Logic.subtract total (compute_potential before passed.declared_type passed.term)
      | Read -> total)
    Costs.zero values

let compute_call_potential_change ~before ~after values ~changed ~result_type ~result =
  Logic.add
    (compute_arguments_potential_change ~before ~after values ~changed)
    (compute_potential after result_type result)

let assume_element_potential_change (frame : State.frame) (sequence : Types.ty) ~before ~after
    ~replaced ~written =
  match find_buffer frame.environment frame.query sequence with
  | Some { element; model_of; _ } -> (
      try
        if has_potential frame.environment frame.query element then
          let sum term = sum_element_potentials frame.query element (model_of term) in
          Facts.assume frame
            (Logic.equal (sum after)
               (Logic.add
                  (Logic.subtract (sum before) (compute_potential frame element replaced))
                  (compute_potential frame element written)))
      with Facts.Unsupported _ -> ())
  | None -> ()

let spend_declared_potential (frame : State.frame) ty term =
  Counters.spend frame (fun (counter : Costs.counter) ->
      if counter.amortized then
        Counters.count_declared_potential frame ~of_:ty (compute_declared_potential frame ty term)
      else Costs.zero)

let compute_enclosing_change ~(before : State.frame) ~(after : State.frame) (place : Mir.place)
    ~place_type ~read =
  let measure_declared (at : State.frame) prefix =
    let ty = place_type at prefix in
    if has_declared_potential before.environment ty then
      compute_declared_potential at ty (read { at with makes_obligations = false } prefix)
    else Costs.zero
  in
  snd
    (List.fold_left
       (fun (prefix, total) (projection : Mir.projection) ->
         let base = { place with Mir.projections = prefix } in
         ( prefix @ [ projection ],
           match projection with
           | Field _ | Variant_field _ ->
               Logic.add total
                 (Counters.count_declared_potential before ~of_:(place_type after base)
                    (Logic.subtract (measure_declared after base) (measure_declared before base)))
           | Element _ | Range _ -> total ))
       ([], Costs.zero) place.Mir.projections)

let spend_enclosing_change ~before ~(after : State.frame) alternatives ~place_type ~read =
  let parts =
    List.filter
      (fun (_, (place : Mir.place)) ->
        place.projections <> [] && match place.root with Local _ -> true | _ -> false)
      alternatives
  in
  if
    parts = []
    || not (List.exists (fun ((counter : Costs.counter), _) -> counter.amortized) after.costs.spent)
  then after
  else
    let change =
      lazy
        (List.fold_left
           (fun total (condition, place) ->
             Logic.add total
               (Costs.make_conditional_amount condition
                  (compute_enclosing_change ~before ~after place ~place_type ~read)))
           Costs.zero parts)
    in
    Counters.spend after (fun (counter : Costs.counter) ->
        if counter.amortized then Lazy.force change else Costs.zero)

let spend_forgotten roots ~(before : State.frame) ~(after : State.frame) =
  let measure (at : State.frame) =
    List.fold_left
      (fun total (root, ty) ->
        match
          match root with
          | Locals.Core_local Self -> at.self
          | root -> Locals.find_opt root at.locals
        with
        | Some term -> Logic.add total (compute_potential at ty term)
        | None -> total)
      Costs.zero roots
  in
  Counters.spend after (fun (counter : Costs.counter) ->
      if counter.amortized then
        Counters.count_whole_potential before
          (Logic.subtract (Logic.at_least_zero (measure after)) (measure before))
      else Costs.zero)

let spend_provided (frame : State.frame) potential =
  Counters.spend frame (fun (counter : Costs.counter) ->
      if counter.amortized || counter.counting <> Units then Costs.zero else Lazy.force potential)

let may_hold_potential (environment : State.environment) (query : Query.t) ty =
  try has_potential environment query ty with Facts.Unsupported _ -> true

let is_plain (environment : State.environment) ty =
  Interface.Impls.is_plain environment.lookups.interface ~list_bounds:environment.bounds ty

let find_copy_literal (environment : State.environment) (operand : Mir.operand) (ty : Types.ty) =
  match (operand, ty) with
  | ( Mir.Borrow { place = { root = Literal { value = Elements _; _ }; projections = [] }; _ },
      Types.Named { arguments = [ Types.Type element ]; _ } )
    when not (is_plain environment element) ->
      None
  | Mir.Borrow { place = { root = Literal { value; _ }; projections = [] }; _ }, _ -> Some value
  | _ -> None

let call_blocks_potential (frame : State.frame) (callee : Callee.t) ~indirect_type ~argument_types
    (counter : Costs.counter) =
  match (callee.target, counter.resource) with
  | _, Calls _ -> true
  | Definition { contract = None; _ }, Metric _ -> true
  | Definition ({ contract = Some contract; capability_method; _ } as definition), Metric metric
    -> (
      let clause_costs =
        List.map
          (fun (clauses : State.clauses) -> clauses.costs)
          (Contracts.list_clause_sets contract)
      in
      match Costs.find_first_metric_cost ~amortized_first:true clause_costs metric with
      | Some clause ->
          Costs.counts_clause_potential
            ~counts_provider_potential:(Option.is_some capability_method)
            clause
      | None -> (
          (not (Callee.has_method_cost frame.environment definition))
          || match metric with Time -> true | Allocations | Allocated_bytes -> false))
  | Function_value, Metric metric -> (
      match (indirect_type, counter.counting) with
      | Some (Types.Function function_type), Units -> (
          match Costs.list_stated_bounds function_type.costs metric ~amortized:true with
          | Order_of :: _ -> true
          | _ -> false)
      | _ -> false)
  | Intrinsic { operation; _ }, Metric metric -> (
      let cost = Intrinsic_signatures.classify_cost operation in
      match metric with
      | Time -> (
          match (cost.time, counter.counting) with
          | Constant_time, _ -> false
          | Linear_in position, Units -> (
              match List.nth_opt argument_types position with
              | Some ty -> Option.is_none (Encoding.find_storage_element ty)
              | None -> true)
          | (Linear_in _ | Unbounded_time), _ -> true)
      | Allocations | Allocated_bytes -> cost.allocations <> No_allocations)

let copy_blocks_potential (frame : State.frame) ~literal ty (counter : Costs.counter) =
  match (literal, counter.resource, counter.counting) with
  | None, Metric Time, Units -> Option.is_none (find_buffer frame.environment frame.query ty)
  | Some _, Metric Time, Units -> true
  | Some (Language.Literal.Elements _), Metric Allocated_bytes, (At_most | Exactly) -> true
  | _, Metric Time, (At_most | Exactly) | _, Calls _, _ -> true
  | _, Metric (Allocations | Allocated_bytes), _ -> false

let block_holders_in_body (frame : State.frame) (body : Mir.body) =
  let amortized =
    List.filter_map
      (fun ((counter : Costs.counter), _) -> if counter.amortized then Some counter else None)
      frame.costs.spent
  in
  if amortized = [] then frame
  else
    let scan_frame = { frame with query = Query.create () } in
    let held = ref [] in
    let scan_callee ~lends (mir_callee : Mir.callee) ~argument_types ~held_types =
      let holding =
        List.filter (may_hold_potential scan_frame.environment scan_frame.query) held_types
      in
      if holding <> [] then
        let callee = Callee.resolve scan_frame mir_callee.target ~lends ~uses:mir_callee.uses in
        let indirect_type =
          match mir_callee.target with
          | Indirect operand ->
              Some (Encoding.substitute_type scan_frame (Mir.extract_operand_type operand))
          | _ -> None
        in
        if
          List.exists
            (call_blocks_potential scan_frame callee ~indirect_type ~argument_types)
            amortized
        then held := holding @ !held
    in
    let scan_call ~lends ~result_type (call : Mir.call) =
      let held_types =
        result_type
        :: List.filter_map
             (fun (argument : Mir.argument) ->
               match argument.mode with
               | Mut | Own ->
                   Some
                     (Encoding.substitute_declared_type scan_frame
                        (Mir.extract_operand_type argument.value))
               | Read -> None)
             call.arguments
      in
      let argument_types =
        List.map
          (fun (argument : Mir.argument) ->
            Encoding.substitute_type scan_frame (Mir.extract_operand_type argument.value))
          call.arguments
      in
      scan_callee ~lends call.callee ~argument_types ~held_types
    in
    let find_target_type (target : Mir.place) =
      match target with
      | { root = Local local; projections = [] } ->
          Encoding.substitute_declared_type scan_frame body.locals.(local).type_
      | _ -> (
          try Intrinsics.compute_place_type scan_frame body.locals target
          with Facts.Unsupported _ -> Types.unit)
    in
    Mir.iter_run_block
      (fun (statement : Mir.statement) ->
        match statement.kind with
        | Basic (Assign { value = Copy operand; _ }) ->
            let declared =
              Encoding.substitute_declared_type scan_frame (Mir.extract_operand_type operand)
            in
            if may_hold_potential scan_frame.environment scan_frame.query declared then
              let ty = Types.erase_views declared in
              let literal = find_copy_literal scan_frame.environment operand ty in
              if List.exists (copy_blocks_potential scan_frame ~literal ty) amortized then
                held := declared :: !held
        | Basic (Call { destination; call }) ->
            let result_type = Option.fold ~none:Types.unit ~some:find_target_type destination in
            scan_call ~lends:None ~result_type call
        | Basic (Lend { part; call }) ->
            let mode =
              match body.locals.(part).kind with Lent mode -> mode | _ -> Language.Mode.Read
            in
            let result_type =
              Encoding.substitute_declared_type scan_frame body.locals.(part).type_
            in
            scan_call ~lends:(Some mode) ~result_type call
        | For { iteration = Pull { cursor; next; _ }; part; _ } ->
            let cursor_type =
              try Intrinsics.compute_place_type scan_frame body.locals cursor
              with Facts.Unsupported _ -> Types.unit
            in
            let element_type =
              Encoding.substitute_declared_type scan_frame body.locals.(part).type_
            in
            let option_type =
              Types.Named
                { path = Well_known.make_path Option; arguments = [ Types.Type element_type ] }
            in
            scan_callee ~lends:None next
              ~argument_types:[ Types.erase_views cursor_type ]
              ~held_types:[ option_type; cursor_type ]
        | _ -> ())
      body.code;
    Counters.block_holders frame !held
