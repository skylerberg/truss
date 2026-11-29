type buffer = {
  kind : Language.Builtin_type.t;
  element : Types.ty;
  model_of : Logic.term -> Logic.term;
}

let make_held_potential ty term = Logic.Apply (Logic.Symbol.Potential ty, [ term ])
let make_buffer_slack ty term = Logic.Apply (Logic.Symbol.Slack ty, [ term ])

let make_buffer_capacity element term =
  Logic.Apply
    (Logic.Symbol.Capacity (Types.make_builtin Storage ~arguments:[ Type element ]), [ term ])

let make_sequence_sum element seq measure =
  let symbol =
    Logic.Symbol.Function
      { callee = Well_known.make_method_path Sequence_sum; type_arguments = [ Types.Type element ] }
  in
  Logic.Apply (symbol, [ seq; measure ])

let find_buffer (env : Env.t) (symbols : Symbols.t) (ty : Types.ty) =
  let ty = Types.erase_views ty in
  match Encoding.find_storage_element ty with
  | Some element ->
      Some
        {
          kind = Storage;
          element;
          model_of = (fun term -> Logic.Apply (Logic.Symbol.Model ty, [ term ]));
        }
  | None -> (
      match ty with
      | Types.Named { path; arguments = [ Types.Type element; Types.Value _ ] }
        when Well_known.find_builtin_type path = Some Array ->
          Option.map
            (fun model_of -> { kind = Array; element; model_of })
            (Sequence_theory.find_model_function env symbols ty
               ~model:(Encoding.make_sequence_type element))
      | _ ->
          Option.bind (Encoding.find_storage_wrapper ~visible_only:false env ty)
            (fun (_, _, element) ->
              Option.map
                (fun model_of -> { kind = Storage; element; model_of })
                (Sequence_theory.find_model_function env symbols ty
                   ~model:(Encoding.make_sequence_type element))))

let make_potential_measure (element : Types.ty) =
  Logic.Symbol (Logic.Symbol.Potential_measure (Types.erase_views element))

let sum_element_potentials element seq =
  make_sequence_sum element seq (make_potential_measure element)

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

let find_potential_clause (env : Env.t) (ty : Types.ty) =
  match Contracts.list_type_clauses env ty with
  | Some (source, { potential = Some potential; _ }) -> Some (source, potential)
  | _ -> None

let has_declared_potential (env : Env.t) (ty : Types.ty) =
  Option.is_some (find_potential_clause env (Types.erase_views ty))

let compute_declared_potential (env : Env.t) ~eval_formula (ty : Types.ty) term =
  let ty = Types.erase_views ty in
  match find_potential_clause env ty with
  | Some (source, written) ->
      let substitution =
        match Encoding.find_type_interface env ty with
        | Some (_, substitution) -> substitution
        | None -> Types.no_substitution
      in
      let potential_term, assumes =
        eval_formula ~source ~substitution
          ~self:(Some (ty, term))
          ~locals:[] ~result:None ~binders:[] written
      in
      let valid = Validity_theory.make_valid_term env ty term in
      (potential_term, List.map (fun assume -> Logic.(valid ==> assume)) assumes)
  | None -> (Costs.zero, [])

let rec has_potential (env : Env.t) (symbols : Symbols.t) ?(seen = []) (declared : Types.ty) =
  let ty = Types.erase_views declared in
  if Types.is_view declared || List.exists (Types.equal declared) seen then false
  else
    match ty with
    | Parameter _ -> not (Interface.Impls.is_plain env.lookups.interface ~list_bounds:env.bounds ty)
    | Named _ when find_potential_clause env ty <> None -> true
    | Named _ when Option.is_some (find_buffer env symbols ty) -> (
        match find_buffer env symbols ty with
        | Some { kind = Storage; _ } -> true
        | Some { element; _ } ->
            has_potential env symbols ~seen:(declared :: seen)
              (find_declared_element declared ~erased:element)
        | None -> false)
    | Types.Named _ when Types.find_builtin ty = None -> (
        match Encoding.find_declared_fields env declared with
        | Some fields ->
            List.exists
              (fun (_, field_type) -> has_potential env symbols ~seen:(declared :: seen) field_type)
              fields
        | None -> false)
    | Types.Named { arguments; _ } ->
        if
          List.exists
            (function
              | Types.Type element -> has_potential env symbols ~seen:(ty :: seen) element
              | _ -> false)
            arguments
        then Env.raise_unsupported Whole_definition Potential_of_elements
        else false
    | _ -> false

let may_hold_potential env symbols ty =
  try has_potential env symbols ty with Env.Unsupported _ -> true

let rec compute_potential (env : Env.t) (symbols : Symbols.t) ?(seen = []) (declared : Types.ty)
    term =
  if not (has_potential env symbols declared) then Costs.zero
  else
    let ty = Types.erase_views declared in
    let held = make_held_potential declared term in
    match (find_potential_clause env ty, Encoding.find_constructors env ty) with
    | None, Some [ (None, fields) ] -> (
        try compute_parts_potential env symbols ~seen declared term (None, fields)
        with Env.Unsupported _ -> held)
    | _ -> held

and compute_parts_potential (env : Env.t) (symbols : Symbols.t) ~seen declared term (variant, fields)
    =
  let ty = Types.erase_views declared in
  let declared_fields = Option.value ~default:[] (Encoding.find_declared_fields env declared) in
  List.fold_left
    (fun total (field, erased_field_type) ->
      let field_type =
        Option.value ~default:erased_field_type (List.assoc_opt (variant, field) declared_fields)
      in
      if has_potential env symbols field_type then
        let part = Encoding.select_field env ty variant field term in
        Logic.add total
          (if List.exists (Types.equal field_type) (declared :: seen) then
             make_held_potential field_type part
           else compute_potential env symbols ~seen:(declared :: seen) field_type part)
      else total)
    Costs.zero fields

let axioms_for_potential_measure (env : Env.t) (symbols : Symbols.t) (element : Types.ty) :
    Logic.term list =
  let element = Types.erase_views element in
  let term = make_potential_measure element in
  let each = Symbols.make_variable "potential.element" in
  let elem_sort = Encoding.sort_of element in
  let apply_sym = Logic.Symbol.Apply [ elem_sort; Logic.Int ] in
  let potential_value =
    try compute_potential env symbols element (Logic.Symbol each)
    with Env.Unsupported _ -> make_held_potential element (Logic.Symbol each)
  in
  [
    Logic.forall
      ( [ (each, elem_sort) ],
        Logic.equal (Logic.Apply (apply_sym, [ term; Logic.Symbol each ])) potential_value );
  ]

let axioms_for_potential (env : Env.t) (symbols : Symbols.t) ~eval_formula (declared : Types.ty)
    term : Logic.term list =
  let ty = Types.erase_views declared in
  let held = make_held_potential declared term in
  let non_negative =
    Logic.(Validity_theory.make_valid_term env ty term ==> less_equal (int 0) held)
  in
  let body_axioms =
    match (find_potential_clause env ty, Encoding.find_constructors env ty) with
    | None, None -> (
        match find_buffer env symbols ty with
        | Some { kind; element; model_of } ->
            let sequence = model_of term in
            let slack = make_buffer_slack ty term in
            let length = Logic.Apply (Encoding.make_sequence_length_symbol element, [ sequence ]) in
            let slack_axioms =
              match (ty, kind) with
              | Types.Named { path; _ }, _ when Well_known.find_builtin_type path = Some Storage ->
                  let capacity = make_buffer_capacity element term in
                  let saved = Logic.subtract (Logic.multiply (Logic.int 2) length) capacity in
                  [
                    Logic.less_equal (Logic.int 0) capacity;
                    Logic.equal slack
                      (Logic.ite (Logic.greater_equal saved (Logic.int 0)) saved (Logic.int 0));
                  ]
              | _, Array -> [ Logic.equal slack (Logic.int 0) ]
              | _ ->
                  [
                    Logic.(less_equal (int 0) slack &&& less_equal slack (multiply (int 2) length));
                  ]
            in
            let elements =
              if has_potential env symbols (find_declared_element declared ~erased:element) then
                sum_element_potentials element sequence
              else Costs.zero
            in
            slack_axioms @ [ Logic.equal held (Logic.add slack elements) ]
        | None -> [])
    | _, Some shape -> (
        try
          let declared_potential, assumes = compute_declared_potential env ~eval_formula ty term in
          let parts =
            choose_by_variant ty term shape
              (compute_parts_potential env symbols ~seen:[] declared term)
          in
          assumes @ [ Logic.equal held (Logic.add declared_potential parts) ]
        with Env.Unsupported _ -> [])
    | _ -> []
  in
  non_negative :: body_axioms

let compute_elements_potential (env : Env.t) (symbols : Symbols.t) (declared : Types.ty) term =
  let rec sum_elements ~enclosing (declared : Types.ty) term =
    if not (has_potential env symbols declared) then Costs.zero
    else
      let ty = Types.erase_views declared in
      match Encoding.find_constructors env ty with
      | Some shape -> (
          let declared_fields =
            Option.value ~default:[] (Encoding.find_declared_fields env declared)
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
                       (Encoding.select_field env ty variant field term)))
              Costs.zero fields
          in
          try choose_by_variant ty term shape sum_fields with Env.Unsupported _ -> Costs.zero)
      | None -> (
          match (find_potential_clause env ty, find_buffer env symbols ty) with
          | None, Some { element; model_of; _ }
            when has_potential env symbols (find_declared_element declared ~erased:element) ->
              sum_element_potentials element (model_of term)
          | _ -> Costs.zero)
  in
  sum_elements ~enclosing:[] declared term

let compute_arguments_potential_change env symbols arguments ~changed =
  List.fold_left
    (fun total (position, mode, declared_type, term) ->
      match mode with
      | Language.Mode.Mut -> (
          match List.assoc_opt position changed with
          | Some later ->
              Logic.add total
                (Logic.subtract
                   (compute_potential env symbols declared_type later)
                   (compute_potential env symbols declared_type term))
          | None -> total)
      | Own -> Logic.subtract total (compute_potential env symbols declared_type term)
      | Read -> total)
    Costs.zero arguments

let compute_call_potential_change env symbols arguments ~changed ~result_type ~result =
  Logic.add
    (compute_arguments_potential_change env symbols arguments ~changed)
    (compute_potential env symbols result_type result)

let assume_element_potential_change env symbols (sequence : Types.ty) ~before ~after ~replaced
    ~written =
  match find_buffer env symbols sequence with
  | Some { element; model_of; _ } -> (
      try
        if has_potential env symbols element then
          let sum term = sum_element_potentials element (model_of term) in
          Vc.assume
            (Logic.equal (sum after)
               (Logic.add
                  (Logic.subtract (sum before) (compute_potential env symbols element replaced))
                  (compute_potential env symbols element written)))
        else []
      with Env.Unsupported _ -> [])
  | None -> []

let keeps_potential : Intrinsic.operation -> bool = function
  | Scalar _ | Lend _
  | Buffer
      ( Storage_swap | Compare_bytes | Find_byte | Storage_length | Storage_capacity | Storage_range
      | Storage_as | Storage_model | Array_model | Storage_address )
  | Runtime
      ( Crash | Handle_from | Handle_descriptor | Run_test | Report_tests_to | Live_blocks
      | Environment_entry | Coroutine_resume | Coroutine_suspend | Shared_key | System_is_os _
      | System_is_architecture _ | Libc_number _ ) ->
      true
  | Buffer
      ( Storage_empty | Storage_with_capacity | Storage_set_capacity | Storage_lengthen
      | Storage_shorten | Storage_push | Storage_pop | Storage_insert | Storage_remove
      | Storage_from_array | Array_from_storage )
  | Runtime (Handle_release | Coroutine_start | Tasks_spawn | Shared_new | Shared_update | Libc _)
    ->
      false
