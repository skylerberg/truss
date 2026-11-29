let pure = Vc.pure

let make_length_in_range value =
  Logic.(less_equal (int 0) value &&& Encoding.make_in_range (Types.make_builtin Int64) value)

let make_storage_model element storage =
  Logic.Apply (Logic.Symbol.Model (Sequences.make_storage_type element), [ storage ])

let make_storage_capacity element storage =
  Logic.Apply (Logic.Symbol.Capacity (Sequences.make_storage_type element), [ storage ])

let check_value_invariant env location moment ty value =
  if Contracts.has_invariants env ty then
    match Validity_theory.make_valid_term env ty value with
    | Logic.Boolean true -> []
    | goal -> [ Vc.make_check location (Invariant_may_fail { type_ = ty; moment }) goal ]
  else []

let eval_buffer (env : Env.t) (symbols : Symbols.t) ~source ~origin (operation : Intrinsic.buffer)
    type_arguments result_type operands : Vc.evaluated =
  let location = Env.locate env source origin in
  let element_from_args () =
    List.find_map (function Types.Type ty -> Some ty | Types.Value _ -> None) type_arguments
  in
  let in_range_result ?(extra = []) term =
    Vc.make_evaluated ~assumptions:(Encoding.make_in_range result_type term :: extra) term
  in
  let fresh_symbol label = Symbols.fresh symbols label (Encoding.sort_of result_type) in
  match (operation, operands) with
  | Storage_model, [ storage ] -> (
      match Encoding.find_sequence_type_element result_type with
      | Some element ->
          let model = make_storage_model element storage in
          let len = Sequences.make_length element model in
          let cap = make_storage_capacity element storage in
          Vc.make_evaluated
            ~assumptions:
              [
                Logic.(make_length_in_range len &&& less_equal len cap &&& make_length_in_range cap);
              ]
            model
      | None -> pure (fresh_symbol "storage_model"))
  | Array_model, [ array ] -> (
      match (element_from_args (), type_arguments) with
      | Some element, [ Types.Type _; Types.Value count ] ->
          let array_ty =
            Types.Named
              {
                path = Well_known.make_builtin_type_path Array;
                arguments = [ Types.Type element; Types.Value count ];
              }
          in
          let model = Logic.Apply (Logic.Symbol.Model array_ty, [ array ]) in
          Vc.make_evaluated
            ~assumptions:[ make_length_in_range (Sequences.make_length element model) ]
            model
      | _ -> pure (fresh_symbol "array_model"))
  | Storage_length, [ storage ] -> (
      match element_from_args () with
      | Some element ->
          let len = Sequences.make_length element (make_storage_model element storage) in
          in_range_result ~extra:[ make_length_in_range len ] len
      | None ->
          let term = fresh_symbol "storage_length" in
          in_range_result ~extra:[ make_length_in_range term ] term)
  | Storage_capacity, [ storage ] -> (
      match element_from_args () with
      | Some element ->
          let cap = make_storage_capacity element storage in
          in_range_result ~extra:[ make_length_in_range cap ] cap
      | None ->
          let term = fresh_symbol "storage_capacity" in
          in_range_result ~extra:[ make_length_in_range term ] term)
  | Compare_bytes, [ left; right ] ->
      let byte = Types.make_builtin UInt8 in
      in_range_result
        (Logic.Apply
           ( Logic.Symbol.Compare_bytes_order,
             [ make_storage_model byte left; make_storage_model byte right ] ))
  | Storage_as, [ storage ] ->
      let built = Logic.Apply (Encoding.make_constructor_symbol result_type None, [ storage ]) in
      Vc.make_evaluated
        ~assumptions:[ Validity_theory.make_valid_term env result_type built ]
        ~checks:(check_value_invariant env location Built_here result_type built)
        built
  | Storage_address, [ storage ] ->
      let term = fresh_symbol "storage_address" in
      let address_facts =
        match
          Option.bind (element_from_args ()) (fun elem ->
              match Types.find_builtin elem with
              | Some (Int8 | UInt8 | Bool) -> Some (elem, 1)
              | Some (Int16 | UInt16) -> Some (elem, 2)
              | Some (Int32 | UInt32 | Float32 | Character) -> Some (elem, 4)
              | Some (Int64 | UInt64 | Float64) -> Some (elem, 8)
              | _ -> None)
        with
        | Some (element, bytes) ->
            let len = Sequences.make_length element (make_storage_model element storage) in
            [
              Logic.(
                less_equal (add term (multiply (int bytes) len)) (Integer (Z.shift_left Z.one 64))
                &&& (greater len (int 0) ==> greater_equal term (int 1)));
            ]
        | None -> []
      in
      Vc.make_evaluated
        ~assumptions:(Validity_theory.make_valid_term env result_type term :: address_facts)
        term
  | _ ->
      Env.raise_unsupported location
        (Intrinsic_at_parameter { operation = Buffer operation; parameter = result_type })

let eval_runtime (env : Env.t) (symbols : Symbols.t) (operation : Intrinsic.runtime) result_type :
    Vc.evaluated =
  match operation with
  | System_is_os _ | System_is_architecture _ -> pure (Logic.Symbol (Logic.Symbol.System operation))
  | Libc_number number -> pure (Logic.Symbol (Logic.Symbol.Libc_number number))
  | Environment_entry ->
      let term = Symbols.fresh symbols "runtime" (Encoding.sort_of result_type) in
      let byte = Types.make_builtin UInt8 in
      let model = make_storage_model byte term in
      let len = Sequences.make_length byte model in
      let index = Symbols.make_variable "entry.index" in
      let at = Sequences.make_at byte model (Logic.Symbol index) in
      let nonzero =
        Logic.forall
          ( [ (index, Logic.Int) ],
            Logic.(
              less_equal (int 0) (Symbol index)
              &&& less (Symbol index) len
              ==> not_ (equal at (int 0))) )
      in
      Vc.make_evaluated
        ~assumptions:[ Validity_theory.make_valid_term env result_type term; nonzero ]
        term
  | _ ->
      let term = Symbols.fresh symbols "runtime" (Encoding.sort_of result_type) in
      Vc.make_evaluated ~assumptions:[ Validity_theory.make_valid_term env result_type term ] term

let eval_call (env : Env.t) (symbols : Symbols.t) ~source ~is_spec ~origin ~result_type
    (operation : Intrinsic.operation) ~type_arguments ~arg_types ~arg_origins ~arg_terms :
    Vc.evaluated =
  let location = Env.locate env source origin in
  match operation with
  | Scalar scalar ->
      let types =
        match List.filter_map (function Types.Type ty -> Some ty | _ -> None) type_arguments with
        | [] -> ( match arg_types with [] -> [ result_type ] | operand_types -> operand_types)
        | types -> types
      in
      Operations.eval_primitive ~is_spec env symbols ~source ~origin scalar types arg_terms
        ~arguments:arg_origins ~fallback:(fun () ->
          Symbols.fresh symbols
            (if is_spec then "spec_op" else "result")
            (Encoding.sort_of result_type))
  | Buffer buffer ->
      eval_buffer env symbols ~source ~origin buffer type_arguments result_type arg_terms
  | Runtime runtime -> eval_runtime env symbols runtime result_type
  | Lend Storage_at -> (
      match (arg_types, arg_terms) with
      | [ storage_ty; _ ], [ storage; index ] ->
          Sequences.read_storage_element env ~source ~origin ~is_ghost:is_spec storage_ty storage
            index
      | _ ->
          Env.raise_unsupported location
            (Intrinsic_at_parameter { operation; parameter = result_type }))

let eval_libc_call (env : Env.t) (symbols : Symbols.t) ~source ~origin ~is_ghost
    (function_ : Libc.function_) result_type operands ~changed : Vc.evaluated =
  let location = Env.locate env source origin in
  let { Libc.parameters; at_most; _ } = Libc.make_signature function_ in
  let arguments =
    List.concat_map
      (fun (name, (passes : Libc.passes)) ->
        match passes with
        | Value _ | Elements _ | Room _ | Elements_to_change _ -> [ (name, Some passes) ]
        | Written (_, names) -> List.map (fun written_name -> (written_name, None)) names
        | Always _ | Fixed _ -> [])
      parameters
  in
  let find_value name =
    List.find_map
      (fun (position, (named, _)) -> if named = name then List.nth_opt operands position else None)
      (List.mapi (fun position argument -> (position, argument)) arguments)
  in
  let count (extent : Libc.extent) =
    match extent with
    | Counted { by; each } ->
        Option.map
          (fun value -> if each = 1 then value else Logic.multiply (Logic.int each) value)
          (find_value by)
    | Exactly elements -> Some (Logic.int elements)
    | Number number -> Some (Logic.Symbol (Logic.Symbol.Libc_number number))
    | Through_zero -> None
  in
  let assumptions = ref [] and checks = ref [] and notes = ref [] in
  let add_assume fact = assumptions := fact :: !assumptions in
  let require requirement condition =
    if not is_ghost then
      checks :=
        Vc.make_check location
          (Intrinsic_requirement { at = Env.quote source origin; requirement })
          condition
        :: !checks;
    add_assume condition
  in
  let make_element_type scalar = Types.make_builtin (Intrinsic.convert_libc_scalar scalar) in
  List.iteri
    (fun position (_, passes) ->
      match (passes, List.nth_opt operands position, List.nth_opt changed position) with
      | ( Some ((Libc.Room (scalar, extent) | Elements_to_change (scalar, extent)) as passes),
          Some before,
          Some after ) -> (
          let element = make_element_type scalar in
          let model term = make_storage_model element term in
          let cap term = make_storage_capacity element term in
          let before_len = Sequences.make_length element (model before) in
          let after_len = Sequences.make_length element (model after) in
          add_assume
            Logic.(
              equal after_len before_len
              &&& equal (cap after) (cap before)
              &&& make_length_in_range before_len
              &&& less_equal before_len (cap before)
              &&& make_length_in_range (cap before));
          match (passes, count extent) with
          | Room _, counted ->
              add_assume (Logic.equal (model after) (model before));
              Option.iter
                (fun counted ->
                  require Room_written
                    (Logic.less_equal (Logic.add before_len counted) (cap before)))
                counted
          | _, Some counted -> require Elements_mutated (Logic.less_equal counted before_len)
          | _, None -> ())
      | Some (Libc.Elements (scalar, extent)), Some view, _ -> (
          let element = make_element_type scalar in
          let elements = make_storage_model element view in
          let len = Sequences.make_length element elements in
          add_assume (make_length_in_range len);
          match count extent with
          | Some counted -> require Elements_read (Logic.less_equal counted len)
          | None ->
              notes := Vc.Register_sequence_elements element :: !notes;
              let last = Logic.subtract len (Logic.int 1) in
              let last_element = Sequences.make_at element elements last in
              require Ends_with_zero
                Logic.(greater_equal len (int 1) &&& equal last_element (int 0)))
      | _ -> ())
    arguments;
  let result = Symbols.fresh symbols "libc" (Encoding.sort_of result_type) in
  add_assume (Encoding.make_in_range result_type result);
  add_assume (Validity_theory.make_valid_term env result_type result);
  (match Option.bind at_most find_value with
  | Some bound -> add_assume Logic.(greater_equal result (int 0) ==> less_equal result bound)
  | None -> ());
  Vc.make_evaluated ~assumptions:(List.rev !assumptions) ~checks:(List.rev !checks)
    ~notes:(List.rev !notes) result
