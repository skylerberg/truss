let pure = Vc.pure
let is_nan value = Logic.Operation (Fp_is_nan, [ value ])
let find_width (ty : Types.ty) = Option.map fst (Types.find_integer_bits ty)
let is_numeric (ty : Types.ty) = ty = Types.Integer || Encoding.find_bounds ty <> None
let panic_check = Capabilities.check_panic

let make_float_of_integer (exponent, significand) rounding_mode integer =
  Logic.Operation
    ( To_fp { exponent; significand; rounding_mode = Some rounding_mode },
      [ Logic.Operation (To_real, [ integer ]) ] )

let make_float_from_bits (exponent, significand) width bits =
  Logic.Operation
    ( To_fp { exponent; significand; rounding_mode = None },
      [ Logic.Operation (Int2bv { width }, [ bits ]) ] )

let make_float_literal (exponent, significand) value =
  let bits =
    if exponent = 8 then Z.extract (Z.of_int32 (Int32.bits_of_float value)) 0 32
    else Z.extract (Z.of_int64 (Int64.bits_of_float value)) 0 64
  in
  let fraction = significand - 1 in
  Logic.Operation
    ( Fp,
      [
        Logic.Bits (1, Z.extract bits (exponent + fraction) 1);
        Logic.Bits (exponent, Z.extract bits fraction exponent);
        Logic.Bits (fraction, Z.extract bits 0 fraction);
      ] )

let make_float_less left right =
  Logic.(not_ (is_nan left) &&& is_nan right ||| Operation (Fp_lt, [ left; right ]))

let compare_terms ty (compared : Language.Comparison.t) left right =
  if Encoding.find_float_format ty <> None then
    match compared with
    | Equal -> Encoding.make_float_equal left right
    | Not_equal -> Logic.not_ (Encoding.make_float_equal left right)
    | Less -> make_float_less left right
    | Less_equal -> Logic.not_ (make_float_less right left)
    | Greater -> make_float_less right left
    | Greater_equal -> Logic.not_ (make_float_less left right)
  else
    match compared with
    | Equal -> Logic.equal left right
    | Not_equal -> Logic.not_ (Logic.equal left right)
    | Less -> Logic.less left right
    | Less_equal -> Logic.less_equal left right
    | Greater -> Logic.greater left right
    | Greater_equal -> Logic.greater_equal left right

let convert_from_integer ?(is_spec = false) env ~source ~origin ty term : Vc.evaluated =
  let in_range = Encoding.make_in_range ty term in
  let checks =
    panic_check env (Env.locate env source origin)
      (Out_of_range { at = Env.quote source origin; type_ = ty })
      in_range
  in
  Vc.make_evaluated
    ~assumptions:(if (not is_spec) && checks = [] then [ in_range ] else [])
    ~checks term

let declare_opaque symbols ty operation arguments : Vc.evaluated =
  let integer =
    Option.map
      (fun bits ->
        (bits, match Encoding.find_bounds ty with Some (low, _) -> Z.sign low < 0 | None -> false))
      (find_width ty)
  in
  let symbol = Logic.Symbol.Opaque_operation { operation; type_ = ty; integer } in
  Symbols.declare symbols
    (Logic.Function (symbol, List.map (fun _ -> Logic.Int) arguments, Encoding.sort_of ty));
  let term = Logic.Apply (symbol, arguments) in
  Vc.make_evaluated ~assumptions:[ Encoding.make_in_range ty term ] term

let make_float_fits format (low, high) value =
  let cut = Logic.Operation (Fp_round_to_integral Toward_zero, [ value ]) in
  Logic.(
    Operation (Fp_leq, [ make_float_of_integer format Toward_positive (Integer low); cut ])
    &&& Operation (Fp_leq, [ cut; make_float_of_integer format Toward_negative (Integer high) ]))

let find_exact_integer_result (operation : Intrinsic.scalar) left right =
  match operation with
  | Add | Wrapping_add | Add_overflows -> Some (Logic.add left right, false)
  | Subtract | Wrapping_subtract | Subtract_overflows -> Some (Logic.subtract left right, false)
  | Multiply | Wrapping_multiply | Multiply_overflows -> Some (Logic.multiply left right, false)
  | Divide -> Some (Logic.truncated_divide left right, true)
  | Remainder -> Some (Logic.truncated_remainder left right, true)
  | _ -> None

let eval_arithmetic ~is_spec env ~source ~origin ty operation exact is_division left right :
    Vc.evaluated =
  let location = Env.locate env source origin and at = Env.quote source origin in
  let zero_checks =
    if is_division then
      panic_check env location
        (Divisor_may_be_zero { at })
        (Logic.not_ (Logic.equal right (Logic.int 0)))
    else []
  in
  let bound_checks =
    match Encoding.find_bounds ty with
    | Some (low, _) when is_division && Z.sign low < 0 ->
        panic_check env location
          (Division_overflow { at; type_ = ty })
          (Logic.not_ Logic.(equal left (Integer low) &&& equal right (int (-1))))
    | Some (low, high) when not is_division ->
        let is_unsigned = Z.sign low = 0 && not (Types.is_builtin Character ty) in
        let goal =
          match operation with
          | (Intrinsic.Add | Multiply) when is_unsigned -> Logic.less_equal exact (Integer high)
          | Subtract when is_unsigned -> Logic.less_equal (Integer low) exact
          | _ -> Encoding.make_in_range ty exact
        in
        panic_check env location (Overflow { at; type_ = ty }) goal
    | Some _ | None -> []
  in
  let assumptions =
    if (not is_spec) && Encoding.find_bounds ty <> None then [ Encoding.make_in_range ty exact ]
    else []
  in
  Vc.make_evaluated ~assumptions ~checks:(zero_checks @ bound_checks) exact

let eval_shift env symbols ~source ~origin ~amount_origin (operation : Intrinsic.scalar) ty left
    right : Vc.evaluated =
  let location = Env.locate env source origin in
  let bits =
    match find_width ty with
    | Some bits when bits > 0 -> bits
    | _ -> Env.raise_unsupported location (Shift_of ty)
  in
  let at_amount, amount, is_operand =
    match amount_origin with
    | Some amount -> (Env.locate env source amount, Env.quote source amount, true)
    | None -> (location, Env.quote source origin, false)
  in
  let shift_in_range = Logic.(less_equal (int 0) right &&& less right (int bits)) in
  let checks =
    panic_check env at_amount (Shift_amount { amount; is_operand; bits }) shift_in_range
  in
  let opaque = declare_opaque symbols ty operation [ left; right ] in
  let extra =
    match Encoding.find_bounds ty with
    | Some (_, high) ->
        let scale = Encoding.make_power_term (Logic.int 2) right in
        let valid_inputs = Logic.(less_equal (int 0) left &&& shift_in_range) in
        [
          Logic.(
            shift_in_range
            ==> (less_equal (int 1) scale
                &&& less_equal scale (Integer (Z.shift_left Z.one (bits - 1)))));
          (match operation with
          | Shift_left ->
              Logic.(
                valid_inputs
                &&& less_equal (multiply left scale) (Integer high)
                ==> equal opaque.term (multiply left scale))
          | _ -> Logic.(valid_inputs ==> equal opaque.term (Logic.truncated_divide left scale)));
        ]
    | None -> []
  in
  Vc.make_evaluated ~assumptions:(opaque.assumptions @ extra) ~checks opaque.term

let eval_bitwise symbols (operation : Intrinsic.scalar) ty left right : Vc.evaluated =
  let opaque = declare_opaque symbols ty operation [ left; right ] in
  let term = opaque.term in
  let extra =
    match Encoding.find_bounds ty with
    | Some (low, _) when Z.sign low < 0 && operation = Bit_and ->
        let masked_by operand =
          Logic.(
            less_equal (int 0) operand ==> (less_equal (int 0) term &&& less_equal term operand))
        in
        [ Logic.(masked_by left &&& masked_by right) ]
    | Some (low, _) when Z.equal low Z.zero -> (
        match operation with
        | Bit_and -> [ Logic.(less_equal term left &&& less_equal term right) ]
        | _ ->
            let lower =
              if operation = Bit_or then [ Logic.(less_equal left term &&& less_equal right term) ]
              else []
            in
            let exponent_var = Symbols.make_variable "exponent" in
            let exponent = Logic.Symbol exponent_var in
            let below value = Logic.less value (Encoding.make_power_term (Logic.int 2) exponent) in
            lower
            @ [
                Logic.less_equal term (Logic.add left right);
                Logic.forall
                  ( [ (exponent_var, Logic.Int) ],
                    Logic.(
                      less_equal (int 0) exponent &&& below left &&& below right ==> below term) );
              ])
    | _ -> []
  in
  Vc.make_evaluated ~assumptions:(opaque.assumptions @ extra) term

let eval_bit_count (operation : Intrinsic.scalar) ty value ~fallback : Vc.evaluated =
  match (Encoding.find_bounds ty, find_width ty) with
  | Some (low, _), Some bits when bits > 0 ->
      let count counted =
        Logic.Apply (Logic.Symbol.Bit_count { count = counted; width = bits }, [ value ])
      in
      let term = count operation and width = Logic.int bits in
      let in_width measured = Logic.(less_equal (int 0) measured &&& less_equal measured width) in
      let extra =
        if not (Z.equal low Z.zero) then []
        else
          let leading = count Leading_zeros
          and trailing = count Trailing_zeros
          and ones = count Count_ones in
          let power exponent = Encoding.make_power_term (Logic.int 2) exponent in
          let nonzero = Logic.not_ (Logic.equal value (Logic.int 0)) in
          let below_highest = Logic.subtract width leading in
          Logic.
            [
              in_width leading &&& in_width trailing &&& in_width ones;
              nonzero
              ==> (less_equal (power (subtract (int (bits - 1)) leading)) value
                  &&& less value (power below_highest));
              equal (equal ones (int 0)) (equal value (int 0));
              nonzero ==> less_equal ones below_highest;
              nonzero
              &&& equal (add value (int 1)) (power below_highest)
              ==> equal ones below_highest;
              nonzero ==> less_equal (add trailing leading) (int (bits - 1));
              equal value (int 0) ==> (equal trailing width &&& equal leading width);
            ]
      in
      Vc.make_evaluated ~assumptions:(in_width term :: extra) term
  | _ -> pure (fallback ())

let eval_convert ~is_spec env symbols ~source ~origin source_ty target value ~fallback :
    Vc.evaluated =
  let location = Env.locate env source origin and at = Env.quote source origin in
  match
    ( Encoding.find_float_format source_ty,
      Encoding.find_float_format target,
      Encoding.find_bounds source_ty,
      Encoding.find_bounds target,
      find_width target )
  with
  | Some format, None, _, Some ((low, _) as bounds), Some width when width > 0 ->
      let checks =
        panic_check env location
          (Float_conversion { at; target })
          (make_float_fits format bounds value)
      in
      let is_signed = Z.lt low Z.zero in
      let operator : Logic.operator =
        if is_signed then Fp_to_sbv { width; rounding_mode = Toward_zero }
        else Fp_to_ubv { width; rounding_mode = Toward_zero }
      in
      let term = Logic.integer_of_bits ~is_signed ~width (Logic.Operation (operator, [ value ])) in
      Vc.make_evaluated ~assumptions:[ Encoding.make_in_range target term ] ~checks term
  | None, Some format, _, _, _ when is_numeric source_ty ->
      pure (make_float_of_integer format Nearest_ties_to_even value)
  | Some _, Some (exponent, significand), _, _, _ ->
      pure
        (Logic.Operation
           (To_fp { exponent; significand; rounding_mode = Some Nearest_ties_to_even }, [ value ]))
  | None, None, Some _, Some _, _ when Types.is_builtin Character target ->
      let in_range = Encoding.make_in_range target value in
      let checks = panic_check env location (Not_a_scalar_value { at }) in_range in
      Vc.make_evaluated
        ~assumptions:(if (not is_spec) && checks = [] then [ in_range ] else [])
        ~checks value
  | None, None, Some _, Some _, Some _ ->
      let opaque = declare_opaque symbols target Convert [ value ] in
      Vc.make_evaluated ~assumptions:opaque.assumptions
        (Logic.ite (Encoding.make_in_range target value) value opaque.term)
  | _ -> pure (fallback ())

let eval_float (operation : Intrinsic.scalar) operands =
  match (operation, operands) with
  | Add, [ _; _ ] -> Some (Logic.Operation (Fp_add Nearest_ties_to_even, operands))
  | Subtract, [ _; _ ] -> Some (Logic.Operation (Fp_sub Nearest_ties_to_even, operands))
  | Multiply, [ _; _ ] -> Some (Logic.Operation (Fp_mul Nearest_ties_to_even, operands))
  | Divide, [ _; _ ] -> Some (Logic.Operation (Fp_div Nearest_ties_to_even, operands))
  | Ieee_equal, [ _; _ ] -> Some (Logic.Operation (Fp_eq, operands))
  | Ieee_less, [ _; _ ] -> Some (Logic.Operation (Fp_lt, operands))
  | Equal, [ left; right ] -> Some (Encoding.make_float_equal left right)
  | Less, [ left; right ] -> Some (make_float_less left right)
  | Negate, [ _ ] -> Some (Logic.Operation (Fp_neg, operands))
  | Square_root, [ _ ] -> Some (Logic.Operation (Fp_sqrt Nearest_ties_to_even, operands))
  | Floor, [ _ ] -> Some (Logic.Operation (Fp_round_to_integral Toward_negative, operands))
  | Ceiling, [ _ ] -> Some (Logic.Operation (Fp_round_to_integral Toward_positive, operands))
  | Truncate, [ _ ] -> Some (Logic.Operation (Fp_round_to_integral Toward_zero, operands))
  | Round_to_even, [ _ ] ->
      Some (Logic.Operation (Fp_round_to_integral Nearest_ties_to_even, operands))
  | Is_nan, [ _ ] -> Some (Logic.Operation (Fp_is_nan, operands))
  | Fused_multiply_add, [ _; _; _ ] ->
      Some (Logic.Operation (Fp_fma Nearest_ties_to_even, operands))
  | _ -> None

let eval_primitive ?(is_spec = false) env symbols ~source ~origin (operation : Intrinsic.scalar)
    types operands ~arguments ~fallback : Vc.evaluated =
  let location = Env.locate env source origin in
  Option.iter
    (fun parameter ->
      Env.raise_unsupported location
        (Intrinsic_at_parameter { operation = Scalar operation; parameter }))
    (List.find_opt (function Types.Parameter _ | Projection _ -> true | _ -> false) types);
  let is_float =
    match types with ty :: _ -> Encoding.find_float_format ty <> None | [] -> false
  in
  let has_fixed_width ty = Option.is_some (find_width ty) in
  match if is_float then eval_float operation operands else None with
  | Some term -> pure term
  | None -> (
      match (operation, types, operands) with
      | (Add | Subtract | Multiply | Divide | Remainder), ty :: _, [ left; right ]
        when is_numeric ty -> (
          match find_exact_integer_result operation left right with
          | Some (exact, is_division) ->
              eval_arithmetic ~is_spec env ~source ~origin ty operation exact is_division left right
          | None -> pure (fallback ()))
      | Negate, ty :: _, [ inner ] when not is_float ->
          let negated = Logic.negate inner in
          if Encoding.find_bounds ty <> None then
            let in_range = Encoding.make_in_range ty negated in
            let checks =
              panic_check env location
                (Overflow { at = Env.quote source origin; type_ = ty })
                in_range
            in
            Vc.make_evaluated
              ~assumptions:(if (not is_spec) && checks = [] then [ in_range ] else [])
              ~checks negated
          else if ty <> Types.Integer then Env.raise_unsupported location (Negation_of ty)
          else pure negated
      | (Complement | Swap_bytes), ty :: _, [ value ] when has_fixed_width ty ->
          declare_opaque symbols ty operation [ value ]
      | (Shift_left | Shift_right), ty :: rest, [ left; right ]
        when match rest with amount_ty :: _ -> is_numeric amount_ty | [] -> true ->
          eval_shift env symbols ~source ~origin
            ~amount_origin:(Option.join (List.nth_opt arguments 1))
            operation ty left right
      | (Bit_and | Bit_or | Bit_xor), ty :: _, [ left; right ] when has_fixed_width ty ->
          eval_bitwise symbols operation ty left right
      | (Rotate_left | Rotate_right), ty :: _, [ left; right ] when has_fixed_width ty ->
          declare_opaque symbols ty operation [ left; right ]
      | (Wrapping_add | Wrapping_subtract | Wrapping_multiply), ty :: _, [ left; right ] -> (
          match
            (Encoding.find_bounds ty, find_width ty, find_exact_integer_result operation left right)
          with
          | Some (low, high), Some _, Some (exact, _) ->
              let modulus = Z.succ (Z.sub high low) in
              pure
                (Logic.add (Logic.Integer low)
                   (Logic.Operation
                      (Mod, [ Logic.subtract exact (Logic.Integer low); Logic.Integer modulus ])))
          | _ -> pure (fallback ()))
      | (Add_overflows | Subtract_overflows | Multiply_overflows), ty :: _, [ left; right ] -> (
          match (find_width ty, find_exact_integer_result operation left right) with
          | Some _, Some (exact, _) -> pure (Logic.not_ (Encoding.make_in_range ty exact))
          | _ -> pure (fallback ()))
      | Multiply_high, ty :: _, [ left; right ] -> (
          match find_width ty with
          | Some bits when bits > 0 ->
              pure
                (Logic.Operation
                   (Div, [ Logic.multiply left right; Logic.Integer (Z.shift_left Z.one bits) ]))
          | _ -> pure (fallback ()))
      | Equal, ty :: _, [ left; right ] when is_numeric ty || Types.is_builtin Bool ty ->
          pure (Logic.equal left right)
      | Less, ty :: _, [ left; right ] when is_numeric ty -> pure (Logic.less left right)
      | Fits, [ source_ty; target ], [ value ] -> (
          match
            ( Encoding.find_float_format source_ty,
              Encoding.find_bounds source_ty,
              Encoding.find_bounds target,
              find_width target )
          with
          | None, Some _, Some _, _ -> pure (Encoding.make_in_range target value)
          | Some format, None, Some bounds, Some _ -> pure (make_float_fits format bounds value)
          | _ -> pure (fallback ()))
      | Convert, [ source_ty; target ], [ value ] ->
          eval_convert ~is_spec env symbols ~source ~origin source_ty target value ~fallback
      | (Leading_zeros | Trailing_zeros | Count_ones), ty :: _, [ value ] ->
          eval_bit_count operation ty value ~fallback
      | From_bits, [ bits; target ], [ value ] -> (
          match (Encoding.find_float_format target, find_width bits) with
          | Some ((exponent, significand) as format), Some width when width = exponent + significand
            ->
              pure (make_float_from_bits format width value)
          | _ -> pure (fallback ()))
      | To_bits, [ source_ty; bits ], [ value ] -> (
          match (Encoding.find_float_format source_ty, find_width bits) with
          | Some ((exponent, significand) as format), Some width when width = exponent + significand
            ->
              let symbol =
                Logic.Symbol.Opaque_operation
                  { operation = To_bits; type_ = bits; integer = Some (width, false) }
              in
              Symbols.declare symbols
                (Logic.Function (symbol, [ Encoding.sort_of source_ty ], Encoding.sort_of bits));
              let term = Logic.Apply (symbol, [ value ]) in
              Vc.make_evaluated
                ~assumptions:
                  [
                    Encoding.make_in_range bits term;
                    Logic.(
                      not_ (is_nan value) ==> equal (make_float_from_bits format width term) value);
                  ]
                term
          | _ -> pure (fallback ()))
      | _ -> pure (fallback ()))
