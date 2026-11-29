let to_bits width term = Logic.Operation (Int2bv { width }, [ term ])
let value_parameter = Logic.Symbol.Variable { label = "bv.value"; numbers = [] }
let left_parameter = Logic.Symbol.Variable { label = "bv.left"; numbers = [] }
let right_parameter = Logic.Symbol.Variable { label = "bv.right"; numbers = [] }

let is_bit_count : Intrinsic.scalar -> bool = function
  | Count_ones | Leading_zeros | Trailing_zeros -> true
  | _ -> false

let make_bit_count_symbol (count : Intrinsic.scalar) width =
  Logic.Symbol.Variable
    { label = "bv." ^ Intrinsic.show_operation (Scalar count); numbers = [ width ] }

let expand_count_ones width bits =
  let rec sum index =
    let bit =
      Logic.Operation (Bv2nat, [ Logic.Operation (Extract { high = index; low = index }, [ bits ]) ])
    in
    if index >= width - 1 then bit else Logic.add bit (sum (index + 1))
  in
  if width <= 0 then Logic.int 0 else sum 0

let scan_first_one ~width ~bit_index bits =
  let rec scan count =
    if count >= width then Logic.int width
    else
      let index = bit_index count in
      let bit = Logic.Operation (Extract { high = index; low = index }, [ bits ]) in
      Logic.ite (Logic.equal bit (Logic.Bits (1, Z.one))) (Logic.int count) (scan (count + 1))
  in
  scan 0

let expand_swap_bytes width bits =
  let byte_count = width / 8 in
  if byte_count <= 1 || width mod 8 <> 0 then bits
  else
    let byte index =
      let low = index * 8 in
      Logic.Operation (Extract { high = low + 7; low }, [ bits ])
    in
    let rec concat index combined =
      if index >= byte_count then combined
      else concat (index + 1) (Logic.Operation (Concat, [ combined; byte index ]))
    in
    concat 1 (byte 0)

let expand_rotate ~width ~first ~second left right =
  let left_bits = to_bits width left in
  let right_bits =
    if width land (width - 1) = 0 then
      Logic.Operation (Bvand, [ to_bits width right; Logic.Bits (width, Z.of_int (width - 1)) ])
    else to_bits width (Logic.Operation (Mod, [ right; Logic.int width ]))
  in
  let complement = Logic.Operation (Bvsub, [ Logic.Bits (width, Z.of_int width); right_bits ]) in
  Logic.Operation
    ( Bvor,
      [
        Logic.Operation (first, [ left_bits; right_bits ]);
        Logic.Operation (second, [ left_bits; complement ]);
      ] )

let find_opaque_definition ~width ~is_signed (operation : Intrinsic.scalar) =
  if width <= 0 then None
  else
    let of_bits bits = Logic.integer_of_bits ~is_signed ~width bits in
    let unary body = Some ([ (value_parameter, Logic.Int) ], of_bits body) in
    let binary body =
      Some ([ (left_parameter, Logic.Int); (right_parameter, Logic.Int) ], of_bits body)
    in
    let value = Logic.Symbol value_parameter
    and left = Logic.Symbol left_parameter
    and right = Logic.Symbol right_parameter in
    let binary_bits operator =
      binary (Logic.Operation (operator, [ to_bits width left; to_bits width right ]))
    in
    match operation with
    | Bit_and -> binary_bits Bvand
    | Bit_or -> binary_bits Bvor
    | Bit_xor -> binary_bits Bvxor
    | Complement -> unary (Logic.Operation (Bvnot, [ to_bits width value ]))
    | Shift_left -> binary_bits Bvshl
    | Shift_right -> binary_bits (if is_signed then Bvashr else Bvlshr)
    | Convert -> unary (to_bits width value)
    | Rotate_left -> binary (expand_rotate ~width ~first:Bvshl ~second:Bvlshr left right)
    | Rotate_right -> binary (expand_rotate ~width ~first:Bvlshr ~second:Bvshl left right)
    | Swap_bytes -> unary (expand_swap_bytes width (to_bits width value))
    | _ -> None

let find_bit_count_body ~width (count : Intrinsic.scalar) =
  if width <= 0 then None
  else
    let bits = to_bits width (Logic.Symbol value_parameter) in
    match count with
    | Count_ones -> Some (expand_count_ones width bits)
    | Leading_zeros -> Some (scan_first_one ~width ~bit_index:(fun index -> width - 1 - index) bits)
    | Trailing_zeros -> Some (scan_first_one ~width ~bit_index:Fun.id bits)
    | _ -> None

let expand_term term =
  Logic.map_bottom_up
    (function
      | Logic.Apply (Bit_count { count; width }, [ argument ]) when width > 0 && is_bit_count count
        ->
          Logic.Apply (make_bit_count_symbol count width, [ argument ])
      | other -> other)
    term

let expand_query (query : Logic.query) : Logic.query =
  let defined = Tables.Symbol_table.create 16 and added = ref [] in
  let record symbol parameters body =
    if not (Tables.Symbol_table.mem defined symbol) then begin
      Tables.Symbol_table.replace defined symbol ();
      added := Logic.Definition { symbol; parameters; result = Logic.Int; body } :: !added
    end
  in
  let collect term =
    Logic.iter_subterms
      (fun ~bound:_ -> function
        | Logic.Apply
            ((Opaque_operation { operation; integer = Some (width, is_signed); _ } as symbol), args)
          -> (
            match find_opaque_definition ~width ~is_signed operation with
            | Some (parameters, body) when List.length args = List.length parameters ->
                record symbol parameters body
            | _ -> ())
        | Logic.Apply (Bit_count { count; width }, [ _ ]) ->
            Option.iter
              (record (make_bit_count_symbol count width) [ (value_parameter, Logic.Int) ])
              (find_bit_count_body ~width count)
        | _ -> ())
      term
  in
  let declarations =
    List.filter_map
      (function
        | Logic.Function
            ( (Opaque_operation { operation; integer = Some (width, is_signed); _ } as symbol),
              inputs,
              Logic.Int ) as declaration -> (
            match find_opaque_definition ~width ~is_signed operation with
            | Some (parameters, body)
              when List.length inputs = List.length parameters
                   && List.for_all (( = ) Logic.Int) inputs ->
                record symbol parameters body;
                None
            | _ -> Some declaration)
        | Logic.Function (Bit_count { count; width }, _, _) when width > 0 && is_bit_count count ->
            None
        | Logic.Definition ({ symbol; body; _ } as definition) ->
            Tables.Symbol_table.replace defined symbol ();
            collect body;
            Some (Logic.Definition { definition with body = expand_term body })
        | (Constant _ | Function _ | Datatype _) as declaration -> Some declaration)
      query.declarations
  in
  List.iter collect query.facts;
  collect query.goal;
  {
    declarations = List.rev !added @ declarations;
    facts = List.map expand_term query.facts;
    goal = expand_term query.goal;
  }
