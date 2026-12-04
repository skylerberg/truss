type sort = Int | Bool | Float of int * int | Type_sort of Types.ty | Function_sort of int

module Symbol = struct
  type 'term t =
    | Variable of { label : string; numbers : int list }
    | Function of { callee : Path.t; type_arguments : Types.argument list }
    | Limited of { callee : Path.t; type_arguments : Types.argument list }
    | Can_call of { callee : Path.t; type_arguments : Types.argument list }
    | Function_value of { callee : Path.t; type_arguments : Types.argument list }
    | Constant of { path : Path.t; type_arguments : Types.argument list }
    | Evaluated_assertion of { definition : Path.t; condition : int }
    | Generic_value of { owner : Path.t; name : string }
    | Literal of { type_ : Types.ty; value : Language.Literal.t }
    | Named_term of 'term
    | Lambda of { sorts : sort list; definition : 'term }
    | Lifted of 'term t
    | Unspecified of 'term t
    | Constructor of { type_ : Types.ty; variant : string option }
    | Field of { type_ : Types.ty; variant : string option; field : string }
    | Unit
    | Apply of sort list
    | Callback_ensures of sort list
    | Equal of Types.ty
    | Discriminant of Types.ty
    | From_discriminant of Types.ty
    | Valid of Types.ty
    | Hidden_invariants of Types.ty
    | Rank of Types.ty
    | Capacity of Types.ty
    | Range_of of Types.ty
    | Model of Types.ty
    | Slack of Types.ty
    | Potential of Types.ty
    | Potential_measure of Types.ty
    | Block_bytes of { type_ : Types.ty; variant : string option }
    | Callback_cost of { metric : Language.Metric.t; sort : sort }
    | Method_cost of {
        metric : Language.Metric.t;
        method_ : Path.t;
        trait_arguments : Types.argument list;
        self_type : Types.ty;
      }
    | Opaque_operation of {
        operation : Intrinsic.scalar;
        type_ : Types.ty;
        integer : (int * bool) option;
      }
    | Bit_count of { count : Intrinsic.scalar; width : int }
    | System of Intrinsic.runtime
    | Libc_number of Libc.number
    | Cost_most
    | Integer_log
    | Integer_power
end

type rounding_mode = Nearest_ties_to_even | Toward_positive | Toward_negative | Toward_zero

type operator =
  | Not
  | And
  | Or
  | Implies
  | Equal
  | Ite
  | Negate
  | Add
  | Subtract
  | Multiply
  | Div
  | Mod
  | Power
  | Less
  | Less_equal
  | Greater
  | Greater_equal
  | To_real
  | Int2bv of { width : int }
  | Bv2nat
  | Bvnot
  | Bvand
  | Bvor
  | Bvxor
  | Bvshl
  | Bvlshr
  | Bvashr
  | Bvsub
  | Concat
  | Extract of { high : int; low : int }
  | Fp
  | Fp_neg
  | Fp_add of rounding_mode
  | Fp_sub of rounding_mode
  | Fp_mul of rounding_mode
  | Fp_div of rounding_mode
  | Fp_fma of rounding_mode
  | Fp_sqrt of rounding_mode
  | Fp_round_to_integral of rounding_mode
  | Fp_eq
  | Fp_lt
  | Fp_leq
  | Fp_is_nan
  | To_fp of { exponent : int; significand : int; rounding_mode : rounding_mode option }
  | Fp_to_sbv of { width : int; rounding_mode : rounding_mode }
  | Fp_to_ubv of { width : int; rounding_mode : rounding_mode }

type term =
  | Symbol of symbol
  | Integer of Z.t
  | Boolean of bool
  | Bits of int * Z.t
  | Apply of symbol * term list
  | Is of symbol * term
  | Operation of operator * term list
  | Forall of (symbol * sort) list * term list * term
  | Exists of (symbol * sort) list * term

and symbol = term Symbol.t

type declaration =
  | Constant of symbol * sort
  | Function of symbol * sort list * sort
  | Definition of { symbol : symbol; parameters : (symbol * sort) list; result : sort; body : term }
  | Datatype of Types.ty * (symbol * (symbol * sort) list) list

type query = { declarations : declaration list; facts : term list; goal : term }

module Sort_table = Hashtbl.Make (Structural_key.Make (struct
  type t = sort
end))

module Symbol_table = Hashtbl.Make (Structural_key.Make (struct
  type t = symbol
end))

module Term_table = Hashtbl.Make (Structural_key.Make (struct
  type t = term
end))

let list_children = function
  | Symbol _ | Integer _ | Boolean _ | Bits _ -> []
  | Apply (_, arguments) | Operation (_, arguments) -> arguments
  | Is (_, argument) -> [ argument ]
  | Forall (_, triggers, body) -> triggers @ [ body ]
  | Exists (_, body) -> [ body ]

let map_children transform = function
  | (Symbol _ | Integer _ | Boolean _ | Bits _) as term -> term
  | Apply (name, arguments) -> Apply (name, List.map transform arguments)
  | Operation (operator, arguments) -> Operation (operator, List.map transform arguments)
  | Is (constructor, argument) -> Is (constructor, transform argument)
  | Forall (bound, triggers, body) -> Forall (bound, List.map transform triggers, transform body)
  | Exists (bound, body) -> Exists (bound, transform body)

let rec map_bottom_up transform term = transform (map_children (map_bottom_up transform) term)

let iter_subterms visit term =
  let rec walk bound term =
    visit ~bound term;
    match term with
    | Forall (variables, triggers, body) ->
        let inner = variables @ bound in
        List.iter (walk inner) triggers;
        walk inner body
    | Exists (variables, body) -> walk (variables @ bound) body
    | _ -> List.iter (walk bound) (list_children term)
  in
  walk [] term

exception Subterm_matched

let exists_with_bound predicate term =
  try
    iter_subterms
      (fun ~bound subterm -> if predicate ~bound subterm then raise_notrace Subterm_matched)
      term;
    false
  with Subterm_matched -> true

let exists_subterm predicate term = exists_with_bound (fun ~bound:_ term -> predicate term) term

let rec hash_term term =
  let combine hash part = (hash * 31) + part in
  let seed =
    match term with
    | Symbol symbol -> combine 1 (Hashtbl.hash symbol)
    | Integer value -> combine 2 (Z.hash value)
    | Boolean value -> combine 3 (Hashtbl.hash value)
    | Bits (width, value) -> combine (combine 4 width) (Z.hash value)
    | Apply (symbol, _) -> combine 5 (Hashtbl.hash symbol)
    | Is (symbol, _) -> combine 6 (Hashtbl.hash symbol)
    | Operation (operator, _) -> combine 7 (Hashtbl.hash operator)
    | Forall (variables, _, _) -> combine 8 (Hashtbl.hash variables)
    | Exists (variables, _) -> combine 9 (Hashtbl.hash variables)
  in
  List.fold_left (fun hash child -> combine hash (hash_term child)) seed (list_children term)

let show_bits width value =
  "#b" ^ String.init width (fun index -> if Z.testbit value (width - 1 - index) then '1' else '0')

let show_integer value =
  if Z.sign value < 0 then Printf.sprintf "(- %s)" (Z.to_string (Z.neg value))
  else Z.to_string value

let show_sort = function
  | Int -> "Int"
  | Bool -> "Bool"
  | Float (exponent, significand) -> Printf.sprintf "Float%d_%d" exponent significand
  | Type_sort ty -> Types.show ty
  | Function_sort arity -> Printf.sprintf "function/%d" arity

let render_rounding_mode = function
  | Nearest_ties_to_even -> "RNE"
  | Toward_positive -> "RTP"
  | Toward_negative -> "RTN"
  | Toward_zero -> "RTZ"

let render_operator operator =
  let render_rounded name rounding_mode = name ^ " " ^ render_rounding_mode rounding_mode in
  match operator with
  | Not -> "not"
  | And -> "and"
  | Or -> "or"
  | Implies -> "=>"
  | Equal -> "="
  | Ite -> "ite"
  | Negate | Subtract -> "-"
  | Add -> "+"
  | Multiply -> "*"
  | Div -> "div"
  | Mod -> "mod"
  | Power -> "^"
  | Less -> "<"
  | Less_equal -> "<="
  | Greater -> ">"
  | Greater_equal -> ">="
  | To_real -> "to_real"
  | Int2bv { width } -> Printf.sprintf "(_ int2bv %d)" width
  | Bv2nat -> "bv2nat"
  | Bvnot -> "bvnot"
  | Bvand -> "bvand"
  | Bvor -> "bvor"
  | Bvxor -> "bvxor"
  | Bvshl -> "bvshl"
  | Bvlshr -> "bvlshr"
  | Bvashr -> "bvashr"
  | Bvsub -> "bvsub"
  | Concat -> "concat"
  | Extract { high; low } -> Printf.sprintf "(_ extract %d %d)" high low
  | Fp -> "fp"
  | Fp_neg -> "fp.neg"
  | Fp_add rounding_mode -> render_rounded "fp.add" rounding_mode
  | Fp_sub rounding_mode -> render_rounded "fp.sub" rounding_mode
  | Fp_mul rounding_mode -> render_rounded "fp.mul" rounding_mode
  | Fp_div rounding_mode -> render_rounded "fp.div" rounding_mode
  | Fp_fma rounding_mode -> render_rounded "fp.fma" rounding_mode
  | Fp_sqrt rounding_mode -> render_rounded "fp.sqrt" rounding_mode
  | Fp_round_to_integral rounding_mode -> render_rounded "fp.roundToIntegral" rounding_mode
  | Fp_eq -> "fp.eq"
  | Fp_lt -> "fp.lt"
  | Fp_leq -> "fp.leq"
  | Fp_is_nan -> "fp.isNaN"
  | To_fp { exponent; significand; rounding_mode } -> (
      let name = Printf.sprintf "(_ to_fp %d %d)" exponent significand in
      match rounding_mode with
      | Some rounding_mode -> render_rounded name rounding_mode
      | None -> name)
  | Fp_to_sbv { width; rounding_mode } ->
      render_rounded (Printf.sprintf "(_ fp.to_sbv %d)" width) rounding_mode
  | Fp_to_ubv { width; rounding_mode } ->
      render_rounded (Printf.sprintf "(_ fp.to_ubv %d)" width) rounding_mode

type term_printer = {
  render_symbol : symbol -> string;
  render_sort : sort -> string;
  name_binder : int -> symbol -> string;
  list_triggers : (symbol * sort) list -> term list -> term -> term list list;
}

let rec print_term printer bound write term =
  match term with
  | Symbol name -> (
      match List.assoc_opt name bound with
      | Some canonical -> write canonical
      | None -> write (printer.render_symbol name))
  | Integer value -> write (show_integer value)
  | Boolean value -> write (if value then "true" else "false")
  | Bits (width, value) -> write (show_bits width value)
  | Apply (name, arguments) ->
      print_application printer bound write (printer.render_symbol name) arguments
  | Operation (operator, arguments) ->
      print_application printer bound write (render_operator operator) arguments
  | Is (constructor, argument) ->
      print_application printer bound write
        (Printf.sprintf "(_ is %s)" (printer.render_symbol constructor))
        [ argument ]
  | Forall (variables, trigger, body) ->
      print_quantifier printer bound write "forall" variables trigger body
  | Exists (variables, body) -> print_quantifier printer bound write "exists" variables [] body

and print_application printer bound write head = function
  | [] -> write head
  | arguments ->
      write "(";
      write head;
      List.iter
        (fun argument ->
          write " ";
          print_term printer bound write argument)
        arguments;
      write ")"

and print_quantifier printer bound write word variables trigger body =
  let depth = List.length bound in
  let named =
    List.mapi
      (fun index (name, sort) -> (name, printer.name_binder (depth + index) name, sort))
      variables
  in
  write "(";
  write word;
  write " (";
  List.iteri
    (fun index (_, canonical, sort) ->
      if index > 0 then write " ";
      write (Printf.sprintf "(%s %s)" canonical (printer.render_sort sort)))
    named;
  write ") ";
  let bound = List.map (fun (name, canonical, _) -> (name, canonical)) named @ bound in
  match printer.list_triggers variables trigger body with
  | [] ->
      print_term printer bound write body;
      write ")"
  | triggers ->
      write "(! ";
      print_term printer bound write body;
      List.iter
        (fun trigger ->
          write " :pattern (";
          List.iteri
            (fun index term ->
              if index > 0 then write " ";
              print_term printer bound write term)
            trigger;
          write ")")
        triggers;
      write "))"

let render_smt_sort ~render_named = function
  | Int -> "Int"
  | Bool -> "Bool"
  | Float (exponent, significand) -> Printf.sprintf "(_ FloatingPoint %d %d)" exponent significand
  | (Type_sort _ | Function_sort _) as sort -> render_named sort

let show_type_arguments = function
  | [] -> ""
  | arguments -> "[" ^ String.concat ", " (List.map Types.show_argument arguments) ^ "]"

let show_variant = Option.value ~default:"record"

let rec show_symbol : symbol -> string = function
  | Variable { label; numbers } -> String.concat "." (label :: List.map string_of_int numbers)
  | Function { callee; type_arguments } ->
      "function." ^ Path.show callee ^ show_type_arguments type_arguments
  | Limited { callee; type_arguments } ->
      "limited." ^ Path.show callee ^ show_type_arguments type_arguments
  | Can_call { callee; type_arguments } ->
      "can_call." ^ Path.show callee ^ show_type_arguments type_arguments
  | Function_value { callee; type_arguments } ->
      "named." ^ Path.show callee ^ show_type_arguments type_arguments
  | Constant { path; type_arguments } ->
      "constant." ^ Path.show path ^ show_type_arguments type_arguments
  | Generic_value { owner; name } -> Printf.sprintf "generic.%s.%s" (Path.show owner) name
  | Literal { type_; value } ->
      let rec show_literal : Language.Literal.t -> string = function
        | Text text -> Printf.sprintf "%S" text
        | Elements elements -> "[" ^ String.concat ", " (List.map show_literal elements) ^ "]"
      in
      Printf.sprintf "literal.%s.%s" (Types.show type_) (show_literal value)
  | Evaluated_assertion { definition; condition } ->
      Printf.sprintf "evaluated_assertion.%s.%d" (Path.show definition) condition
  | Named_term term -> "named_term(" ^ show_term term ^ ")"
  | Lambda { definition; _ } -> "lambda(" ^ show_term definition ^ ")"
  | Lifted symbol -> show_symbol symbol ^ ".lifted"
  | Unspecified symbol -> show_symbol symbol ^ ".unspecified"
  | Constructor { type_; variant } -> "constructor." ^ Types.show type_ ^ "." ^ show_variant variant
  | Field { type_; variant; field } ->
      "field." ^ Types.show type_ ^ "." ^ show_variant variant ^ "." ^ field
  | Unit -> "Unit.unit"
  | Apply sorts -> String.concat "." ("apply" :: List.map show_sort sorts)
  | Callback_ensures sorts -> String.concat "." ("ensures" :: List.map show_sort sorts)
  | Equal ty -> "equal." ^ Types.show ty
  | Discriminant ty -> "discriminant." ^ Types.show ty
  | From_discriminant ty -> "from_discriminant." ^ Types.show ty
  | Valid ty -> "valid." ^ Types.show ty
  | Hidden_invariants ty -> "hidden_invariants." ^ Types.show ty
  | Rank ty -> "rank." ^ Types.show ty
  | Capacity ty -> "capacity." ^ Types.show ty
  | Range_of sequence -> "range_of." ^ Types.show sequence
  | Model ty -> "model." ^ Types.show ty
  | Slack ty -> "slack." ^ Types.show ty
  | Potential ty -> "potential." ^ Types.show ty
  | Potential_measure ty -> "potential.measure." ^ Types.show ty
  | Block_bytes { type_; variant } -> "bytes." ^ Types.show type_ ^ "." ^ show_variant variant
  | Callback_cost { metric; sort } -> Language.Metric.show metric ^ "." ^ show_sort sort
  | Method_cost { metric; method_; trait_arguments; self_type } ->
      Printf.sprintf "%s.method.%s%s[%s]" (Language.Metric.show metric) (Path.show method_)
        (show_type_arguments trait_arguments)
        (Types.show self_type)
  | Opaque_operation { operation; type_; _ } ->
      Printf.sprintf "operation.%s.%s"
        (Intrinsic.show_operation (Scalar operation))
        (Types.show type_)
  | Bit_count { count; width } ->
      Printf.sprintf "bits.%s.%d" (Intrinsic.show_operation (Scalar count)) width
  | System operation -> "system." ^ Intrinsic.show_operation (Runtime operation)
  | Libc_number number -> "libc.number." ^ Libc.show_number number
  | Cost_most -> "cost.most"
  | Integer_log -> "integer.log"
  | Integer_power -> "integer.power"

and show_term term =
  let buffer = Buffer.create 64 in
  print_term
    {
      render_symbol = show_symbol;
      render_sort = render_smt_sort ~render_named:show_sort;
      name_binder = (fun _ name -> show_symbol name);
      list_triggers = (fun _ _ _ -> []);
    }
    [] (Buffer.add_string buffer) term;
  Buffer.contents buffer

let int value = Integer (Z.of_int value)

let ( &&& ) left right =
  match (left, right) with
  | Boolean true, other | other, Boolean true -> other
  | Boolean false, _ | _, Boolean false -> Boolean false
  | _ -> Operation (And, [ left; right ])

let ( ||| ) left right =
  match (left, right) with
  | Boolean false, other | other, Boolean false -> other
  | Boolean true, _ | _, Boolean true -> Boolean true
  | _ -> Operation (Or, [ left; right ])

let ( ==> ) premise conclusion =
  match (premise, conclusion) with
  | Boolean true, other -> other
  | Boolean false, _ | _, Boolean true -> Boolean true
  | _ -> Operation (Implies, [ premise; conclusion ])

let not_ = function
  | Boolean value -> Boolean (not value)
  | Operation (Not, [ inner ]) -> inner
  | other -> Operation (Not, [ other ])

let equal left right =
  match (left, right) with
  | Integer x, Integer y -> Boolean (Z.equal x y)
  | Boolean x, Boolean y -> Boolean (x = y)
  | _ -> if left = right then Boolean true else Operation (Equal, [ left; right ])

let ite condition then_ else_ =
  match condition with
  | Boolean true -> then_
  | Boolean false -> else_
  | _ -> if then_ = else_ then then_ else Operation (Ite, [ condition; then_; else_ ])

let test_constructor (constructor : symbol) term =
  match (constructor, term) with
  | ( Constructor { type_ = tested_type; variant = tested },
      Apply (Constructor { type_ = built_type; variant = built }, _) )
    when Types.equal tested_type built_type ->
      Boolean (tested = built)
  | _ -> Is (constructor, term)

let negate value = Operation (Negate, [ value ])

let add left right =
  match (left, right) with
  | Integer x, Integer y -> Integer (Z.add x y)
  | (Integer x, other | other, Integer x) when Z.equal x Z.zero -> other
  | _ -> Operation (Add, [ left; right ])

let subtract left right =
  match (left, right) with
  | Integer x, Integer y -> Integer (Z.sub x y)
  | other, Integer x when Z.equal x Z.zero -> other
  | _ when left = right -> Integer Z.zero
  | _ -> Operation (Subtract, [ left; right ])

let multiply left right =
  match (left, right) with
  | Integer x, Integer y -> Integer (Z.mul x y)
  | (Integer x, other | other, Integer x) when Z.equal x Z.one -> other
  | (Integer x, _ | _, Integer x) when Z.equal x Z.zero -> Integer Z.zero
  | _ -> Operation (Multiply, [ left; right ])

let compare_integers operator holds_for_order left right =
  match (left, right) with
  | Integer x, Integer y -> Boolean (holds_for_order (Z.compare x y))
  | _ -> Operation (operator, [ left; right ])

let less = compare_integers Less (fun order -> order < 0)
let less_equal = compare_integers Less_equal (fun order -> order <= 0)
let greater = compare_integers Greater (fun order -> order > 0)
let greater_equal = compare_integers Greater_equal (fun order -> order >= 0)
let conjunction terms = List.fold_left ( &&& ) (Boolean true) terms
let disjunction terms = List.fold_left ( ||| ) (Boolean false) terms

let rec list_conjuncts = function
  | Boolean true -> []
  | Operation (And, parts) -> List.concat_map list_conjuncts parts
  | term -> [ term ]

let rec list_condition_conjuncts = function
  | Boolean true -> []
  | Operation (And, [ outer; inner ]) -> list_condition_conjuncts outer @ [ inner ]
  | condition -> [ condition ]

let nest_under_conditions facts =
  let split = function
    | Operation (Implies, [ condition; fact ]) -> (list_condition_conjuncts condition, fact)
    | fact -> ([], fact)
  in
  let rec nest stated entries =
    let unconditional =
      List.rev
        (List.fold_left
           (fun retained -> function
             | [], fact when not (List.mem fact stated || List.mem fact retained) ->
                 fact :: retained
             | _ -> retained)
           [] entries)
    in
    let stated = unconditional @ stated in
    let groups =
      List.fold_left
        (fun groups entry ->
          match entry with
          | [], _ -> groups
          | first :: rest, fact -> (
              match List.find_opt (fun (key, _) -> key == first || key = first) groups with
              | Some (_, members) ->
                  members := (rest, fact) :: !members;
                  groups
              | None -> (first, ref [ (rest, fact) ]) :: groups))
        [] entries
    in
    conjunction
      (unconditional
      @ List.rev_map
          (fun (first, members) -> first ==> nest (first :: stated) (List.rev !members))
          groups)
  in
  nest [] (List.map split facts)

let truncated_divide left right =
  let is_nonnegative value = greater_equal value (Integer Z.zero) in
  let div dividend divisor = Operation (Div, [ dividend; divisor ]) in
  ite (is_nonnegative left)
    (ite (is_nonnegative right) (div left right) (negate (div left (negate right))))
    (ite (is_nonnegative right)
       (negate (div (negate left) right))
       (div (negate left) (negate right)))

let truncated_remainder left right = subtract left (multiply right (truncated_divide left right))

let integer_of_bits ~is_signed ~width bits =
  let unsigned = Operation (Bv2nat, [ bits ]) in
  if is_signed then
    ite
      (greater_equal unsigned (Integer (Z.shift_left Z.one (width - 1))))
      (subtract unsigned (Integer (Z.shift_left Z.one width)))
      unsigned
  else unsigned

let larger left right =
  match (left, right) with
  | Integer x, Integer y -> Integer (Z.max x y)
  | _ when left = right -> left
  | _ -> ite (greater_equal left right) left right

let smaller left right =
  match (left, right) with
  | Integer x, Integer y -> Integer (Z.min x y)
  | _ when left = right -> left
  | _ -> ite (less_equal left right) left right

let at_least_zero term = larger term (Integer Z.zero)

let combine_linear (sums, constant) =
  let scale (atom, coefficient) = multiply (Integer coefficient) atom in
  let positive = List.filter (fun (_, coefficient) -> Z.sign coefficient > 0) sums in
  let negative =
    List.filter_map
      (fun (atom, coefficient) ->
        if Z.sign coefficient < 0 then Some (atom, Z.neg coefficient) else None)
      sums
  in
  let total =
    List.fold_left (fun total entry -> add total (scale entry)) (Integer Z.zero) positive
  in
  let total =
    if Z.sign constant >= 0 then add total (Integer constant)
    else subtract total (Integer (Z.neg constant))
  in
  List.fold_left (fun total entry -> subtract total (scale entry)) total negative

let rec linearize term =
  let rec add_scaled coefficient term (sums, constant) =
    match term with
    | Integer value -> (sums, Z.add constant (Z.mul coefficient value))
    | Operation (Add, arguments) ->
        List.fold_left
          (fun sums_and_constant argument -> add_scaled coefficient argument sums_and_constant)
          (sums, constant) arguments
    | Operation (Negate, [ inner ]) -> add_scaled (Z.neg coefficient) inner (sums, constant)
    | Operation (Subtract, first :: rest) ->
        List.fold_left
          (fun sums_and_constant argument ->
            add_scaled (Z.neg coefficient) argument sums_and_constant)
          (add_scaled coefficient first (sums, constant))
          rest
    | Operation (Multiply, [ Integer factor; inner ])
    | Operation (Multiply, [ inner; Integer factor ]) ->
        add_scaled (Z.mul coefficient factor) inner (sums, constant)
    | other -> (
        match normalize_node other with
        | Operation (Add, _) as sum -> add_scaled coefficient sum (sums, constant)
        | other -> add_atom coefficient other (sums, constant))
  and add_atom coefficient other (sums, constant) =
    let rec add_to = function
      | [] -> [ (other, coefficient) ]
      | (atom, atom_coefficient) :: rest when atom = other ->
          (atom, Z.add atom_coefficient coefficient) :: rest
      | entry :: rest -> entry :: add_to rest
    in
    (add_to sums, constant)
  and normalize_node = function
    | Apply (Symbol.Cost_most, [ left; right ]) -> (
        let left_sums, left_constant = linearize left
        and right_sums, right_constant = linearize right in
        match List.filter (fun part -> List.mem part right_sums) left_sums with
        | [] ->
            Apply
              ( Symbol.Cost_most,
                [
                  combine_linear (left_sums, left_constant);
                  combine_linear (right_sums, right_constant);
                ] )
        | common ->
            let without_common sums = List.filter (fun part -> not (List.mem part common)) sums in
            add
              (combine_linear (common, Z.zero))
              (Apply
                 ( Symbol.Cost_most,
                   [
                     combine_linear (without_common left_sums, left_constant);
                     combine_linear (without_common right_sums, right_constant);
                   ] )))
    | (Forall _ | Exists _) as term -> term
    | term -> map_children normalize_linear term
  in
  let sums, constant = add_scaled Z.one term ([], Z.zero) in
  (List.filter (fun (_, coefficient) -> not (Z.equal coefficient Z.zero)) sums, constant)

and normalize_linear term = combine_linear (linearize term)

let rec decreases_lexicographically before after =
  match (before, after) with
  | [ right ], [ left ] -> less_equal (Integer Z.zero) right &&& less left right
  | right :: before, left :: after ->
      less_equal (Integer Z.zero) right
      &&& (less left right ||| (equal left right &&& decreases_lexicographically before after))
  | _ -> Boolean true

let mentions symbols =
  exists_with_bound (fun ~bound -> function
    | Symbol name | Apply (name, _) -> List.mem name symbols && not (List.mem_assoc name bound)
    | _ -> false)

let list_free_constants term =
  let constants = ref [] in
  iter_subterms
    (fun ~bound -> function
      | Symbol name when not (List.mem_assoc name bound) -> constants := name :: !constants
      | _ -> ())
    term;
  List.rev !constants

let has_quantifier = exists_subterm (function Forall _ | Exists _ -> true | _ -> false)

let remove_quantified_facts query =
  let rec list_ground_parts = function
    | Operation (And, parts) -> List.concat_map list_ground_parts parts
    | fact when has_quantifier fact -> []
    | fact -> [ fact ]
  in
  { query with facts = List.concat_map list_ground_parts query.facts }

let rec replace ~from ~into term =
  if term = from then into
  else
    match term with
    | (Forall (bound, _, _) | Exists (bound, _)) when mentions (List.map fst bound) from -> term
    | _ -> map_children (replace ~from ~into) term

let rec substitute substitution term =
  match term with
  | Symbol name -> Option.value (List.assoc_opt name substitution) ~default:term
  | Forall (bound, trigger, body) ->
      let inner = remove_bound bound substitution in
      Forall (bound, List.map (substitute inner) trigger, substitute inner body)
  | Exists (bound, body) -> Exists (bound, substitute (remove_bound bound substitution) body)
  | _ -> map_children (substitute substitution) term

and remove_bound bound substitution =
  List.filter (fun (name, _) -> not (List.mem_assoc name bound)) substitution

let is_matchable term =
  not
    (exists_subterm
       (function
         | Operation ((Not | And | Or | Implies | Ite), _) | Forall _ | Exists _ -> true
         | _ -> false)
       term)

let list_triggers ~is_triggering variables body =
  let names = List.map fst variables in
  let rec is_trigger_term = function
    | Symbol _ | Integer _ | Boolean _ | Bits _ -> true
    | Apply (name, arguments) when is_triggering name -> List.for_all is_trigger_term arguments
    | (Apply _ | Operation _ | Is _ | Forall _ | Exists _) as term ->
        (not (mentions names term)) && is_matchable term
  in
  let is_candidate = function
    | Apply ((Symbol.Can_call _ | Symbol.Valid _), _) -> false
    | Apply (name, _ :: _) as term ->
        is_triggering name && mentions names term && is_trigger_term term
    | _ -> false
  in
  let applications = ref [] in
  let rec collect_applications term =
    match term with
    | Forall _ | Exists _ -> ()
    | Apply _ ->
        if not (List.mem term !applications) then applications := term :: !applications;
        List.iter collect_applications (list_children term)
    | _ -> List.iter collect_applications (list_children term)
  in
  collect_applications body;
  let applications = List.rev !applications in
  let list_bound_names_in term = List.filter (fun name -> mentions [ name ] term) names in
  let is_proper_subterm inner term =
    inner <> term
    && List.exists (exists_subterm (fun subterm -> subterm = inner)) (list_children term)
  in
  let rec find_matching bindings pattern term =
    match (pattern, bindings) with
    | _, None -> None
    | Symbol name, Some matched when List.mem name names -> (
        match List.assoc_opt name matched with
        | Some bound -> if bound = term then bindings else None
        | None -> Some ((name, term) :: matched))
    | Apply (name, arguments), _ -> (
        match term with
        | Apply (other, others) when name = other && List.length arguments = List.length others ->
            List.fold_left2 find_matching bindings arguments others
        | _ -> None)
    | _ -> if pattern = term then bindings else None
  in
  let makes_matching_loop trigger =
    List.exists
      (fun term ->
        term <> trigger
        &&
        match find_matching (Some []) trigger term with
        | Some bindings ->
            List.exists (fun (name, bound) -> bound <> Symbol name && mentions names bound) bindings
        | None -> false)
      applications
  in
  let rec extract_conclusion = function
    | Operation (Implies, [ _; inner ]) -> extract_conclusion inner
    | term -> term
  in
  let names_every_variable term = is_candidate term && list_bound_names_in term = names in
  match extract_conclusion body with
  | Operation (Equal, [ (Apply _ as defined); other ])
    when names_every_variable defined && not (names_every_variable other) ->
      [ [ defined ] ]
  | _ -> (
      let candidates = List.filter is_candidate applications in
      let candidates =
        List.filter
          (fun term ->
            not
              (List.exists
                 (fun inner ->
                   is_proper_subterm inner term
                   && list_bound_names_in inner = list_bound_names_in term)
                 candidates))
          candidates
      in
      let with_same_functions trigger =
        let function_of = function Apply (name, _) -> Some name | _ -> None in
        let functions = List.map function_of trigger in
        trigger
        @ List.filter
            (fun term -> (not (List.mem term trigger)) && List.mem (function_of term) functions)
            candidates
        |> List.sort compare
      in
      let list_covering_triggers candidates =
        match List.filter (fun term -> list_bound_names_in term = names) candidates with
        | _ :: _ as covering -> List.map (fun term -> [ term ]) covering
        | [] ->
            List.concat_map
              (fun first ->
                List.filter_map
                  (fun second ->
                    if
                      first < second
                      && List.for_all
                           (fun name ->
                             List.mem name (list_bound_names_in first @ list_bound_names_in second))
                           names
                    then Some (with_same_functions [ first; second ])
                    else None)
                  candidates)
              candidates
            |> List.sort_uniq compare
      in
      match
        list_covering_triggers (List.filter (fun term -> not (makes_matching_loop term)) candidates)
      with
      | [] -> list_covering_triggers candidates
      | triggers -> triggers)

let forall ?(trigger = []) (variables, body) =
  match variables with [] -> body | _ -> Forall (variables, trigger, body)

let choose_triggers ~is_triggering variables trigger body =
  match trigger with [] -> list_triggers ~is_triggering variables body | terms -> [ terms ]

let make_triggering_test declarations =
  let functions = Symbol_table.create 64 in
  List.iter
    (function
      | Function (name, _, _) -> Symbol_table.replace functions name ()
      | Constant _ | Definition _ | Datatype _ -> ())
    declarations;
  List.iter
    (function
      | Definition { symbol; _ } -> Symbol_table.remove functions symbol
      | Constant _ | Function _ | Datatype _ -> ())
    declarations;
  function
  | Symbol.Constructor _ | Field _ | Unit -> true
  | Rank _ -> false
  | name -> Symbol_table.mem functions name

let has_untriggered_fact ?(is_counted = fun _ -> true) query =
  let is_triggering = make_triggering_test query.declarations in
  let rec is_untriggered = function
    | Operation (Implies, [ _; inner ]) -> is_untriggered inner
    | Forall (variables, trigger, body) as quantifier ->
        is_counted quantifier && choose_triggers ~is_triggering variables trigger body = []
    | _ -> false
  in
  List.exists is_untriggered query.facts

let list_declared_symbols ~is_declared term =
  let symbols = ref [] in
  iter_subterms
    (fun ~bound -> function
      | Symbol name when (not (List.mem_assoc name bound)) && is_declared name ->
          symbols := name :: !symbols
      | Apply (name, _) when is_declared name -> symbols := name :: !symbols
      | _ -> ())
    term;
  !symbols

let rec list_premises = function
  | Operation (Implies, [ premise; conclusion ]) ->
      list_conjuncts premise @ list_premises conclusion
  | _ -> []

type assumptions = { assumed : unit Term_table.t; negations : term list Term_table.t }

let assume_conjuncts conjuncts =
  let assumed = Term_table.create 64 in
  List.iter (fun conjunct -> Term_table.add assumed conjunct ()) conjuncts;
  let negations = Term_table.create 16 in
  List.iter
    (function
      | Operation (Not, [ negated ]) -> (
          match
            List.filter
              (fun conjunct -> not (Term_table.mem assumed conjunct))
              (list_conjuncts negated)
          with
          | [] -> ()
          | first_unassumed :: other_unassumed ->
              Term_table.add negations first_unassumed other_unassumed)
      | _ -> ())
    conjuncts;
  { assumed; negations }

let contradicts { assumed; negations } added =
  List.iter (fun conjunct -> Term_table.add assumed conjunct ()) added;
  let is_assumed conjunct = Term_table.mem assumed conjunct in
  let is_contradictory =
    List.exists
      (fun conjunct ->
        (match conjunct with
          | Operation (Not, [ negated ]) -> List.for_all is_assumed (list_conjuncts negated)
          | _ -> false)
        || List.exists (List.for_all is_assumed) (Term_table.find_all negations conjunct))
      added
  in
  List.iter (Term_table.remove assumed) added;
  is_contradictory

let conjoin_condition condition added =
  let assumptions = assume_conjuncts (list_conjuncts condition) in
  let added_conjuncts = list_conjuncts added in
  if contradicts assumptions added_conjuncts then Boolean false
  else if List.for_all (Term_table.mem assumptions.assumed) added_conjuncts then condition
  else condition &&& added

module Hidden_members = struct
  type t = { is_hidden_type : Types.ty -> bool; definition_mentions : bool Symbol_table.t }

  let create ~is_hidden =
    {
      is_hidden_type = Structural_key.memoize is_hidden;
      definition_mentions = Symbol_table.create 64;
    }

  let is_hidden members ty = members.is_hidden_type ty

  let rec is_hidden_member members : symbol -> bool = function
    | Constructor { type_; _ } | Field { type_; _ } | Discriminant type_ ->
        members.is_hidden_type type_
    | (Named_term definition | Lambda { definition; _ }) as name -> (
        match Symbol_table.find_opt members.definition_mentions name with
        | Some is_mentioned -> is_mentioned
        | None ->
            let is_mentioned = is_mentioned_in members definition in
            Symbol_table.replace members.definition_mentions name is_mentioned;
            is_mentioned)
    | Lifted inner | Unspecified inner -> is_hidden_member members inner
    | _ -> false

  and is_mentioned_in members term =
    exists_subterm
      (function
        | Symbol name | Apply (name, _) | Is (name, _) -> is_hidden_member members name
        | Integer _ | Boolean _ | Bits _ | Operation _ | Forall _ | Exists _ -> false)
      term
end

let prune ~find_signature ~list_axioms ~is_written query =
  let declared = Symbol_table.create 64 in
  let bodies = Symbol_table.create 8 in
  List.iter
    (function
      | Constant (name, _) | Function (name, _, _) -> Symbol_table.replace declared name ()
      | Definition { symbol; body; _ } ->
          Symbol_table.replace declared symbol ();
          Symbol_table.replace bodies symbol body
      | Datatype _ -> ())
    query.declarations;
  let without_axioms = ref [] in
  let is_declared name =
    Symbol_table.mem declared name
    || Option.is_some (find_signature name)
       && begin
         Symbol_table.replace declared name ();
         without_axioms := name :: !without_axioms;
         true
       end
  in
  List.iter
    (function
      | Definition { body; _ } -> ignore (list_declared_symbols ~is_declared body)
      | Constant _ | Function _ | Datatype _ -> ())
    query.declarations;
  let reached = Symbol_table.create 64 in
  let rec reach symbols =
    List.iter
      (fun symbol ->
        if not (Symbol_table.mem reached symbol) then begin
          Symbol_table.replace reached symbol ();
          Option.iter
            (fun body -> reach (list_declared_symbols ~is_declared body))
            (Symbol_table.find_opt bodies symbol)
        end)
      symbols
  in
  reach (list_declared_symbols ~is_declared query.goal);
  let is_declared_function = make_triggering_test query.declarations in
  let is_triggering name =
    is_declared_function name
    || match find_signature name with Some (_ :: _, _) -> true | Some ([], _) | None -> false
  in
  let rec needs fact symbols =
    match fact with
    | Operation (Implies, [ _; (Forall _ as inner) ]) -> needs inner symbols
    | Forall _ when is_written fact -> fun () -> List.exists (Symbol_table.mem reached) symbols
    | Forall (variables, trigger, body) -> (
        match choose_triggers ~is_triggering variables trigger body with
        | [] -> fun () -> List.exists (Symbol_table.mem reached) symbols
        | triggers ->
            let triggers =
              List.map (List.concat_map (list_declared_symbols ~is_declared)) triggers
            in
            fun () ->
              List.exists (fun trigger -> List.for_all (Symbol_table.mem reached) trigger) triggers)
    | _ -> fun () -> List.exists (Symbol_table.mem reached) symbols
  in
  let goal_assumptions = assume_conjuncts (list_premises query.goal) in
  let is_vacuous fact = contradicts goal_assumptions (list_premises fact) in
  let distinct =
    let alike_by_start = Hashtbl.create 64 in
    List.filter
      (fun fact ->
        let start_hash = Hashtbl.hash_param 64 256 fact in
        let whole_hash = lazy (hash_term fact) in
        let is_new =
          not
            (List.exists
               (fun (other_hash, other) ->
                 Lazy.force other_hash = Lazy.force whole_hash && other = fact)
               (Hashtbl.find_all alike_by_start start_hash))
        in
        if is_new then Hashtbl.add alike_by_start start_hash (whole_hash, fact);
        is_new)
      (List.filter (fun fact -> not (is_vacuous fact)) query.facts)
  in
  let describe fact =
    let symbols = list_declared_symbols ~is_declared fact in
    (symbols, needs fact symbols)
  in
  let stated = List.map describe distinct in
  let take_axioms_of_new_symbols () =
    let symbols = List.rev !without_axioms in
    without_axioms := [];
    List.concat_map list_axioms symbols
  in
  let rec describe_axioms described axioms =
    match take_axioms_of_new_symbols () with
    | [] -> (List.rev described, axioms)
    | added -> describe_axioms (List.rev_append (List.map describe added) described) (axioms @ added)
  in
  let described_axioms, axioms = describe_axioms [] [] in
  let query = { query with facts = axioms @ distinct } in
  let facts = Array.of_list (described_axioms @ stated) in
  let is_needed = Array.make (Array.length facts) false in
  let changed = ref true in
  while !changed do
    changed := false;
    Array.iteri
      (fun index (symbols, is_ready) ->
        if (not is_needed.(index)) && is_ready () then begin
          is_needed.(index) <- true;
          reach symbols;
          changed := true
        end)
      facts
  done;
  { query with facts = List.filteri (fun index _ -> is_needed.(index)) query.facts }

let declare_derived ~find_signature ~list_constructors ~is_hidden query =
  let declared = Symbol_table.create 64 in
  List.iter
    (function
      | Constant (name, _) | Function (name, _, _) | Definition { symbol = name; _ } ->
          if Option.is_some (find_signature name) then
            invalid_arg
              ("Logic.declare_derived: a declaration of " ^ show_symbol name
             ^ ", whose signature is derived");
          Symbol_table.replace declared name ()
      | Datatype (ty, _) ->
          invalid_arg
            ("Logic.declare_derived: a declaration of the datatype of " ^ Types.show ty
           ^ ", which is derived"))
    query.declarations;
  let reached = Sort_table.create 16 in
  let derived = ref [] in
  let rec reach_sort = function
    | Int | Bool | Float _ | Function_sort _ -> ()
    | Type_sort ty as sort ->
        if not (Sort_table.mem reached sort) then begin
          Sort_table.replace reached sort ();
          if not (is_hidden ty) then
            Option.iter
              (fun constructors ->
                derived := Datatype (ty, constructors) :: !derived;
                List.iter
                  (fun (_, fields) -> List.iter (fun (_, sort) -> reach_sort sort) fields)
                  constructors)
              (list_constructors ty)
        end
  in
  let reach_hidden_member type_ name =
    if not (Symbol_table.mem declared name) then begin
      Symbol_table.replace declared name ();
      let sort = Type_sort type_ in
      reach_sort sort;
      Option.iter
        (List.iter (fun (constructor, fields) ->
             if constructor = name then begin
               List.iter (fun (_, field_sort) -> reach_sort field_sort) fields;
               derived :=
                 (match fields with
                 | [] -> Constant (name, sort)
                 | _ -> Function (name, List.map snd fields, sort))
                 :: !derived
             end;
             List.iter
               (fun (selector, field_sort) ->
                 if selector = name then begin
                   reach_sort field_sort;
                   derived := Function (name, [ sort ], field_sort) :: !derived
                 end)
               fields))
        (list_constructors type_)
    end
  in
  let reach_symbol : symbol -> unit = function
    | (Constructor { type_; _ } | Field { type_; _ }) as name when is_hidden type_ ->
        reach_hidden_member type_ name
    | Constructor { type_; _ } | Field { type_; _ } -> reach_sort (Type_sort type_)
    | Unit -> reach_sort (Type_sort Types.unit)
    | name ->
        if not (Symbol_table.mem declared name) then
          Option.iter
            (fun (inputs, output) ->
              Symbol_table.replace declared name ();
              List.iter reach_sort inputs;
              reach_sort output;
              derived :=
                (match inputs with
                | [] -> Constant (name, output)
                | _ -> Function (name, inputs, output))
                :: !derived)
            (find_signature name)
  in
  let reach_variables = List.iter (fun (_, sort) -> reach_sort sort) in
  let reach_term =
    iter_subterms (fun ~bound:_ -> function
      | Symbol name | Apply (name, _) | Is (name, _) -> reach_symbol name
      | Forall (variables, _, _) | Exists (variables, _) -> reach_variables variables
      | Integer _ | Boolean _ | Bits _ | Operation _ -> ())
  in
  List.iter
    (function
      | Constant (_, sort) -> reach_sort sort
      | Function (_, inputs, output) ->
          List.iter reach_sort inputs;
          reach_sort output
      | Definition { parameters; result; body; _ } ->
          reach_variables parameters;
          reach_sort result;
          reach_term body
      | Datatype _ -> ())
    query.declarations;
  List.iter reach_term query.facts;
  reach_term query.goal;
  { query with declarations = query.declarations @ List.rev !derived }

let max_query_bytes = 2 * 1024 * 1024

type numbering = {
  declared : declaration Symbol_table.t;
  datatypes : (symbol * (symbol * sort) list) list Sort_table.t;
  member_of : (sort * string) Symbol_table.t;
  is_triggering : symbol -> bool;
  symbol_names : string Symbol_table.t;
  symbol_order : symbol Dynarray.t;
  definition_bodies : string Symbol_table.t;
  sort_names : string Sort_table.t;
  sort_order : sort Dynarray.t;
  mutable rendered_bytes : int;
}

let charge_bytes numbering count =
  numbering.rendered_bytes <- numbering.rendered_bytes + count;
  if numbering.rendered_bytes > max_query_bytes then
    Compiler_bug.raise_bug ~stage:"Prover" "the rendered SMT-LIB2 query exceeds the %d-byte limit"
      max_query_bytes

let write_to_buffer numbering buffer text =
  charge_bytes numbering (String.length text);
  Buffer.add_string buffer text

let list_conjunct_queries query =
  let rec list_conjuncts = function
    | Operation (And, parts) -> List.concat_map list_conjuncts parts
    | Operation (Implies, [ premise; conclusion ]) ->
        List.map (fun part -> Operation (Implies, [ premise; part ])) (list_conjuncts conclusion)
    | goal -> [ goal ]
  in
  match list_conjuncts query.goal with
  | [] | [ _ ] -> []
  | goals ->
      List.map
        (fun goal ->
          prune
            ~find_signature:(fun _ -> None)
            ~list_axioms:(fun _ -> [])
            ~is_written:(fun _ -> false)
            { query with goal })
        goals

let rec render_sort_name numbering sort =
  render_smt_sort sort ~render_named:(fun sort ->
      match Sort_table.find_opt numbering.sort_names sort with
      | Some canonical -> canonical
      | None ->
          let canonical = Printf.sprintf "S%d" (Sort_table.length numbering.sort_names) in
          Sort_table.replace numbering.sort_names sort canonical;
          Dynarray.add_last numbering.sort_order sort;
          (match Sort_table.find_opt numbering.datatypes sort with
          | Some constructors ->
              List.iter
                (fun (_, fields) ->
                  List.iter (fun (_, sort) -> ignore (render_sort_name numbering sort)) fields)
                constructors
          | None -> ());
          canonical)

let rec render_symbol_name numbering name =
  match Symbol_table.find_opt numbering.symbol_names name with
  | Some canonical -> Some canonical
  | None -> (
      match Symbol_table.find_opt numbering.declared name with
      | None -> None
      | Some declaration ->
          let canonical = Printf.sprintf "x%d" (Symbol_table.length numbering.symbol_names) in
          Symbol_table.replace numbering.symbol_names name canonical;
          (match declaration with
          | Constant (_, sort) -> ignore (render_sort_name numbering sort)
          | Function (_, inputs, output) ->
              List.iter (fun sort -> ignore (render_sort_name numbering sort)) inputs;
              ignore (render_sort_name numbering output)
          | Definition { parameters; result; body; _ } ->
              List.iter (fun (_, sort) -> ignore (render_sort_name numbering sort)) parameters;
              ignore (render_sort_name numbering result);
              let buffer = Buffer.create 128 in
              print numbering
                (List.mapi
                   (fun index (parameter, _) -> (parameter, Printf.sprintf "b%d" index))
                   parameters)
                buffer body;
              Symbol_table.replace numbering.definition_bodies name (Buffer.contents buffer)
          | Datatype _ -> ());
          Dynarray.add_last numbering.symbol_order name;
          Some canonical)

and render_member_name numbering name =
  Option.map
    (fun (datatype, suffix) -> render_sort_name numbering datatype ^ suffix)
    (Symbol_table.find_opt numbering.member_of name)

and render_function_name numbering name =
  match render_member_name numbering name with
  | Some canonical -> canonical
  | None -> (
      match render_symbol_name numbering name with
      | Some canonical -> canonical
      | None -> invalid_arg ("Logic.text: undeclared symbol " ^ show_symbol name))

and print numbering bound buffer term =
  print_term
    {
      render_symbol = render_function_name numbering;
      render_sort = render_sort_name numbering;
      name_binder = (fun index _ -> Printf.sprintf "b%d" index);
      list_triggers = choose_triggers ~is_triggering:numbering.is_triggering;
    }
    bound
    (write_to_buffer numbering buffer)
    term

let number_symbols query =
  let declared = Symbol_table.create 64 in
  let datatypes = Sort_table.create 8 in
  let member_of = Symbol_table.create 32 in
  List.iter
    (fun declaration ->
      match declaration with
      | Constant (name, _) | Function (name, _, _) | Definition { symbol = name; _ } ->
          Symbol_table.replace declared name declaration
      | Datatype (ty, constructors) ->
          let sort = Type_sort ty in
          Sort_table.replace datatypes sort constructors;
          List.iteri
            (fun index (constructor, fields) ->
              let suffix = Printf.sprintf "_c%d" index in
              Symbol_table.replace member_of constructor (sort, suffix);
              List.iteri
                (fun field (selector, _) ->
                  Symbol_table.replace member_of selector
                    (sort, Printf.sprintf "%s_f%d" suffix field))
                fields)
            constructors)
    query.declarations;
  {
    declared;
    datatypes;
    member_of;
    is_triggering = make_triggering_test query.declarations;
    symbol_names = Symbol_table.create 64;
    symbol_order = Dynarray.create ();
    definition_bodies = Symbol_table.create 8;
    sort_names = Sort_table.create 8;
    sort_order = Dynarray.create ();
    rendered_bytes = 0;
  }

let show_query query =
  let numbering = number_symbols query in
  let render_assertion term =
    let buffer = Buffer.create 128 in
    let write = write_to_buffer numbering buffer in
    write "(assert ";
    print numbering [] buffer term;
    write ")\n";
    Buffer.contents buffer
  in
  let negated_goal = render_assertion (not_ query.goal) in
  let fact_assertions = List.map render_assertion query.facts in
  let output = Buffer.create (min (numbering.rendered_bytes + 128) max_query_bytes) in
  let write = write_to_buffer numbering output in
  let sort_order = Dynarray.to_list numbering.sort_order in
  List.iter
    (fun name ->
      if not (Sort_table.mem numbering.datatypes name) then begin
        write "(declare-sort ";
        write (Sort_table.find numbering.sort_names name);
        write " 0)\n"
      end)
    sort_order;
  let datatypes = List.filter (Sort_table.mem numbering.datatypes) sort_order in
  (match datatypes with
  | [] -> ()
  | _ ->
      write "(declare-datatypes (";
      List.iteri
        (fun index name ->
          if index > 0 then write " ";
          write "(";
          write (Sort_table.find numbering.sort_names name);
          write " 0)")
        datatypes;
      write ") (";
      List.iteri
        (fun index name ->
          if index > 0 then write " ";
          let sort = Sort_table.find numbering.sort_names name in
          write "(";
          List.iteri
            (fun constructor_index (_, fields) ->
              if constructor_index > 0 then write " ";
              let constructor = Printf.sprintf "%s_c%d" sort constructor_index in
              write "(";
              write constructor;
              List.iteri
                (fun field_index (_, field_sort) ->
                  write (Printf.sprintf " (%s_f%d " constructor field_index);
                  write (render_sort_name numbering field_sort);
                  write ")")
                fields;
              write ")")
            (Sort_table.find numbering.datatypes name);
          write ")")
        datatypes;
      write "))\n");
  Dynarray.iter
    (fun name ->
      let canonical = Symbol_table.find numbering.symbol_names name in
      match Symbol_table.find numbering.declared name with
      | Constant (_, sort) ->
          write "(declare-fun ";
          write canonical;
          write " () ";
          write (render_sort_name numbering sort);
          write ")\n"
      | Function (_, inputs, output_sort) ->
          write "(declare-fun ";
          write canonical;
          write " (";
          List.iteri
            (fun index sort ->
              if index > 0 then write " ";
              write (render_sort_name numbering sort))
            inputs;
          write ") ";
          write (render_sort_name numbering output_sort);
          write ")\n"
      | Definition { parameters; result; _ } ->
          write "(define-fun ";
          write canonical;
          write " (";
          List.iteri
            (fun index (_, sort) ->
              if index > 0 then write " ";
              write (Printf.sprintf "(b%d " index);
              write (render_sort_name numbering sort);
              write ")")
            parameters;
          write ") ";
          write (render_sort_name numbering result);
          write " ";
          Buffer.add_string output (Symbol_table.find numbering.definition_bodies name);
          write ")\n"
      | Datatype _ -> ())
    numbering.symbol_order;
  List.iter (Buffer.add_string output) fact_assertions;
  Buffer.add_string output negated_goal;
  write "(check-sat)\n";
  Buffer.contents output

let make_float_literal (exponent, significand) value =
  let bits =
    if exponent = 8 then Z.extract (Z.of_int32 (Int32.bits_of_float value)) 0 32
    else Z.extract (Z.of_int64 (Int64.bits_of_float value)) 0 64
  in
  let fraction = significand - 1 in
  Operation
    ( Fp,
      [
        Bits (1, Z.extract bits (exponent + fraction) 1);
        Bits (exponent, Z.extract bits fraction exponent);
        Bits (fraction, Z.extract bits 0 fraction);
      ] )
