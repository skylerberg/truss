type t = {
  mutable declarations : Logic.declaration list;
  declared : Logic.sort list Tables.Symbol_table.t;
  definitions : unit Tables.Symbol_table.t;
  mutable fresh_counter : int;
  mutable active_binders : (Logic.symbol * Logic.sort) list;
}

let create () =
  {
    declarations = [];
    declared = Tables.Symbol_table.create 64;
    definitions = Tables.Symbol_table.create 8;
    fresh_counter = 0;
    active_binders = [];
  }

let make_variable ?(numbers = []) label = Logic.Symbol.Variable { label; numbers }

let fresh_name arena label =
  arena.fresh_counter <- arena.fresh_counter + 1;
  make_variable label ~numbers:[ arena.fresh_counter ]

let declare arena (declaration : Logic.declaration) =
  let declare_symbol name arguments =
    if
      Option.is_none (Signatures.find_signature name)
      && not (Tables.Symbol_table.mem arena.declared name)
    then begin
      Tables.Symbol_table.replace arena.declared name arguments;
      arena.declarations <- declaration :: arena.declarations
    end
  in
  match declaration with
  | Constant (name, _) -> declare_symbol name []
  | Function (name, arguments, _) -> declare_symbol name arguments
  | Definition { symbol; _ } ->
      if not (Tables.Symbol_table.mem arena.definitions symbol) then begin
        Tables.Symbol_table.replace arena.definitions symbol ();
        arena.declarations <- declaration :: arena.declarations
      end
  | Datatype _ -> invalid_arg "Symbols.declare: a datatype is derived from its sort"

let fresh_constant arena label sort =
  let symbol = fresh_name arena label in
  declare arena (Logic.Constant (symbol, sort));
  symbol

let fresh arena label sort =
  match arena.active_binders with
  | [] -> Logic.Symbol (fresh_constant arena label sort)
  | binders ->
      let ordered = List.rev binders in
      let symbol = fresh_name arena label in
      declare arena (Logic.Function (symbol, List.map snd ordered, sort));
      Logic.Apply (symbol, List.map (fun (var, _) -> Logic.Symbol var) ordered)

let with_binders arena binders action =
  let previous = arena.active_binders in
  let added =
    List.fold_left
      (fun acc ((var, _) as entry) ->
        if List.exists (fun (existing, _) -> existing = var) acc then acc else entry :: acc)
      previous binders
  in
  arena.active_binders <- added;
  Fun.protect ~finally:(fun () -> arena.active_binders <- previous) action

let mark arena = arena.fresh_counter
let decl_mark arena = List.length arena.declarations

let is_fresh_between start_mark end_mark = function
  | Logic.Symbol.Variable { numbers = [ id ]; _ } -> id > start_mark && id <= end_mark
  | _ -> false

let mentions_fresh_since mark term =
  Logic.exists_subterm
    (function
      | Logic.Symbol (Logic.Symbol.Variable { numbers = [ id ]; _ })
      | Logic.Apply (Logic.Symbol.Variable { numbers = [ id ]; _ }, _) ->
          id > mark
      | _ -> false)
    term

let find_argument_sorts arena symbol = Tables.Symbol_table.find_opt arena.declared symbol
let is_defined arena symbol = Tables.Symbol_table.mem arena.definitions symbol
let list_declarations arena = List.rev arena.declarations

let list_declarations_since arena mark =
  let count = List.length arena.declarations - mark in
  if count <= 0 then [] else List.rev (List.take count arena.declarations)
