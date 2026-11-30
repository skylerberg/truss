let node origin : Nodes.node = Node origin

let cover ({ covering } : Source.origin Description.range) =
  { Description.covering = List.map node covering }

let at origin = Description.At (node origin)
let over range = Description.Over (cover range)
let quote origin = Description.Quote (node origin)
let quote_over range = Description.Quote_over (cover range)
let after origin = Description.After (node origin)

let write_hidden path (visibility : Language.Visibility.t) =
  Printf.sprintf "`%s` is %s, so it cannot be used here." (Path.show path)
    (match visibility with
    | Private -> "private to its module"
    | Internal -> "internal to its package"
    | Public | Public_opaque ->
        Compiler_bug.raise_bug ~stage:"Catalog" "%s is public, so it is not hidden" (Path.show path))

let rec show_callee (path : Path.t) =
  match path with
  | Top _ -> (
      match Intrinsic.find_contract_operation path with
      | Some operation -> Types.show_name (Intrinsic.make_operation_path operation)
      | None -> Types.show_name path)
  | Method { owner = Impl { for_type; _ }; name }
  | Method { owner = for_type; name }
  | Member_constant { owner = for_type; name } ->
      show_callee for_type ^ "." ^ name
  | Default _ | Impl _ | Test _ | Law_proof _ | Unresolved _ -> Path.show path

let name_call callee =
  match callee with
  | Some callee -> Printf.sprintf "call to `%s`" (show_callee callee)
  | None -> "call"

let describe_call ?callee (origin : Source.origin) =
  let call = name_call callee in
  match origin with
  | Written _ -> [ Description.Text ("this " ^ call) ]
  | Desugared { desugaring; _ } ->
      let maker =
        match desugaring with
        | For_loop -> [ Description.Text "this `for` loop" ]
        | Quantifier -> [ Text "this quantifier" ]
        | Rewrite | Try -> [ Text "`"; quote origin; Text "`" ]
      in
      (Description.Text ("the " ^ call ^ " that ") :: maker) @ [ Text " makes" ]

let show_field_path parameter fields = String.concat "." (parameter :: fields)
