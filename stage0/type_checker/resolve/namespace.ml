module Path_table = Hashtbl.Make (Path)

module Item_table = Hashtbl.Make (Structural_key.Make (struct
  type t = Path.file * int
end))

let convert_visibility : Syntax.visibility option -> Names.visibility = function
  | None -> Private
  | Some Internal -> Internal
  | Some Public -> Public
  | Some Public_opaque -> Public_opaque

let convert_intended : Syntax.intended_kind -> Names.named = function
  | Intended_function -> Function
  | Intended_constant -> Constant
  | Intended_type -> Type
  | Intended_trait -> Trait
  | Intended_capability -> Capability
  | Intended_theorem -> Theorem

let find_entry (definition : Syntax.definition) =
  let make_entry (name : Syntax.name) kind generic : Names.entry option =
    Some { name = name.text; kind; visibility = convert_visibility definition.visibility; generic }
  in
  match definition.kind with
  | Function { signature = { name = Plain_name name; generics; _ }; _ } ->
      make_entry name Function (generics <> [])
  | Type_definition { name; generics; _ } -> make_entry name Type (generics <> [])
  | Trait { name; generics; _ } -> make_entry name Trait (generics <> [])
  | Capability { name; _ } -> make_entry name Capability false
  | Constant { name = Plain_name name; _ } -> make_entry name Constant false
  | Theorem { name; generics; _ } -> make_entry name Theorem (generics <> [])
  | Definition_error { name = Some (Plain_name name); intended = Some intended } ->
      make_entry name (convert_intended intended) false
  | Function _ | Method_declaration _ | Constant _ | Impl _ | Capability_impl _ | Test _
  | Law_proof _ | Definition_error _ ->
      None

let list_file_entries (top_levels : Syntax.top_level list) =
  List.filter_map
    (fun (top_level : Syntax.top_level) -> find_entry top_level.definition.value)
    top_levels

let builtin_entries =
  List.map
    (fun builtin : Names.entry ->
      {
        name = Language.Builtin_type.show builtin;
        kind = Type;
        visibility = Public;
        generic = Names.list_builtin_generics builtin <> [];
      })
    Language.Builtin_type.all
  @ List.map
      (fun operation : Names.entry ->
        {
          name = Intrinsic.show_operation operation;
          kind = Function;
          visibility = Public;
          generic = true;
        })
      Intrinsic.operations

type scope = {
  symbols : Names.symbol_table;
  visible_packages : Path.package list;
  file : Path.file;
  imports : (string * Path.module_) list;
}

let find_type_path scope (path : Syntax.path) =
  let from = scope.file.module_ in
  match (path.resolved, path.modules) with
  | Some target, _ -> Some target
  | None, [] -> Option.map snd (Scope.find_bare_type scope.symbols ~from path.last.text)
  | None, first :: rest -> (
      match
        Scope.lookup_module scope.symbols ~visible_packages:scope.visible_packages ~from
          ~imports:scope.imports first.text
          (List.map (fun (name : Syntax.name) -> name.text) rest)
      with
      | Found_module { module_; _ } -> (
          match
            Names.lookup_in scope.symbols ~from module_ path.last.text ~is_kind:Names.is_type_kind
          with
          | Visible (_, path) -> Some path
          | Hidden _ | Absent -> None)
      | Restricted_module | Ambiguous_module _ | No_module | No_package -> None)

let make_unresolved_path (file : Path.file) names : Path.t = Unresolved { file; names }

let resolve_type_path scope (path : Syntax.path) : Path.t =
  match find_type_path scope path with
  | Some resolved -> resolved
  | None ->
      make_unresolved_path scope.file
        (List.map (fun (name : Syntax.name) -> name.text) (path.modules @ [ path.last ]))

let resolve_count scope ~parameters (name : Syntax.name) : Path.argument =
  let module_ = scope.file.module_ in
  if List.mem name.text parameters then Parameter name.text
  else
    match scope.symbols.find_entry module_ name.text with
    | Some { kind = Constant; _ } -> Constant (Top { module_; name = name.text })
    | _ -> Constant (make_unresolved_path scope.file [ name.text ])

let rec resolve_reference scope ~spell ~parameters ~self (written : Syntax.path_type) :
    Path.reference =
  let resolve_local_argument = resolve_argument scope ~spell ~parameters ~self in
  {
    path = resolve_type_path scope written.path;
    arguments =
      List.filter_map
        (function
          | Syntax.Type_argument type_ -> Some (resolve_local_argument type_)
          | Count (value, _) -> Some (Path.Count value)
          | Count_name name -> Some (resolve_count scope ~parameters name)
          | Constraint _ -> None)
        written.arguments;
    associated =
      List.sort compare
        (List.filter_map
           (function
             | Syntax.Constraint (name, type_) -> Some (name.text, resolve_local_argument type_)
             | Type_argument _ | Count _ | Count_name _ -> None)
           written.arguments);
  }

and resolve_argument scope ~spell ~parameters ~self (type_ : Syntax.type_expression) : Path.argument
    =
  match type_.kind with
  | Path_type { path = { modules = []; last; resolved = None }; arguments = []; _ }
    when List.mem last.text parameters ->
      Parameter last.text
  | Path_type written -> Named (resolve_reference scope ~spell ~parameters ~self written)
  | Self_type None ->
      Named
        {
          path = self;
          arguments = List.map (fun name -> Path.Parameter name) parameters;
          associated = [];
        }
  | Self_type (Some _) | Associated _ | Function_type _ | Tuple_type _ | View_type _ | Type_error ->
      Named
        {
          path = make_unresolved_path scope.file [ spell type_.id ];
          arguments = [];
          associated = [];
        }

let resolve_header scope ~spell (trait_ : Syntax.path_type) (head : Syntax.type_head) =
  let for_type = resolve_type_path scope head.path in
  ( resolve_reference scope ~spell
      ~parameters:(Names.list_parameter_names head.generics)
      ~self:for_type trait_,
    for_type )

let restrict_visibility (left : Names.visibility) (right : Names.visibility) : Names.visibility =
  match (left, right) with
  | Private, _ | _, Private -> Private
  | Internal, _ | _, Internal -> Internal
  | (Public | Public_opaque), (Public | Public_opaque) -> Public

let rec list_reference_paths (reference : Path.reference) =
  reference.path :: List.concat_map list_argument_paths reference.arguments

and list_argument_paths : Path.argument -> Path.t list = function
  | Named reference -> list_reference_paths reference
  | Constant path -> [ path ]
  | Parameter _ | Count _ -> []

let derive_header_visibility (symbols : Names.symbol_table) (trait : Path.reference) for_type =
  List.fold_left
    (fun visibility (path : Path.t) ->
      match path with
      | Top { module_; name } -> (
          match symbols.find_entry module_ name with
          | Some entry -> restrict_visibility visibility entry.visibility
          | None -> visibility)
      | _ -> visibility)
    Public
    (for_type :: list_reference_paths trait)

type written = {
  declaration : Names.declaration;
  file : Path.file;
  index : int;
  container : int option;
  item : Syntax.definition Syntax.item;
}

let is_head_kind (symbols : Names.symbol_table) (path : Path.t) ~(kinds : Names.named list) =
  match Names.find_kind symbols path with
  | Some kind when List.mem kind kinds -> (
      match Well_known.find_builtin_type path with Some (Never | Integer) -> false | _ -> true)
  | _ -> false

let list_file_declarations (scope : scope) ~text ~first_index (top_levels : Syntax.top_level list) =
  let file = scope.file in
  let module_ = file.module_ in
  let resolve_owner (head : Syntax.type_head) = resolve_type_path scope head.path in
  let resolve_local_header (item : Syntax.definition Syntax.item) =
    let spell id =
      let span : Source.Definition_span.t = item.positions.spans.(id) in
      String.sub text (item.base + span.start) (span.stop - span.start)
    in
    resolve_header scope ~spell
  in
  let make_written index ?container ~visibility (item : Syntax.definition Syntax.item) path kind
      generic =
    Some
      {
        declaration = { key = { module_; path; ordinal = 0 }; kind; visibility; generic };
        file;
        index;
        container;
        item;
      }
  in
  let declare_method index ~container ~(owner : Names.declaration)
      (item : Syntax.definition Syntax.item) =
    let declare = make_written index ~container ~visibility:owner.visibility item in
    let owner = owner.key.path in
    match item.value.kind with
    | Function { signature; _ } | Method_declaration signature ->
        let name = (Names.extract_signature_name signature).text in
        declare (Method { owner; name }) Method (signature.generics <> [])
    | Definition_error { name = Some (Plain_name name | Member_name (_, name)); _ } ->
        declare (Method { owner; name = name.text }) Method false
    | _ -> None
  in
  let declare_top_level index (item : Syntax.definition Syntax.item) =
    let declare = make_written index ~visibility:(convert_visibility item.value.visibility) item in
    match item.value.kind with
    | Function { signature = { name = Member_name (head, name); generics; _ }; _ } ->
        declare (Method { owner = resolve_owner head; name = name.text }) Method (generics <> [])
    | Constant { name = Member_name (head, name); _ } ->
        declare
          (Member_constant { owner = resolve_owner head; name = name.text })
          Member_constant false
    | Impl { trait_; type_; _ } ->
        let trait, for_type = resolve_local_header item trait_ type_ in
        make_written index
          ~visibility:(derive_header_visibility scope.symbols trait for_type)
          item
          (Impl { module_; trait; for_type })
          Impl (type_.generics <> [])
    | Capability_impl { capability; type_; _ } ->
        let trait, for_type = resolve_local_header item capability type_ in
        make_written index
          ~visibility:(derive_header_visibility scope.symbols trait for_type)
          item
          (Impl { module_; trait; for_type })
          Impl (type_.generics <> [])
    | Test { name; _ } ->
        let text =
          name.first.value
          ^ String.concat "" (List.map (fun (_, (text : Syntax.text)) -> text.value) name.rest)
        in
        declare (Test { module_; name = text }) Test false
    | Law_proof { trait_; law; type_; _ } ->
        let trait, for_type = resolve_local_header item trait_ type_ in
        make_written index
          ~visibility:(derive_header_visibility scope.symbols trait for_type)
          item
          (Law_proof { module_; trait; law = law.text; for_type })
          Law_proof false
    | Definition_error { name = Some (Member_name (head, name)); intended } ->
        let owner = resolve_owner head in
        if intended = Some Intended_constant then
          declare (Member_constant { owner; name = name.text }) Member_constant false
        else declare (Method { owner; name = name.text }) Method false
    | Function _ | Type_definition _ | Trait _ | Capability _ | Constant _ | Theorem _
    | Method_declaration _ | Definition_error _ ->
        Option.bind (find_entry item.value) (fun (entry : Names.entry) ->
            make_written index ~visibility:entry.visibility item
              (Top { module_; name = entry.name })
              (Names.convert_named entry.kind) entry.generic)
  in
  let next_index, declared =
    List.fold_left
      (fun (index, declared) (top_level : Syntax.top_level) ->
        let container = declare_top_level index top_level.definition in
        let owner =
          match (top_level.definition.value.kind, container) with
          | (Trait _ | Impl _ | Capability_impl _ | Capability _), Some container ->
              Some container.declaration
          | _ -> None
        in
        let methods =
          match owner with
          | Some owner ->
              List.mapi
                (fun offset method_item ->
                  declare_method (index + 1 + offset) ~container:index ~owner method_item)
                top_level.methods
          | None -> []
        in
        (index + 1 + List.length top_level.methods, List.rev_append methods (container :: declared)))
      (first_index, []) top_levels
  in
  (next_index, List.filter_map Fun.id (List.rev declared))

let compare_key (left : Names.key) (right : Names.key) =
  match compare left.module_ right.module_ with
  | 0 -> (
      match Path.compare left.path right.path with
      | 0 -> Int.compare left.ordinal right.ordinal
      | order -> order)
  | order -> order

let number_written counts (written : written list) =
  List.map
    (fun (written : written) ->
      let path = written.declaration.key.path in
      let ordinal = Option.value ~default:0 (Path_table.find_opt counts path) in
      Path_table.replace counts path (ordinal + 1);
      {
        written with
        declaration = { written.declaration with key = { written.declaration.key with ordinal } };
      })
    written

let find_impl_heads (symbols : Names.symbol_table) (impl : Path.t) =
  match impl with
  | Impl { trait = { path = trait; _ }; for_type; _ }
    when is_head_kind symbols trait ~kinds:[ Trait; Capability ]
         && is_head_kind symbols for_type ~kinds:[ Type ] ->
      Some (trait, for_type)
  | _ -> None

let find_law_proof_entry (symbols : Names.symbol_table) (declaration : Names.declaration) =
  match declaration.key.path with
  | Law_proof { trait = { path = trait; _ }; law; for_type; _ }
    when is_head_kind symbols trait ~kinds:[ Trait ]
         && is_head_kind symbols for_type ~kinds:[ Type ] ->
      Some ({ trait; law; type_head = for_type } : Names.law_proof_name)
  | _ -> None

type declared_definition = {
  declaration : Names.declaration;
  file : Path.file;
  position : int;
  container : Names.key option;
  item : Syntax.definition Syntax.item;
}

type import = { name : string; module_ : Path.module_; base : int; stop : int }
type parsed_file = { file : Path.file; text : string; syntax : Syntax.file }

type module_declarations = {
  definitions : declared_definition list;
  imports : (Path.file * import list) list;
  impls : ((Path.t * Path.t) * Path.t) list;
  law_proofs : (Names.law_proof_name * Names.key) list;
  diagnostics : (Names.key * Catalog.diagnostic) list;
}

let list_entries (file : Syntax.file) = list_file_entries file.definitions

let list_imports ~visible_packages (file : Syntax.file) =
  List.map
    (fun (item : Syntax.path Syntax.item) ->
      let module_ = Scope.resolve_used_module ~visible_packages item.value in
      { name = item.value.last.text; module_; base = item.base; stop = item.stop })
    file.uses

let is_first (written : written) = written.declaration.key.ordinal = 0

let list_impls symbols (written : written list) =
  List.concat_map
    (fun (written : written) ->
      let impl = written.declaration.key.path in
      if is_first written then
        List.map (fun heads -> (heads, impl)) (Option.to_list (find_impl_heads symbols impl))
      else [])
    written

let list_law_proofs symbols (written : written list) =
  List.filter_map
    (fun (written : written) ->
      if is_first written then
        Option.map
          (fun name -> (name, written.declaration.key))
          (find_law_proof_entry symbols written.declaration)
      else None)
    written

let list_definitions (written : written list) =
  let at_index = Item_table.create 64 in
  List.iter
    (fun (written : written) -> Item_table.replace at_index (written.file, written.index) written)
    written;
  List.map
    (fun (written : written) ->
      {
        declaration = written.declaration;
        file = written.file;
        position = written.index;
        container =
          Option.map
            (fun (container : written) -> container.declaration.key)
            (Option.bind written.container (fun index ->
                 Item_table.find_opt at_index (written.file, index)));
        item = written.item;
      })
    written

type declared_file = {
  parsed : parsed_file;
  imports : import list;
  scope : scope;
  next_index : int;
  written : written list;
}

let declare_file symbols ~visible_packages counts (parsed : parsed_file) =
  let imports = list_imports ~visible_packages parsed.syntax in
  let scope =
    {
      symbols;
      visible_packages;
      file = parsed.file;
      imports = List.map (fun (import : import) -> (import.name, import.module_)) imports;
    }
  in
  let next_index, written =
    list_file_declarations scope ~text:parsed.text ~first_index:0 parsed.syntax.definitions
  in
  { parsed; imports; scope; next_index; written = number_written counts written }

let derive_file ~written_impl_heads counts (declared : declared_file) =
  let expansions =
    List.map
      (fun (written : written) ->
        let key = written.declaration.key in
        ( key,
          Derive.expand ~resolve_type:(find_type_path declared.scope) ~written_impl_heads key
            written.item ))
      declared.written
  in
  let _, derived =
    list_file_declarations declared.scope ~text:declared.parsed.text
      ~first_index:declared.next_index
      (List.concat_map (fun (_, (expansion : Derive.expansion)) -> expansion.impls) expansions)
  in
  ( number_written counts derived,
    List.concat_map
      (fun (key, (expansion : Derive.expansion)) ->
        List.map (fun diagnostic -> (key, diagnostic)) expansion.rejections)
      expansions )

let declare_module symbols ~visible_packages (files : parsed_file list) =
  let counts = Path_table.create 16 in
  let declared_files = List.map (declare_file symbols ~visible_packages counts) files in
  let written = List.concat_map (fun declared -> declared.written) declared_files in
  let written_impls = list_impls symbols written in
  let derived_files =
    List.map (derive_file ~written_impl_heads:(List.map fst written_impls) counts) declared_files
  in
  let derived = List.concat_map fst derived_files in
  {
    definitions = list_definitions (written @ derived);
    imports = List.map (fun declared -> (declared.parsed.file, declared.imports)) declared_files;
    impls = written_impls @ list_impls symbols derived;
    law_proofs = list_law_proofs symbols (written @ derived);
    diagnostics = List.concat_map snd derived_files;
  }

type inherited_method = { key : Names.key; synthesized_from : Names.key }

let list_method_names (members : Names.key list) =
  List.filter_map
    (fun (member : Names.key) ->
      match member.path with Method { name; _ } -> Some name | _ -> None)
    members

let list_inherited_methods ~(impl : Names.key) ~impl_members ~(trait : Names.declaration)
    ~trait_members =
  if trait.kind <> Trait then []
  else
    let written_methods = list_method_names impl_members in
    List.filter_map
      (fun (member : Names.key) ->
        match member.path with
        | Method { name; _ } when not (List.mem name written_methods) ->
            Some
              {
                key =
                  { module_ = impl.module_; path = Method { owner = impl.path; name }; ordinal = 0 };
                synthesized_from = member;
              }
        | _ -> None)
      trait_members
