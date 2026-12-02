module Parts = Parts

type kind = Language.Definition_kind.t =
  | Function
  | Type
  | Trait
  | Capability
  | Constant
  | Theorem
  | Method
  | Member_constant
  | Impl
  | Test
  | Law_proof

type named = Function | Type | Trait | Capability | Constant | Theorem

let convert_named : named -> kind = function
  | Function -> Function
  | Type -> Type
  | Trait -> Trait
  | Capability -> Capability
  | Constant -> Constant
  | Theorem -> Theorem

let is_type_kind : named -> bool = function
  | Type | Trait | Capability -> true
  | Function | Constant | Theorem -> false

let is_value_kind kind = not (is_type_kind kind)

let is_constant : kind -> bool = function
  | Constant | Member_constant -> true
  | Function | Type | Trait | Capability | Theorem | Method | Impl | Test | Law_proof -> false

type visibility = Language.Visibility.t = Private | Internal | Public
type key = Path.key = { module_ : Path.module_; path : Path.t; ordinal : int }
type declaration = { key : key; kind : kind; visibility : visibility; generic : bool }
type place = { file : Path.file; base : int }
type file_order = { file : Path.file; index : int }

let show_key = Path.show_key

let cover_names names : Source.origin Catalog.range =
  { covering = List.map (fun (name : Syntax.name) : Source.origin -> Written name.id) names }

let cover_path (path : Syntax.path) = cover_names (path.modules @ [ path.last ])

let extract_signature_name (signature : Syntax.signature) =
  match signature.name with Plain_name name | Member_name (_, name) -> name

let classify_receiver (parameters : Syntax.parameter list) : Language.Mode.t option =
  match parameters with
  | { kind = Self_parameter None; _ } :: _ -> Some Read
  | { kind = Self_parameter (Some Mut); _ } :: _ -> Some Mut
  | { kind = Self_parameter (Some Own); _ } :: _ -> Some Own
  | _ -> None

type entry = { name : string; kind : named; visibility : visibility; generic : bool }

let is_public = function Public -> true | Private | Internal -> false

let is_visible_to_package ~(package : Path.package) (module_ : Path.module_) visibility =
  module_.package = package || is_public visibility

type law_proof_name = { trait : Path.t; law : string; type_head : Path.t }

type symbol_table = {
  find_entry : Path.module_ -> string -> entry option;
  module_exists : Path.module_ -> bool;
}

type lookups = {
  symbols : symbol_table;
  list_imports : key -> (string * Path.module_) list;
  split_module : string list -> Path.module_ option;
  list_dependency_names : Path.package -> Path.package list;
  find_key : Path.t -> key option;
  read_declaration : key -> declaration;
  list_declarations : Path.module_ -> declaration list;
  list_declarations_in : Path.file -> declaration list;
  list_package_declarations : Path.package -> declaration list;
  read_definition : key -> Syntax.definition;
  read_order : key -> Source.Node_order.t;
  list_broken_parts : key -> Parts.part list;
  read_file_order : key -> file_order;
  find_container : key -> key option;
  list_contained : key -> key list;
  list_traits_declaring : Path.package -> string -> Path.t list;
  list_impls_of_type : Path.package -> Path.t -> (Path.t * Path.t) list;
  list_impls_of_trait : Path.package -> Path.t -> Path.t list;
  list_impls_of_trait_for_type : Path.package -> trait:Path.t -> type_:Path.t -> Path.t list;
  list_law_proofs : Path.package -> law_proof_name -> key list;
}

let list_visible_packages lookups package =
  List.sort_uniq compare (package :: Path.standard_package :: lookups.list_dependency_names package)

let list_transitive_dependencies lookups package =
  let rec close seen = function
    | [] -> seen
    | name :: rest when List.mem name seen -> close seen rest
    | name :: rest -> close (name :: seen) (lookups.list_dependency_names name @ rest)
  in
  let standard = if package = Path.standard_package then [] else [ Path.standard_package ] in
  List.filter
    (fun name -> name <> package)
    (close [] (standard @ lookups.list_dependency_names package))

let is_package_visible ~(from : Path.module_) ~dependencies package =
  package = from.package || package = Path.standard_package || List.mem package dependencies

let is_visible_module lookups ~(from : Path.module_) (module_ : Path.module_) =
  is_package_visible ~from
    ~dependencies:(lookups.list_dependency_names from.package)
    module_.package
  && lookups.symbols.module_exists module_

type source = {
  read_text : key -> string;
  read_spans : key -> Source.Definition_span.t array;
  read_place : key -> place;
}

let find_syntax_error (lookups : lookups) key part =
  if List.mem part (lookups.list_broken_parts key) then Some Catalog.reported_elsewhere else None

let is_broken lookups key part = Option.is_some (find_syntax_error lookups key part)

let find_definition lookups path =
  Option.map (fun key -> (key, lookups.read_definition key)) (lookups.find_key path)

type generic_kind = Type_kind | Value_kind

let list_parameter_names (generics : Syntax.generic_parameter list) =
  List.filter_map
    (fun (generic : Syntax.generic_parameter) ->
      match generic.kind with
      | Type_parameter (name, _) | Value_parameter (name, _) -> Some name.text
      | Generic_error -> None)
    generics

let list_generic_kinds (generics : Syntax.generic_parameter list) =
  List.filter_map
    (fun (generic : Syntax.generic_parameter) ->
      match generic.kind with
      | Type_parameter (name, _) -> Some (name.text, Type_kind)
      | Value_parameter (name, _) -> Some (name.text, Value_kind)
      | Generic_error -> None)
    generics

let list_builtin_generics : Language.Builtin_type.t -> (string * generic_kind) list = function
  | Array -> [ ("Element", Type_kind); ("count", Value_kind) ]
  | Storage | View -> [ ("Element", Type_kind) ]
  | Shared -> [ ("Value", Type_kind) ]
  | Int8 | Int16 | Int32 | Int64 | UInt8 | UInt16 | UInt32 | UInt64 | Float32 | Float64 | Bool
  | Character | Unit | Never | Integer | Handle ->
      []

let find_generics lookups (path : Path.t) =
  match Well_known.find_builtin_type path with
  | Some builtin -> Some (list_builtin_generics builtin)
  | None -> (
      match find_definition lookups path with
      | Some (key, definition) -> (
          if is_broken lookups key Header then None
          else
            match definition.kind with
            | Type_definition { generics; _ } | Trait { generics; _ } ->
                Some (list_generic_kinds generics)
            | Capability _ -> Some []
            | _ -> None)
      | None -> None)

let find_kind symbols (path : Path.t) =
  match path with
  | Top { module_; name } ->
      Option.map (fun (entry : entry) -> entry.kind) (symbols.find_entry module_ name)
  | _ -> None

type 'visible lookup = Visible of 'visible | Hidden of (Path.t * visibility) | Absent

let is_visible ~(from : Path.module_) (module_ : Path.module_) visibility =
  module_ = from || is_public visibility || (visibility = Internal && module_.package = from.package)

let lookup_in symbols ~(from : Path.module_) module_ name ~is_kind =
  match symbols.find_entry module_ name with
  | Some item when is_kind item.kind ->
      let path : Path.t = Top { module_; name } in
      if is_visible ~from module_ item.visibility then Visible (item, path)
      else Hidden (path, item.visibility)
  | _ -> Absent

let lookup_member lookups ~(from : Path.module_) member =
  match lookups.find_key member with
  | Some key ->
      let declaration = lookups.read_declaration key in
      if is_visible ~from declaration.key.module_ declaration.visibility then Visible member
      else Hidden (member, declaration.visibility)
  | None -> Absent

let map_visible convert = function
  | Visible visible -> Visible (convert visible)
  | Hidden hidden -> Hidden hidden
  | Absent -> Absent

let list_declaring_trait_lookups lookups ~visible_packages ~(from : Path.module_) name =
  List.concat_map
    (fun package ->
      List.map
        (fun (trait : Path.t) ->
          match trait with
          | Top { module_; name = trait_name } ->
              map_visible snd
                (lookup_in lookups.symbols ~from module_ trait_name ~is_kind:(fun (kind : named) ->
                     kind = Trait))
          | _ ->
              Compiler_bug.raise_bug ~stage:"Names" "the trait %s is not a top-level definition"
                (Path.show trait))
        (lookups.list_traits_declaring package name))
    visible_packages
