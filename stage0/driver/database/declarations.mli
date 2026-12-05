val encode_entry :
  source:int -> module_:Path.module_ -> file_name:string -> int -> Names.entry -> Store.entry

type impl_entry = { declared_in : Path.module_; entry : (Path.t * Path.t) * Path.t }

val make_lookups :
  Store.t ->
  note:(Kind.lookup -> int -> string -> unit) ->
  is_package:(Path.package -> bool) ->
  list_dependency_names:(Path.package -> Path.package list) ->
  Names.lookups

val make_source : Store.t -> note:(Kind.lookup -> int -> string -> unit) -> Names.source

type change = { lookup : Kind.lookup; scope : int; name : string; is_spans_only : bool }

val list_replaced_lookups :
  Store.t ->
  before:Store.schema option ->
  after:Store.schema option ->
  (Kind.lookup * int * string) list

type written = {
  changes : change list;
  files_with_changed_imports : int list;
  added : Store.definition list;
  removed : Store.definition list;
}

val written_origin : int
val inherited_method_origin : int

val encode_inherited_method :
  container:int -> Resolve.Namespace.inherited_method -> Store.definition

val decode_key : string -> Names.key
val decode_entry : Store.entry -> Names.entry
val decode_import : Store.import -> Resolve.Namespace.import
val decode_declaration : Store.definition -> Names.declaration
val list_tests : Store.t -> Path.package -> string -> Names.key list
val decode_file : string -> Path.file
val decode_kind : int -> Names.kind
val rank_kind : Names.kind -> int

val write_module :
  Store.t ->
  Path.module_ ->
  files:(Path.file * string) list ->
  Resolve.Namespace.module_declarations ->
  written
