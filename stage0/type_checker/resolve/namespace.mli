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

val builtin_entries : Names.entry list
val list_entries : Syntax.file -> Names.entry list

val declare_module :
  Names.symbol_table ->
  visible_packages:Path.package list ->
  parsed_file list ->
  module_declarations

val find_impl_heads : Names.symbol_table -> Path.t -> (Path.t * Path.t) option

type inherited_method = { key : Names.key; synthesized_from : Names.key }

val list_inherited_methods :
  impl:Names.key ->
  impl_members:Names.key list ->
  trait:Names.declaration ->
  trait_members:Names.key list ->
  inherited_method list

val compare_key : Names.key -> Names.key -> int
