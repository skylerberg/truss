module Namespace = Namespace

module Scope : sig
  val resolve_used_module : visible_packages:Path.package list -> Syntax.path -> Path.module_
end

type specification_function = Walk.specification_function =
  | Log
  | Power
  | Call_cost of Language.Metric.t
  | Calls

type module_path = Walk.module_path = {
  module_ : Path.module_;
  imported : Path.module_ option;
  last_name : Syntax.name;
}

type target = Walk.target =
  | Binding
  | Local of Syntax.id
  | Law_parameter of int
  | Type_parameter of Path.parameter
  | Capability_parameter of Path.parameter
  | Value_parameter of Path.parameter
  | Definition of Names.named * Path.t
  | Variant of Path.t * string
  | Module of module_path
  | Field of string
  | Result_value
  | Old
  | Identical
  | Visited
  | Final
  | Specification_function of specification_function

type bracket = Walk.bracket = Index | Type_arguments | Method_bracket
type section = Walk.section = Interface | Contract | Body

type value = Walk.value =
  | Value_local of Syntax.id
  | Value_generic of Path.parameter
  | Value_field of string
  | Value_law_parameter of int

type resolved = {
  names : target option array;
  brackets : bracket option array;
  holes : (Syntax.id * (string * value) list) list;
}

type resolution = { resolved : resolved; used_imports : string list }

val sections : section list
val merge : resolved list -> resolved
val list_referenced_definitions : resolved -> Path.t list

type head = {
  name : Syntax.name;
  target : target;
  type_arguments : Syntax.bracket_item list option;
}

val find_head : resolved -> Syntax.expression -> head option

val resolve :
  Names.lookups -> Names.key -> (section * (resolution, Catalog.diagnostic list) result option) list

type checked_import = {
  import : Namespace.import;
  module_exists : bool;
  local_entry : Names.entry option;
}

val list_file_diagnostics :
  module_:Path.module_ ->
  dependencies:Path.package list ->
  used:string list option ->
  checked_import list ->
  Catalog.Resolve.import list

type trait_header = {
  associated : string list;
  capabilities : string list;
  required : Path.t list;
  laws : string list;
}

val make_trait_header : Syntax.definition -> resolved -> trait_header option
