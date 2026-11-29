type trait_method = {
  trait : Types.trait_reference;
  name : string;
  self_type : Types.ty;
  evidence : Types.evidence;
}

type definition = {
  path : Path.t;
  contract : Contracts.contract option;
  substitution_of : Contracts.clauses -> Types.substitution;
  type_arguments : Types.argument list;
  declaration : Path.t;
  declaration_substitution : Types.substitution;
  trait_method : trait_method option;
  capability_method : (Path.t * string) option;
}

type target =
  | Definition of definition
  | Function_value
  | Intrinsic of { operation : Intrinsic.operation; type_arguments : Types.argument list }

type t = { target : target; lends : Language.Mode.t option; uses : Types.capability_set }

val resolve :
  Env.t ->
  Types.substitution ->
  'operand Core.target ->
  lends:Language.Mode.t option ->
  uses:Types.capability_set ->
  t

val may_abort : Env.t -> definition -> bool
