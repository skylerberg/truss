type induction_premise_finder =
  callee:Path.t ->
  Contracts.clauses ->
  substitution:Types.substitution ->
  inputs:Logic.term list ->
  Logic.term option

type spec_call_checker =
  origin:Core.origin -> Callee.t -> (int * Types.ty * Logic.term) list -> Vc.check list

type runner = {
  env : Env.t;
  symbols : Symbols.t;
  eval_spec : in_axiom:bool -> context -> Mir.formula -> Vc.evaluated;
  induction_bound : Logic.term option;
  find_induction_premise : induction_premise_finder option;
  check_spec_call : spec_call_checker option;
}

and context = {
  runner : runner;
  source : Env.source;
  substitution : Types.substitution;
  locals : Logic.term Locals.t;
  types : Types.ty Locals.t;
  old_locals : Logic.term Locals.t;
  result : Logic.term option;
  final_result : Logic.term option;
  visited : Logic.term option;
  lambdas : Mir.body array;
  binders : (Logic.symbol * Logic.sort * Logic.term) list;
  holds_when : Types.condition;
  evaluating_requires : Path.t list;
  limiting : Logic.symbol list;
}

type evaluated = Vc.evaluated = {
  term : Logic.term;
  assumptions : Logic.term list;
  checks : Vc.check list;
  notes : Vc.note list;
}

type requirement_result = { evaluated : Vc.evaluated; check : Vc.check }

val bind_clauses :
  runner ->
  Contracts.clauses ->
  substitution:Types.substitution ->
  entries:(int * Logic.term) list ->
  exits:(int * Logic.term) list ->
  result:Logic.term option ->
  ?final_result:Logic.term ->
  ?binders:(Logic.symbol * Logic.sort * Logic.term) list ->
  unit ->
  context

val eval_requirements :
  location:Obligation.location ->
  callee_path:Path.t ->
  entry_clauses:Contracts.clauses ->
  entry_sub:Types.substitution ->
  req_ctx:context ->
  callee_clauses:Contracts.clauses ->
  callee_sub:Types.substitution ->
  callee_ctx:context ->
  filter_capability:(Types.capability -> bool) ->
  requirement_result list * requirement_result list * Vc.note list

val eval : context -> Mir.formula -> evaluated

val eval_formula :
  runner ->
  ?in_axiom:bool ->
  ?limiting:Logic.symbol list ->
  source:Env.source ->
  substitution:Types.substitution ->
  self:(Types.ty * Logic.term) option ->
  locals:(Locals.local * Types.ty * Logic.term) list ->
  result:Logic.term option ->
  binders:(Logic.symbol * Logic.sort * Logic.term) list ->
  Mir.formula ->
  Logic.term * Logic.term list * Vc.note list

val holds_where_lent : Mir.formula -> bool
val holds_at_lend_end : Mir.formula -> bool
