type changed_part = {
  root_key : Locals.local;
  declared_root_type : Types.ty;
  root_description : Catalog.Prover.value;
  fields : string list;
}

type t
type resolved

val enter :
  Vc.builder ->
  Charges.tracker ->
  source:Env.source ->
  substitution:Types.substitution ->
  Store.t ->
  entry:Store.t ->
  Mir.loop_clause list ->
  holds:changed_part list ->
  changed:changed_part list ->
  t

val declare_iterations : Vc.builder -> Spec.runner -> t -> Logic.term option

val enter_head :
  Vc.builder ->
  Spec.runner ->
  source:Env.source ->
  substitution:Types.substitution ->
  Store.t ->
  t ->
  iterations:Logic.term option ->
  Store.t

val check_iterations :
  head_vc:Vc.builder ->
  checks_vc:Vc.builder ->
  Charges.tracker ->
  source:Env.source ->
  substitution:Types.substitution ->
  Core.origin ->
  Store.t ->
  t ->
  iterations:Logic.term option ->
  iteration_bounds:Logic.term list ->
  facts:Logic.term list ->
  ends:(Logic.term * Store.t) list ->
  breaks:(Logic.term * Store.t) list ->
  resolved

val leave :
  Vc.builder ->
  Charges.tracker ->
  source:Env.source ->
  substitution:Types.substitution ->
  clause_at:Store.t ->
  Store.t ->
  resolved ->
  iterations:Logic.term option ->
  most:Logic.term list ->
  Store.t

val leave_counted :
  Vc.builder ->
  Charges.tracker ->
  source:Env.source ->
  substitution:Types.substitution ->
  clause_at:Store.t ->
  Store.t ->
  resolved ->
  iterations:Logic.term option ->
  most:Logic.term list ->
  count:Logic.term ->
  facts:Logic.term list ->
  Store.t
