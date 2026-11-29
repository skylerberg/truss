type check = {
  obligation : Catalog.Prover.obligation;
  location : Obligation.location;
  cited : (Resolve.Names.key * Core.origin) option;
  holds_when : Types.condition;
  guarded_by : Types.capability option;
  goal : Logic.term;
  assumed : Logic.term list;
  is_proven_by_evaluation : bool;
  is_bit_vector : bool;
  isolated : Logic.term list option;
  cost_comparison : (Logic.term * Logic.term) option;
}

type note =
  | Hole of Resolve.Names.key * Obligation.location
  | Undecided of Types.condition
  | Withheld of Logic.symbol * Path.t
  | Register_contract of {
      definition : Callee.definition;
      contract : Contracts.contract;
      function_symbol : Logic.symbol;
      can_call_symbol : Logic.symbol;
    }
  | Register_laws of { trait : Types.trait_reference; for_type : Types.ty }
  | Register_constant of {
      symbol : Logic.symbol;
      path : Path.t;
      substitution : Types.substitution;
      try_inline : bool;
    }
  | Register_sequence_elements of Types.ty
  | Quantifier_facts of Logic.term * Logic.term list

type arm = { guard : Logic.term; body : block }

and stmt =
  | Assume of Logic.term
  | Guard of Logic.term
  | Assert of check
  | Branch of arm list
  | Scope of block
  | Note of note

and block = stmt list

type evaluated = {
  term : Logic.term;
  assumptions : Logic.term list;
  checks : check list;
  notes : note list;
}

val pure : Logic.term -> evaluated

val make_evaluated :
  ?assumptions:Logic.term list -> ?checks:check list -> ?notes:note list -> Logic.term -> evaluated

val flatten_to_evaluated : block -> Logic.term -> evaluated

val make_check :
  ?cited:Resolve.Names.key * Core.origin ->
  ?holds_when:Types.condition ->
  ?guarded_by:Types.capability ->
  ?assumed:Logic.term list ->
  ?is_proven_by_evaluation:bool ->
  ?is_bit_vector:bool ->
  ?isolated:Logic.term list ->
  ?cost_comparison:Logic.term * Logic.term ->
  Obligation.location ->
  Catalog.Prover.obligation ->
  Logic.term ->
  check

val assume : Logic.term -> block
val assume_all : Logic.term list -> block
val assert_check : check -> block
val assert_all : check list -> block
val scope : block -> block
val isolate_guards : block -> block
val cite_checks : cited_key:Resolve.Names.key -> block -> block
val export_assumptions : include_asserts:bool -> block -> Logic.term list
val top_guards : block -> Logic.term
val has_hole : block -> bool

type builder

val build : (builder -> 'a) -> block * 'a
val build_block : (builder -> unit) -> block
val emit_block : builder -> block -> unit
val emit_assume : builder -> Logic.term -> unit
val emit_assumes : builder -> Logic.term list -> unit
val emit_guard : builder -> Logic.term -> unit
val emit_assert : builder -> check -> unit
val emit_asserts : builder -> check list -> unit
val emit_note : builder -> note -> unit
val emit_notes : builder -> note list -> unit
val emit_evaluated : builder -> evaluated -> unit
val emit_scope : builder -> (builder -> unit) -> unit
val emit_branch : builder -> arm list -> unit
