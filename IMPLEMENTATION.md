> 🧔 This part of this doc was written by a human. LLMs are not allowed to edit it.

# Truss Implementation

The stage0 compiler is written in OCaml and is compiled to a static binary. When
the Truss compiler builds a program it emits C code as its backend. Truss
programs do not link to a separate runtime, they use libc. Truss packages
compile to a single binary or library.

## Modular Design

Each part of Truss should be modular. This will help make the compiler easier to
develop as well as make it easier to bootstrap the compiler in parts.

> 🤖 LLMs are allowed to edit the doc below this point

## Notes for stage0

### Building

- **Dependencies** are declared in `dune-project`, which generates
  `truss.opam`. Install them with
  `opam install . --deps-only --with-test --with-dev-setup`. On macOS, Zarith
  also needs GMP and `pkgconf` from Homebrew. The `sqlite3` bindings link the
  system's SQLite library, which macOS ships and which Debian and Ubuntu
  package as `libsqlite3-dev`.
- **The code database is a SQLite file,** `.truss/database.sqlite` in a
  project's root. `stage0/driver/database/schema.ml` declares its tables,
  and `Kind.stages` lists its stages in the order they run.
  `sqlite3 .truss/database.sqlite` reads it while a background process has
  it open: `SELECT name FROM definition WHERE kind = 0` lists the
  functions, `SELECT severity, code FROM diagnostic` lists every
  diagnostic,
  `SELECT name, code FROM verdict JOIN definition ON definition.id = verdict.definition WHERE proven = 0`
  lists the obligations that the last check did not prove, and
  `SELECT stage, COUNT(*) FROM stale GROUP BY stage` counts the units that
  wait for each stage, where a stage is its index in `Kind.stages`.
- **Z3 5.3.3** runs the prover's queries, and the prover refuses any other
  version, since another could answer differently. Install it with
  `brew install z3` on macOS, or from the release's archive, and put it on
  the path or name it in `TRUSS_Z3`. CI downloads that release and checks
  its hash.
- **`stage0/tools/prover_queries`** prints the solver's input for each
  obligation that starts at a position, written as a diagnostic writes it:
  `dune exec ./stage0/tools/prover_queries/prover_queries.exe --
  standard/numbers/floats/floats.truss:6:13`. A file of a package is named
  by its path. The output is one script for `z3 -in`, which prints each
  obligation's answer, Z3's reason for an unknown answer, and the steps Z3
  used.
- **The Unicode tables are generated** from the Unicode character database
  files that `stage0/tools/unicode/sources.txt` lists with their hashes:
  the compiler's into `stage0/support/unicode/unicode_tables.ml`, and the standard
  library's into `standard/text/unicode_data/unicode_data.truss`. To move to a new
  version of Unicode, change that list and run
  `stage0/tools/unicode/regenerate.sh`.
- **`dune build`** builds everything, and **`dune fmt`** formats the code
  with the ocamlformat version that `.ocamlformat` pins.
- **`stage0/tools/docs/build.sh`** builds the odoc documentation of every
  library, a page of the library dependency graph, and a page of the
  dependencies between areas into `_build/docs`. On the page of each
  library, `stage0/tools/docs/library_uses` lists the names that the
  library's `.cmt` and `.cmti` files reference in other libraries and the
  names that other libraries reference in it, each linked to its entry in
  odoc's index. After each definition, it lists the modules of any library
  or executable that reference the definition, leaving out the references
  by which a library re-exports its own modules. A page hides the libraries
  and modules of stage0/test and stage0/tools until the reader checks Show
  test and tools. The script needs odoc and
  dune-deps from opam and Graphviz
  and jq from Homebrew, which `dune-project` does not list because CI never
  builds the documentation.
- **CI** (`.github/workflows/ci.yml`) builds, checks formatting, checks that
  `truss.opam` matches `dune-project`, rejects comments, runs every test
  suite, and proves the standard library, on every pull request and every
  push to `main`. It must stay fast: it installs nothing in an ordinary run,
  restores dune's cache and compiled objects from `main`, and gives the
  longest suites runners of their own.

### Libraries

- **A library is a contract with more than one consumer, or a unit that
  must not see its consumer's dependencies.**
- **Each library belongs to one area of stage0,** a directory under
  `stage0`. The dependencies between areas form no cycle.
- **A unit of several modules inside a library is a subdirectory.** The
  library's `dune` file sets `(include_subdirs qualified)`, the
  subdirectory's module of its own name is its interface, and its other
  modules are hidden from the rest of the library, as `lexer/scanner` is.

### The lexer

- **The scanner reads Truss, and the habits read other languages.** The
  scanner's core scans the grammar of [SPECIFICATION.md](SPECIFICATION.md).
  Each form of another language, such as a `//` comment, `===`, `f"..."`,
  or `0755`, belongs to a module of `Habits`, which the scanner asks first
  wherever such a form can start. A habit reports the form and lexes it as
  the Truss token it stands for. A change to Truss's grammar edits the core,
  and a new form of another language edits only the habits.

### The parser

- **The parser reads tokens, never the source text.**
- **The tree holds no positions.** A node holds an id, and its item's span
  table holds the node's span at that index. A definition that only moved
  parses to an equal tree, so a change to positions alone re-runs only the
  parts that report positions, and no stage strips spans to compare two
  trees.

### Stages

- **Every stage after the type checker reads the MIR.** Ownership, the
  prover, and code generation read no core expression.
- **The MIR's types are a library of their own.** `mir` holds the tree, the
  control-flow graph, their traversals, and the parts that the database
  stores, and it depends on no interface lookup. It names the types that it
  holds from the core form, such as `Mir.source_local` and `Mir.target`, so
  a reader of the MIR names `Mir` alone. `mir_builder` lowers the core form
  to the MIR, `call_edges` resolves callees and lists the edges of the call
  graph and the proof graph, and `size_change` decides termination. A
  library that only reads the MIR, such as `moves`, depends on `mir` alone,
  so a change to lowering or to callee resolution rebuilds none of it.
- **Only the type checker, `mir`, `mir_builder`, the database, and tests
  depend on `core`.** A stage after the type checker that depended on
  `core` could read a core expression, and a fact that it derived from one
  could disagree with the MIR that every other stage reads.
- **No stage rebuilds what an earlier stage had,** since a rebuilt fact can
  disagree with the original. The builder lowers each expression once and
  records each fact where it has it, and no stage finds a loop in the
  control-flow graph. A stage that needs a value in another state runs the
  MIR's statements in that state.
- **An error in a synthesized definition is a compiler bug.** The interface
  check reports each derive that cannot be built, such as one over a field
  that lacks the trait, on the type that derives it. A derived method's
  type parameter has a name that a program cannot write, such as
  `Derived_Source`, so it shadows no name of the module. A diagnostic in a
  derived definition therefore means that the derive built wrong code. The
  database raises it as a compiler bug, because dropping it would leave the
  definition failed with no error to report.
- **The values of a type have one definition.** `Types.list_value_ranges`
  gives the ranges of an integer type and of `Character`, whose two ranges
  leave out the surrogates. The pattern checker splits them, the prover
  derives a value's range, the count of a range's values and the value at
  an offset from them, and the code generator's range loop skips the gap
  between them.
- **A body's final expression returns in each branch.** The builder lowers
  the final `if`, `match` or block of a body in tail position: each branch
  returns its own value where it has one, and its end where it has none,
  and no value joins. An obligation checked at a return is then checked on
  the path of one branch, where it is located and can be refuted, and a
  value moved on one branch needs no drop flag.

### Progress

- **A command shows its progress on one status line.** The database
  reports the stage that it drains, with the units done and the stage's
  total, and the backend reports the C files that it has compiled. `Output`
  draws the line on standard error when that is a terminal and the command
  writes no JSON.
- **Printing erases the status line first.** `Output.print` and
  `Output.eprint` erase a drawn line, and `execute` erases it when the
  command ends, so no command clears it.
- **The database reports a stage at its start, at each percent of its
  units, and at its end.** A background process sends each report to its
  client, so a report for each unit would send a message for each unit of
  the program.

### The prover

- **The cost modules hold the rules of cost checking.** A cost is ghost
  state of the one symbolic execution, so the modules that execute the MIR
  call the cost modules at each statement, and a new cost rule edits a cost
  module. Each cost module keeps its own private state, and another cost
  module reads it through that module's functions:

  | Module | Private state |
  |---|---|
  | `Counters` | The bounds and captures of each lambda read, how many recursive costs were assumed, and the types whose saved potential is credited or blocked |
  | `Cost_promises` | The call targets and the counters that the definition's own clauses bound |
  | `Amounts` | The amount of each call, which a loop's cost reads |
  | `Potentials` | Memo tables of the types that hold potential and of the buffers |

  | Module | Holds |
  |---|---|
  | `Costs` | The counters, the terms of an amount, and the join of the amounts spent on two paths |
  | `Counters` | The counters of a body: their assignment from cost clauses, and spending |
  | `Cost_promises` | The cost clauses of a function as obligations at its return |
  | `Potentials` | The potential that a value holds |
  | `Amounts` | The amount that a call or an operation spends |
  | `Loop_costs` | The cost rules of a loop |

- **A worst-case bound is proven at both ends of the exchange rate between
  a callee's bound and its potential.** A callee's `O(f)` is checked against
  `2^17 * f + 2^16` of the callee's units and charged to its caller as
  `f + 1`, so one unit of a callee's bound stands for up to 2^17 of the
  callee's steps, and one unit of potential for one. The work of a callee
  with an amortized bound is therefore its bound less its potential change
  divided by 2^17. An account is affine in that rate, so it is within a
  bound at that rate where it is within the bound at rate 0 and at rate 1.
  `Counters.make_potential_credit` builds `credit(change)`, which is
  `change` or zero by one Boolean that no fact constrains, so each cost
  obligation is proven for both rates. `Loop_costs` credits the potential
  that a loop gained by the same term in a plain account.

  An amortized account has the same exchange rate, for each type that
  holds potential. The potential of a type is worth as many steps as the
  largest unit of a function that takes credit for releasing it, so a
  function whose callee's amortized bound covers a change in that type's
  potential cannot also take that credit at one unit each.
  `Counters.spend_operation` blocks the types that such a callee reaches,
  and `Counters.count_held_potential` counts a decrease in a blocked class
  as zero. A callee that blocks a class which the body already took credit
  for raises `Counters.Blocks_credited_potential`, and
  `Translate.run_blocking` translates the definition again with the class
  blocked from the start, so no term in a query depends on a later call.

  | Rate | Account of a callee with an amortized bound | Rejects |
  |---|---|---|
  | 1 | Its bound less its potential change | A bound that ignores potential that the callee spent |
  | 0 | Its bound | A bound whose steps are paid for by potential that the callee saved |
- **A supposed execution is read under a condition that nothing asserts.**
  A fact of a symbolic state is assumed wherever the state's condition
  holds, so a fact about code that may not run must not enter the state of
  code that does. The prover reads three executions that it only supposes: a
  lambda's body, where the lambda is made, both when it is checked and when
  it is explored for a definition; a call of a function passed for a
  parameter, where its contract is compared with the parameter's; and the
  return of a definition, where a cost clause that names `result` is checked
  to be defined. `Facts.suppose` makes the symbolic state for each: it
  restricts the state by a new Boolean, so every fact and obligation of the
  supposed execution has that Boolean as a premise, and the query stays
  satisfiable where the execution is impossible. Three false proofs came
  from a supposed execution in the symbolic state of code that runs: the
  `ensures` of a function that never returns, which no result meets, denied
  the `requires` it was assumed under; the invariant of a supposed result of
  type `Room[capacity]` gave the body a fact about `capacity`; and a call in
  a lambda's body, explored where the lambda was made, gave the code around
  the lambda the callee's `ensures` about a captured value.
- **The facts of a partial term are assumed under its precondition.** Four
  terms denote a value only where a condition holds: an application of a
  function value, under the `requires` of its contract; an element at an
  index, under the bounds; a call's result, under the callee's `requires`;
  and the result of an intrinsic, under the intrinsic's precondition, which
  `Intrinsics.require_precondition` obliges and never assumes. A symbolic
  state that makes obligations proves the condition before it reads the
  term, and an obligation that is made is assumed, so the term's facts are
  stated in that state as they are. A state that makes none reads a clause
  of another definition and proves nothing, so it takes the condition as a
  premise: `State.restrict_unless_proven` gives that state. That premise is
  all that keeps the claim "this term is a value of its type" from holding
  of arguments that the clause's own definition never showed well defined. A
  callee whose `ensures` names `read(0)` under a premise that its `requires`
  rules out is such a clause.
- **A contract is a specification statement, and every reader stands in
  one of three relations to it.** In the refinement calculus a contract
  with precondition `pre` and postcondition `post`, over the values `w`
  that a call may change, is the statement `assert pre; havoc w; assume
  post`.

  | Relation | In kernel commands |
  |---|---|
  | A body implements a contract | `assume pre`; the body; `assert post` at each exit |
  | A call executes a contract | `assert pre; havoc w; assume post` |
  | Contract 1 refines contract 2: the statement of 1 implements 2 | `assume pre2; assert pre1; havoc w; assume post1; assert post2` |

  Each relation has one reader for each kind of contract. Every reader
  evaluates a clause at given values the same way, in a symbolic state from
  `Contracts.make_entry_state` or `make_exit_state`.

  | Contract of | Implemented by | Executed by | Refined by |
  |---|---|---|---|
  | A definition | The proof of the function: the cases of `Translate.enter_function` | `Calls.call_contract` | An `impl`'s method against its trait's: `Translate.assume_precondition`, and the trait's clauses as cases |
  | A function value: a function parameter's stated contract, or a named function used as a value | A lambda's body, in `Lambdas.read_lambda` | `Specification.oblige_requires` and `assume_ensures`, from `Callbacks` | `Specification.refine`, where a value is passed for a parameter |

  `Specification.t` is the contract of a function value read at given
  entry and exit values: its `requires` and its `ensures`, and no more. A
  definition's contract has parts that a function value's has not, which
  is why `Calls.call_contract` is the reader for a definition: the two
  moments of a lend, the axiom of a logic function, the cost clauses, the
  Panic condition and the measure of a recursion.
  `Specification.oblige_requires` returns the conjunction that it obliged,
  which is the condition under which the call is defined, so its caller
  states the facts of the call in `State.restrict_unless_proven` of that
  condition and reads the `requires` once.

  `Calls.call_contract` is the second row of the first table, one step to
  a function: `oblige_preconditions`; `havoc_mut` for the `mut` arguments;
  the result, which is `apply_logic_function`'s term for a logic function
  and a new value otherwise; `state_axiom`; `assume_ensures`, under the
  precondition that was obliged; and `spend`. `end_lend` is the same
  steps again for the moment a `mut` lend ends. The steps share the
  record `Calls.call`, which holds what the call fixed before any of
  them ran.
- **A contract is resolved once, and its three readers differ only in what
  they prove and what they assume.** The rules are those of modular
  verification with pre- and postconditions. A definition is proven against
  its contract once, and every use relies on that proof alone.

  **A contract has one precondition.** It is the definition's own
  `requires`, or its trait's where it writes none:
  `Contracts.select_precondition_clauses`. A method of an `impl` that
  restates its trait's `requires` in its own terms is proven to restate
  them exactly: `Translate.assume_precondition` obliges that the trait's
  imply the method's (`Impl_precondition`) and that the method's imply the
  trait's (`Trait_precondition`). So every clause set of
  `Contracts.list_clause_sets`, the definition's own, its trait's and
  those that restating traits add, is proven under that one precondition,
  and a call that met it assumes each clause with no premise of its own.
  This prevents a clause that is assumed of arguments outside the
  precondition it was proven under, which a method with a wider
  precondition than its trait made possible. A contract is a list of
  specification cases that share their precondition, as in JML's
  specification inheritance.

  | Reader | Proves | Assumes |
  |---|---|---|
  | The definition's check, `Translate` | Each `ensures` at every return, in `check_return`, and the clauses on a lent part in `check_lent_part` | The precondition, in `assume_precondition` |
  | A call, `Calls` | The precondition, and the Panic condition where the caller may not panic, in `oblige_preconditions` | Each `ensures`, in the symbolic state of the call, in `call_contract` |
  | The axiom of a logic function, `Contract_axioms` | Nothing | Each `ensures`, for every argument in the function's domain |

  `Translate.enter_function` gives the proof of a function its cases. A
  case is a clause set with its costs, and `check_lent_part` and
  `check_return` oblige every case at an exit. The cases of a method of an `impl` are its own clauses,
  its trait's, and the clauses that each restating trait adds to it. The
  proof runs once for every condition that a clause of its cases leaves
  undecided, so a clause with a `when` condition is proven where the
  condition holds. A proof that reads no body, of a law, a type or a
  constant, starts from `Translate.start_proof`.

  **A clause that a restating trait adds is a clause of the method.** This
  is specification inheritance: a subtype adds a specification case to a
  method, and the method's implementation meets every case. The body of
  the method that the type's `impl` of the required trait writes proves
  the added clauses, in the method's own proof and proof-graph node, so
  no proof stands beside it with assumptions of its own.
  `Interface.Impls.list_added_clauses` lists them for a method: the
  restated methods of the traits that the type implements in the package
  of the method's `impl`, each with the substitution of the restating
  trait and, as a condition, the bounds of the restating trait's `impl`.
  The type checker accepts an `impl` of a restating trait only in the
  package that writes the `impl` of the required trait, so every added
  clause that a use can find was a case of the method's proof.
  `Call_edges.list_inherited_contract_formulas` counts the added
  clauses with the trait's own, so a method's contract depends on the
  definitions that an added clause names, and `Cycles` rejects two added
  clauses that depend on each other as it rejects any circular contract.

  A use has only the clauses whose condition holds for its type arguments.
  `Callee.resolve` decides each clause's condition once, with
  `Conditions.keep_holding`, so the contract of a resolved callee holds no
  other clause, and a call, a function value and the axiom of a logic
  function read the same clauses.

  A logic function is total in the logic and unspecified outside its domain.
  Its domain is a condition under which the definition returns: arguments
  that meet its entry assumptions, the precondition, the Panic condition,
  and, for a callee in the recursion group of the definition being proven,
  arguments below the entry in the group's measure or ranking, which is the
  induction hypothesis. A call that
  returned gives its `ensures` without the Panic condition, since
  `uses Panic unless C` says that `C` rules a panic out, not that a return
  implies `C`.

  The arguments meet the entry assumptions where the function's *can-call
  atom* holds, `Logic.Symbol.Can_call` applied to them, and the axiom's
  premise is that atom. A call checks its arguments valid and then assumes
  the atom at them, in `Contract_axioms.assume_can_call`; a call under a
  quantifier's binders assumes it for every bound value that meets the
  binders' premises, triggered by the application, and assumes it in the
  quantifier's scope as well, where a goal under the binders holds it as a
  premise. Typed arguments imply the atom, by a second axiom triggered by
  it: each argument valid with the ranges of its parts, which
  `Validity.make_validity` states with `~includes_ranges:true`, and the
  range of each field that the contract reads. That covers an application
  that the solver reaches through a lambda, a function value or a
  quantified fact, where no call assumed the atom. A function whose
  arguments are typed whatever they are, as integers and sequences are,
  has no premise, and a call of it assumes no atom. The range of a field
  of a function's result is no typing fact: `Values.project_field` states
  it of every result of the function as a lemma, so `holds_slot` of
  `standard/map`, which reads only fields of a sequence's elements, has no
  premise either. Typing must imply the range of every scalar part of the
  arguments: the solver's model-based instantiation builds any value that
  a premise admits, and a value that meets an invariant but holds an
  out-of-range field would make the conclusion false and the query
  inconsistent. The premise is never a disjunction of the atom and typing:
  the solver case splits on such a premise at every instance.

  The facts that reading the contract assumes of the parameters hold of
  every argument in the domain, so each is stated once, and a call adds
  only its can-call atom. The can-call atom of each call that the contract
  makes is a conclusion of the axiom, never a premise, so a function's
  premise names its own fields only, not its callees'. The range of each
  field that the contract reads is a conclusion of a third axiom,
  triggered by the can-call atom. `Logic.nest_under_conditions` writes a
  conclusion as nested implications, so a condition that several facts
  share, such as the left operands of a chain of `&&`, is written once,
  and a fact that an enclosing condition or an outer conjunct states is
  dropped.
  Reading a contract for its axiom checks no argument valid:
  `Validity.check_valid` reads nothing where no obligation can be made, so
  no invariant's facts enter an axiom by way of a check. This is Dafny's
  encoding of functions: `f#canCall(args) ==> postcondition`, with the
  atom derived from typing.

  A function whose `ensures` defines its result by a formula that holds a
  quantifier is an axiom like any other, never a `define-fun`. Z3 expands
  a `define-fun` at every application before it searches, in the goal and
  in every fact, so the function's application is never an atom: a goal
  and a premise that state the function of equal arguments cannot meet by
  congruence, and each expansion adds the formula's quantifiers to the
  query whether or not a proof needs them. The axiom unfolds an application
  only where E-matching or model-based instantiation reaches it.

  A clause whose reading needs a ground value is read again at each call,
  as a clause that the axiom does not state: `Contract_axioms.states`
  leaves it out. A bit count of a parameter is such a clause, since its
  facts compare powers of two, and `Operations.make_power` states the
  lemmas of a power only for an exponent that names no bound value.

  A definition that may abort returns for no argument that the prover
  knows of, so it has no axiom, and a call of it in a specification or a
  proof assumes neither its `ensures` nor that its result is valid. It may
  abort where its code that runs, or a callee's, holds a call of
  `intrinsic.crash` or of an intrinsic that allocates. That is the fact
  `may_abort` of the call graph, which the code database computes for a
  definition from its own code and its callees' facts, and once for the
  members of a recursion group. A proof block, a loop's clauses, a theorem
  and a specification-only function never run: each is read in a symbolic
  state whose `is_ghost` is set, where a call is a specification's, so none
  of them holds an abort site or a callee, and a specification-only
  definition never aborts. A method called through a trait bound and a
  function value have no code to read, so each may abort unless the trait or
  the function's type states `cost allocations == 0`, which every `impl` and
  every function passed then proves. A scalar result keeps its range, since
  a value in range exists for every argument.

  A definition's own code also calls code that it cannot read: a method
  through a bound of its generics, and a function value. Its proof assumed
  the contract of each such call that returned, so its own contract is an
  axiom only where those calls return. Such a call is an abort site unless
  the trait's method, or the function's type, states
  `cost allocations == 0`. A function value has no weaker condition: its
  call leaves the relation of the value in the symbolic state, which the
  definition's own `ensures` can state of its result with
  `visit.ensures(...)`, and that relation holds only of a call that
  returned. A trait's method on a type whose `impl` is known is a callee
  like any other: the method that the `impl` writes, derives or inherits has
  its own fact. So the fact of a definition depends on no code that a caller
  passes, and a call is judged by the callee's fact alone.

  A storage of capacity zero allocates nothing, so the call that builds one,
  which an empty list literal makes, is no abort site.

  So `cost allocations == 0` stands for "returns" on a trait's method and on
  a function's type. Three obligations make that hold of code
  that could reach `intrinsic.crash`, which allocates nothing. A method
  whose trait states the clause for it, and a function that states
  it and is named as a value, are rejected where their `may_abort` holds.
  The method is one that an `impl` writes, or the body that the trait gives:
  that body is judged by the fact of the node it is proven as, which is the
  trait's method, or the method that an `impl` inherits where the body is
  proven for that `impl`. A
  lambda whose type states it is rejected where its body, or a lambda made
  in its body, holds an abort site or calls a function that may abort. So
  every function value of such a type was made from code that returns.

  `Query.note_withheld` records each call whose contract a specification
  did not learn, by the symbol of its function. An obligation keeps the
  callees among them that its pruned query declares, and a failed one names
  them, so the diagnostic says why a fact that the code seems to state is
  missing.
- **The semantics of a storage operation is a contract written in Truss.**
  `standard.intrinsic_contracts` declares a function with the name and the
  signature of the intrinsic and a `todo` body, as `standard.specification`
  declares `Sequence`. `Intrinsic.has_contract` lists these operations.
  `Callee.resolve_target` resolves a call of one to its declaration, so the
  rules of a call prove its `requires` and assume its `ensures` and its
  costs, and `Call_edges` gives the call an edge to the declaration. The
  contract is trusted: no proof compares it with the generated code. The
  declaration of an operation that may abort, which `Intrinsic.may_abort`
  lists, is an abort site. So its contract is no axiom and holds only of a
  call that returned, and it needs no `requires` that the capacity is
  within `core.maximum_length`.

  | Operations | Semantics |
  |---|---|
  | `storage_empty`, `storage_with_capacity`, `storage_set_capacity`, `storage_from_array`, `array_from_storage`, `storage_shorten`, `storage_push`, `storage_pop`, `storage_insert`, `storage_remove`, `storage_swap`, `find_byte` | A contract in `standard.intrinsic_contracts` |
  | `storage_length`, `storage_capacity`, `storage_model`, `array_model` | Terms of the logic, which the contracts are written in |
  | Scalar operations | Terms of the logic, in `Operations` |
  | Every other buffer operation, and the runtime operations | `Intrinsics` |
- **One module states the contract of a logic function as an axiom.**
  `Contract_axioms` builds the axiom for a call and for a function used as a
  value, with every premise its proof had: arguments in range that meet
  their invariants, the `requires`, and, for a callee in the recursion group
  of the definition being proven, arguments below the entry measure.
- **`Termination` holds the rules that show a body to end.** A recursion
  without `decreases` is checked by size-change termination. `Size_change`
  lists, for each call of a definition, the size-change graphs of the call:
  which arguments are a part of a parameter, or the parameter unchanged,
  read from the MIR by the projections that take a field or an element out
  of a place. A call that passes code to a generic function gets the graphs
  that parametricity gives: one for each way of choosing, for each
  parameter of the code, an argument of the generic function that holds the
  type parameter (resolving associated-type projections through concrete
  `impl`s, including `Derived_for_view` on inherited trait methods). The
  List calls stage stores the graphs with the call
  edges. The Group recursion stage, once for each group, decides the group
  with `Size_change.decide`: it closes the graphs of the members without
  `decreases` under composition, lists the calls on a cycle whose
  idempotent graph has no strict self-arc, builds the ranking below, and
  writes each member's part as its `termination`; a change to a member's
  graphs makes the group recompute, as a change to its call edges does.
  Each member's proof reports those calls where it reads them, under the
  condition of their path, and at the end of the proof the calls that it
  did not read. A
  recursion with `decreases` compares the measure of the call with the
  entry of the definition being proven. The axiom of a callee in the
  recursion group takes a comparison as a premise, the induction hypothesis,
  which must use one well-founded order that every call of the group
  decreases, since a call assumes its callee's contract as well: the measure
  where the functions state one, and otherwise the group's ranking. The
  Group recursion stage builds the ranking from the size-change graphs with
  `Size_change.decide`: a lexicographic tuple whose components are, for each
  member, the largest rank of a set of its parameters or a level, the form
  that Isabelle's size-change method certifies. Each component is chosen
  so that every remaining call decreases it weakly and some call strictly;
  the calls it decreases strictly are removed; a level orders the calls left
  once they form no cycle. A group for which this finds no ranking gets no
  hypothesis beyond its calls. It also holds the measure of a loop. It keeps
  the group's verdict in a lazy field of the environment, and the calls that
  the proof has read in private state of the query;
  `Termination.enter_definition` gives the first symbolic state the entry of
  the definition, `definition_entry`: its measures and the ranks of its
  parameters, which every later state carries.
- **`Cycles` reads the recursion group and the proof group, and rejects a
  proof that assumes a fact whose own proof assumes it back.** Every fact
  that a proof takes from another definition is an edge of the proof graph,
  which `Call_edges` lists: a callee's contract, a type's invariant, and
  the laws of an `impl`. An `impl` that satisfies a bound brings the impls
  behind every bound that it assumes in turn. One walk lists them for the
  code that a call passes and for the laws that a callee assumes,
  `Call_edges.list_satisfied_bounds`, so a new way for one `impl` to rely
  on another is written once, in `list_bounds_that_evidence_assumes`: the
  bounds of its generics, and the bounds that its trait declares on the
  associated types that it chooses. The walk resolves a pair of a type
  and a trait at most twice, once as a bound that the call names and once
  as a bound that an `impl` assumes, and it never enters the fields of a
  type that derives the trait. A derived method and a derived `impl` are nodes with edges of
  their own instead. The method calls the methods of its fields' impls.
  The `impl` assumes the laws of the `impl` for every field's type, since
  a derived `impl`'s laws have no proof of their own. A definition that
  assumes the laws of a derived `impl` assumes its fields' laws on that
  impl's behalf, so `Cycles` reports a cycle through it at that
  definition. `Laws` assumes no law of an `impl` in the proof
  group of the definition being proven, nor of an `impl` whose closure of
  bounds reaches one, except by the induction below. A law that a callee's proof assumes
  cannot be left out that way, so `Cycles.list_circular_proofs` reports it,
  and every definition runs that one check, whatever its kind.
- **The laws of an `impl` for a type that holds itself are an induction on
  size.** `Cycles.list_inductive_heads` names the types of the impls in the
  proof group whose types hold themselves, `Size_change.holds_itself` and
  `Size_change.classify_holding`, and every proof in the group carries them
  as `inductive_heads`. Its bound, `induction_bound` of the
  `definition_entry`, is the largest rank among its parameters, or the
  law's values, that hold one of those types. In such a proof `Laws` states
  the laws of an `impl` whose closure of bounds reaches the group for values
  of rank below the bound, and `Termination.find_law_induction_premise`
  adds a premise to the axiom of a callee: a member of the group takes
  values of rank at most the bound, and generic code whose bounds reach the
  group takes them below it. Each law is then a query of its own, since the
  bound differs between laws. A self-reference in a contract's axiom is the
  limited function, so a law is stated for smaller values once more with
  the group's functions limited, `Contract_axioms.run_limiting`, which the
  unfolding of a definition matches. A rank is never a trigger: it appears
  only in premises.
- **`Callbacks` holds the rules of a function value.** A function value has
  two terms in the logic: its application, where its type uses no capability
  and has no `mut` input, and the relation that holds of the arguments and
  the result of each of its calls, which `visit.ensures(...)` reads.
  `Callbacks` knows the contract of two function values: a named function,
  whose definition `Callee` resolves at the type arguments written, and a
  function-typed parameter. It keys each contract by the value's term, so
  the contract follows the value into a local and out of it, and nothing
  reads the form of the expression that an argument was written as. The
  contract of a parameter belongs to the symbolic state that binds the
  parameter, `symbolic_state.callbacks`: the first state of the definition
  being proven, and the state that `Contracts.make_entry_state` builds to
  read a clause of another definition, where the key is the argument. So a
  clause that applies its function parameter finds that parameter's
  `requires` wherever the clause is read: at a call, in a callee's axiom, in
  a relation. Every other function value promises nothing. Each use of a
  function value reads that contract in one function:

  | Use | Function | Rule |
  |---|---|---|
  | Named as a value | `read_named_function` | States its relation once per query, and its definition where the function does not abort |
  | Passed for a parameter | `check_passed` | The parameter's `requires` imply its `requires`, and its `ensures` imply the parameter's |
  | Called | `check_called`, `assume_returned` | The call proves its `requires` and assumes its `ensures` |
  | Read where no function type states a `requires` | `check_read`, `check_passed` | Its `requires` hold for every argument |

  The definition of a named function is its contract as an axiom, and the
  relation holds only of a call that returned. So a function that may abort
  has a relation and no definition: its application is a term that nothing
  specifies, as its call in a specification is. `Callee.may_abort` decides
  that for a call and for a function named as a value, and
  `State.known_function` carries the answer with the contract. A lambda
  follows the same rule. Its definition and the facts of its application
  are those of its body where the body returns, so where the body may abort
  `Lambdas.read_lambda` states only the relation of the body, which a call
  that returned makes hold. The body was checked for the arguments of the
  lambda's domain: valid inputs that meet the `requires` of the parameter
  that the lambda is passed for. The definition is a term, so it holds of
  every argument, and the fact that the application is a value of its
  result type is stated under the domain: `fn(x) { x - 1 }` passed for a
  parameter that requires `x > 0` is `-1` at zero, and is a `UInt64` above
  it.

  `Lambdas.make_passed_values` checks each argument of a call against its
  parameter's contract: it runs a lambda's body against the contract, which
  it reads through `Callbacks.read_requires` and `Callbacks.read_ensures`,
  and gives every other value to `check_passed`.
- **`Forks` holds the rules of a `concurrent` or `parallel` block, and a
  branch is read alone.** The
  branches run at the same time, so a fact that one learns is not a fact of
  another: a `return` in one branch can run before the guard of another.
  `Forks.read` reads each branch from the entry of the block under a
  supposition of its own, and the branch's obligations and early exits come
  from that read. It then reads the branches in sequence, without
  obligations, for the symbolic state at the end of the block, where every
  branch has run. `Reader` gives it the reading of each branch. At an early
  exit of one branch, every other branch has not started or has ended in one
  of its outcomes, so the symbolic state at the exit takes the values of the
  places that the branch mutates, and the cost that it spent, from a
  disjunction over those outcomes.
- **One function builds the symbolic state in which a callee's clause is
  read.** `Contracts.make_entry_state` binds a clause's parameters to the
  arguments, and `Contracts.make_exit_state` to the values at return, with
  the entry values as `old`. A call, a callback, a contract axiom and the
  clauses a method takes from its trait all read through them.
- **A function takes the least context that it reads, and its type says
  which.**

  | Parameter | Holds | Taken by a function that |
  |---|---|---|
  | None | | Builds a term or reads a type, such as `Encoding.sort_of` |
  | `State.environment` | The definition being proven and the database it is proven against: the lookups, the node, the condition and its bounds, the measures, the obligation policy, and the reader of a formula and of a body. It does not change during a proof | Reads the program away from a point of it, such as `Callee.may_abort` or `Cycles.is_in_proof_cycle` |
  | `State.symbolic_state` | The state of the symbolic execution at a point of the program: the environment, the bindings, the path condition, the symbols of the definition's parameters at entry, and the query that its facts and obligations are added to | Reads the program at a point, adds a fact there or makes an obligation there, such as `Encoding.substitute_type`, `Facts.assume` or `Obligations.oblige` |
  | `Query.t` | The query under construction, the holes of the proof, and the private state of each module | Declares a symbol or states a fact where no symbolic state is at hand, such as `Contract_axioms.declare_function` |

  A function that reads the environment and writes the query, and reads no
  path, takes the two: `Conditions.decide`, `Models.rank`.
  `State.symbolic_state` is a `private` record, so no module outside `State`
  constructs or updates one directly. `State.make_empty_state` gives a
  symbolic state its environment and its query, and every other state is
  derived through `State`'s transitions (`State.make_clause_state`,
  `State.enter_top_level`, `State.enter_body`, `State.under_binder`,
  `State.restrict`, `State.run_as_specification`, `State.join_state`).

- **A formula enters a query in one of three ways.** A fact that is true
  on one path and stated for every path makes the query prove false
  claims on the other paths, so the function that takes a plain fact is the
  one that guards it.

  | Function | States | Under |
  |---|---|---|
  | `Facts.assume` | What reading a path showed: a branch taken, a call that returned, an obligation just made | The path condition of its symbolic state |
  | `Facts.define` | That a term equals a value | Nothing. A term has one definition: a second with another value is a compiler bug |
  | `Facts.add_theorem` | A formula that holds on every path, with the reason in `~because` | Nothing |

  | `Query.reason` | The formula holds because |
  |---|---|
  | `Defines term` | It is the one definition of a symbol at every argument |
  | `Specifies term` | It constrains a term or a symbol that has no definition: the range of a new symbol, a bound on a cost |
  | `Lemma` | It is a theorem of arithmetic, of the values of a type, or of a model function |
  | `Proven_by path` | The proof of that definition establishes it for every argument: a contract, a law, the sign of a type's potential |
  | `Hypothesis` | The definition being proven assumes it and each of its uses discharges it: a law of one of its bounds |
  | `Generalizes_an_execution` | It is the facts of a supposed run, each under the premises of that run |

  A definition is all that is true of its term. `Query.add_theorem` does
  not add a `Specifies` fact of a term that has a definition, and a
  definition of a term after a fact about it was stated is a compiler bug:
  the two could contradict each other, and every obligation that reaches
  the term would then prove.
- **Each rule of the prover has one owner module, and each record of its
  private state one owner.** `Reader`, `Calls`, `Loops` and `Lambdas`
  execute the MIR and call an owner at each statement, so a new rule edits
  its owner. `State` has no mutable field. An owner's private state is a
  type that the owner's module defines and does not export. The module makes
  a key for the type with `Private_state.make_key` and reads the private
  state with `Query.read_private_state`, which makes it on the first read.
  No other module can name the type, so none reads or writes the private
  state. A memo table of a function of the environment is kept the same way
  in the environment's `memos`: the visible types of `Encoding`, the callees
  of `Contracts`, the type declarations of `Validity`.

  A run of a body returns its result and sets no mutable state.
  `Reader.read_body` returns the returns and the lent parts of the body, and
  a changed part carries the description of its root that a diagnostic
  shows.

  Inside a body, a path that leaves the code being read is an `exit`: a
  return, a `break`, a `continue`, an early exit of an iteration or of a
  branch, a lent part. A jump leaves its exit with `leave`, and a
  construct reads the code inside it with `collect_exits`, which gives it
  the exits of that code as a list. The construct takes its own and passes
  the rest on: a loop takes the breaks and the ends of its iterations
  (`read_iteration`), a fork the exits of its branches, and a `provide`
  block refreshes each exit that passes through it. An exit that reaches
  the end of the body and is not a return or a lent part is a compiler bug.
  `read_statement` gives each construct to a function of its own.

  | Module | Holds |
  |---|---|
  | `Query` | The query under construction |
  | `Facts` | The facts of a symbolic state, the source of a clause, and the constructs that the prover cannot read |
  | `Encoding` | A type in the logic: its sort, its range, its constructors and fields, and the types of a symbolic state's locals |
  | `Obligations` | The obligations of a run, and which of them it makes |
  | `Kernel` | Conditional branching, path joins, havoc of modified parts, and preserved type invariants |
  | `Forks` | Execution of `concurrent` and `parallel` blocks, and sibling outcomes on early exit |
  | `Cycles` | The recursion group and the proof group |
  | `Termination` | Size-change termination of a recursion group, measures, and the comparison of a recursive call with a measure |
  | `Contract_axioms` | The contract of a logic function as an axiom |
  | `Validity` | The validity predicate of a type, and each check of an invariant |
  | `Callee` | The callee of a call: the definition that it runs, its contract, its substitutions and the key of its logic symbol |
  | `Callbacks` | A function value: its terms, its contract, and each use of it |
  | `Lending` | The contract of a lending method: where each clause holds, and the part as the caller left it |
  | `Laws` | The laws of a trait |

- **What holds for the length of a nested read is a field of the symbolic
  state that the read receives.** A reader that needs such a fact takes it
  from its state, and the state that the caller keeps never had it, so
  nothing is set and restored and a reader cannot see the setting of another
  read.

  | Field of `State.symbolic_state` | Holds while |
  |---|---|
  | `is_ghost` | A specification, a proof block or an evaluated assertion is read |
  | `available` | The capabilities the code being read may use |
  | `terminates` | The code being read must terminate: the definition's own flag, or a lambda's inside its body |
  | `obligation_condition` | A clause that holds under a condition is read, so that an obligation made while reading it is one of that condition |
  | `callees_whose_requires_are_read` | The `requires` of a callee are read, so that a call to the same callee inside them reads none |
  | `instantiating` | The contract of a callee is read at an instantiation, so that a nested reading at a larger instantiation stops |
  | `provided` | The body of a `provide` block is read |
  | `is_reading_callback` | An operand is read as a function to call or to pass, where a function parameter does not escape |
  | `validating` | The invariant of a type is read, so that a value of the same type inside it is not unfolded again |
  | `callbacks` | The parameters of a definition or of a clause are bound |
  | `spent`, `conditional_counters` | A body is read: the counters being counted are the keys of `spent`, so a symbolic state says what it counts. `Counters.count` starts them for a definition and for a lambda, and `State.stop_counting` gives a specification a state that counts nothing |

  A nested read that returns a symbolic state to its caller restores the
  fields it set through `State`: `State.run_as_specification` restores the
  counters, capabilities, ghost flag, and `is_reading_callback` of the
  enclosing state, so a state that counts nothing cannot go on to execute
  code. `State.run_providing`, `State.run_reading_callback`, and
  `State.run_without_obligations` restore their respective fields the same
  way.

- **`Query` holds the query under construction.** Its declarations, facts,
  fresh names, scopes and posed obligations are fields of an abstract type,
  `Query.t`, so no other module writes them: a module marks the query with
  `Query.mark` and reads the facts added since, and a module that
  reads code under a binder takes the facts of that scope from
  `Query.run_in_scope`.
- **The reader skips a branch that its path condition rules out.**
  `State.restrict` adds a test to the path condition with
  `Logic.conjoin_condition`, which gives `false` when the test and the
  condition together include a conjunct and its negation, and the condition
  itself when it already includes every conjunct of the test.
  `Kernel.branch` reads neither side whose condition is `false`, and
  `Kernel.when_` makes no update under it, so no `if` branch, arm of a
  `match`, guard or right operand of a connective entered under `false` is
  read, and a `match` stops at an arm after which no arm can be taken. A
  postcondition that is a `match`, read again at each return, so reads only
  the arm that the return's path takes. Without this, each return of a
  function whose postcondition is a `match` of n arms read all n arms, and
  the facts of the arms that the path rules out entered every later query.
- **`Logic.prune` drops a fact that is vacuous under the goal.** A
  definition is read into one `Query.t`, and `Query.make_obligation` passes
  every fact read so far to `Logic.prune`. A fact whose premises, together
  with the premises of the goal, include a conjunct and its negation holds
  in every model of the negated goal, so `Logic.prune` drops it, then keeps
  each remaining fact that names a symbol the goal reaches. A `match`
  enters each arm under the negation of every earlier arm's test, so the
  query of one arm holds no fact of another. Without this, the query of
  the last of n arms holds the facts of all n, and the queries of a
  `match` grow with the square of its arms.
- **A term is built without the query.** The sort of a type is
  `Encoding.sort_of`, a function of the type. A symbol whose structure
  fixes its signature, such as `Capacity` of a type or `Apply` of a list of
  sorts, has it in `Signatures.find_signature`, and no reader declares it.
  `Logic.prune` reads such a symbol as declared, and `Logic.declare_derived`
  completes the pruned query of an obligation: a declaration for each such
  symbol that a fact or the goal names, and a datatype, with the
  constructors that `Encoding.list_constructors` gives, for each sort that
  a declaration, a bound variable, a constructor or a field names. It
  rejects a written declaration of a derived symbol, so each symbol has one
  source of its signature. A symbol that names a definition or a fresh
  value is declared by the module that makes it, except the length and the
  sum of a sequence, which the prover itself builds: `Signatures` gives
  their signatures, and `Contract_axioms.declare_function` checks a call of
  them against it. The axioms of a derived symbol that are a function of
  the symbol are in `Signatures.list_axioms`: `Logic.prune` adds them for
  each derived symbol that the query names, so an axiom is in a query
  exactly where its symbol is.
- **`Validity` decides each check of an invariant.** Every moment that
  obliges one calls `Validity.check_valid`, which first asks its record of
  the values already shown valid, so a value is proven once. A write
  through a passed place returns the end of the write, and the call ends it
  after its postconditions, where an element whose field was mutated is
  checked.
- **The validity of a type is a predicate.** `Validity` states
  `Logic.Symbol.Valid` of a type once in a query, with three kinds of
  axiom: the type's invariants and the facts that reading them assumes,
  triggered by the predicate; the predicate of each field whose type has
  one, triggered by the predicate and the field's selector; and, for each
  constructor, the predicate of a value built with it as its invariants,
  the ranges of its scalar fields and the predicate of its other fields.
  Assuming a value valid states the predicate. Checking a value obliges its
  invariants and the predicate of each part whose type has invariants. Both
  unfold a value built in place, a constructor application or an `ite` of
  such values, into its invariants and the validity of its parts, so the
  solver needs no constructor axiom for a value that the proof itself
  built. A loop preserves the validity of each value it changes whose type
  has invariants; it decides that from the type, since the validity of a
  value built in place may unfold to `true`. A type whose validity is only
  the ranges of its fields has no predicate: its validity is those ranges,
  written where a premise asks for them, and nothing where a value is
  assumed valid. A type that holds itself, as a tree does, has the
  predicate even without invariants, since its constructor axioms state the
  ranges of every part. A valid tree has valid children, which an
  induction over the tree's size needs: for a recursive part whose type
  reaches back to the enclosing type, the selector axiom states
  the part's predicate, triggered by that predicate alone, as Dafny's `$Is`
  axiom of a datatype's field is, and the constructor axiom implies it.
  The constructor axiom of such a constructor is an implication, not an
  equation: the converse made the solver case split at every node it met.
  It cannot be `true` for the part, which with the selector axiom would make
  a node of an invalid child both valid and invalid. The selector axiom
  fires only where a proof asks whether a part is valid; triggered by the
  tree's predicate and the selector, it fired at every child of every valid
  tree and pushed proofs of `standard/map/tree.truss` past the step limit.
- **A call's callee is resolved once.** `Callee.resolve` turns the target
  that the MIR writes into the definition that runs, its contract, the
  substitution of each of its clauses, and the type arguments that key its
  logic symbol: a trait's own arguments, the type of `self`, and the
  method's. The reader resolves it before it reads the arguments, and the
  contract call, the callback rules, the costs and the cursor loop all
  read that value. A capability's method
  is a definition like any other, so a callback that it takes has its
  contract.
- **`Lending` decides where each clause of a lending method holds.**
  `Lending.holds_where_lent` separates the clauses on the lent part from
  the clauses that hold when the lend ends, and the method's proof and
  every caller read a clause at the moment that it names. The type of the
  lent part is a field of the symbolic state, `lent_part_type`.
  `Lending.lend_part` returns each part that a method's proof lends,
  `Reader.read_body` returns them with the body's returns, and `Translate`
  checks the method's own clauses and its trait's at each lent part and at
  each exit. `Calls.call_contract` gives a `mut` lend two moments: it
  assumes the clauses on the lent part where the method lends, and returns
  the end of the lend, which takes the part as the caller left it, checks
  its invariant, and assumes the other clauses. `visited` and
  `final(result)` are separate MIR nodes, and each reads its own field of
  the symbolic state.
- **An obligation carries its refutation.** `Obligation.refutation` is the
  negated goal under the obligation's path condition, and no refutation
  for a goal of `false`, which only an unreachable path proves. `Prover`
  asks it of every obligation that the solver did not prove, whether Z3
  answered `sat` or `unknown`: a false goal needs a model of the facts,
  and Z3 builds none once a fact is quantified, as a callee's contract
  axiom is. A proven refutation is the verdict `Refuted`. The request is
  one run of Z3 with a tenth of the step limit: a refutation that fails
  makes Z3 search for a model until its steps run out, so its limit is a
  cost of every obligation that stays undecided.
- **The solver keeps Z3 running.** `Solver` starts one `z3 -in` process for
  each domain that solves, gives each query to an idle process, and sends
  `(reset)` after the answer, so a query costs no launch. A process that was
  reset answers as a new process does, in the same number of steps. Z3
  linked into the compiler does not: its contexts share state within one
  process, so a query solved beside another takes a different number of
  steps, and the step limit then decides differently from one run to the
  next.
- **Each query is asked once.** An answer of `unknown` is the verdict. A
  proof that needs more steps than the limit fails, and a `proof` block
  gives the solver the terms it needs, so the proof does not pass by a
  second strategy that an unrelated edit can defeat.
- **Z3 keeps its automatic configuration.** With `auto_config` on, Z3
  picks its strategy from the static features of a query. For a query with
  quantifiers it applies the settings that it tunes for AUFLIA benchmarks:
  the macro finder rewrites a definitional axiom into a macro and drops the
  axiom's trigger, phase selection assigns every literal false first, and
  the eager instantiation threshold falls from 7 to 2 when one quantifier
  has no trigger. A proof near the step limit can then fail after an edit
  that adds an unrelated fact. Turning `auto_config` off, alone or with
  `smt.case_split` 3 as Dafny and Viper run Z3, fails as many standard
  library proofs as it repairs, and loses the setup that Z3 chooses for
  bit-vector and floating-point queries.
- **Division rounds toward zero through Z3's `div`.** `a / b` is `div(a, b)`
  when `a` is not negative and `-div(-a, b)` when it is. The case split is
  on the dividend alone: Z3's `div` rounds a dividend that is not negative
  toward zero whatever the divisor's sign. A type without negative values
  needs no split. `a % b` is `a - b * (a / b)`: from a remainder written as
  Z3's `mod`, Z3 proves less in the same number of steps than from the
  product written out.

### Documents

Each document has one job, and a fact is stated in one of them:

- **[SPECIFICATION.md](SPECIFICATION.md) defines Truss,** its grammar and
  the rules of the language, **and [DESIGN.md](DESIGN.md) says why.** They
  describe the language, whether or not stage0 builds all of it yet.
- **This document holds the rules for working on stage0 and stage1.**

Stage0 and the standard library have no documents of their own. Stage0's
code and interfaces describe it, and the standard library's signatures and
contracts describe it.

A design document describes the design as it is. How it got there belongs in
version control, in commit messages and pull request descriptions. A
document has no sections that list changes, an earlier version's behavior,
or the review that settled a question; when the design changes, the document is
rewritten to describe the new design.

A document records no measurement. A time or a size is true of one commit,
and a document that states one gives every later change something to measure
again. A measurement belongs in the commit message or the pull request
it explains.

### Comments

Code has no comments. Nothing checks a comment against the code it
describes, so the comment drifts. A reason, an invariant, or a trap is
stated instead by a name, by code that cannot be gotten wrong, or by a test
named after the failure it prevents. A rule of the language belongs in
[SPECIFICATION.md](SPECIFICATION.md). CI rejects a comment in any tracked
file with `stage0/tools/comments`. The tool also rejects a file type that it
has no comment syntax for, so a new type of file cannot add comments
unchecked.

### Module names

Code names each module by its path, such as `Resolve.Namespace` or
`Emit_c.Ir_builder`, so a reader finds a definition without searching for the
module a short name stands for. Code has no `open`: a name from another
module is qualified, as in `Encoding.find_visible_type`, and no `open` can
shadow a name in scope. Code has no module alias either. Many modules share a name,
such as `Interface.Lookups` and `Infer.Lookups`, so an alias's short name
does not say which module it is. A library's main module exposes a
submodule with `module Namespace = Namespace`; that line is the library's
interface, not an alias.

An expression may open a module for its infix operators: `Logic`, or
Cmdliner's `Arg` or `Term`, as in `Logic.(a &&& b)`. Warnings 44 and 45
reject such an open when it shadows a name in scope. CI rejects every other
open, and every alias, with `stage0/tools/qualified_names`.

### Testing

Every stage of stage0 is tested the same way:

- **A test states its claim.** Each test gives a small input and asserts
  exact facts about the result: the tokens, or a diagnostic's code and
  position. Its name names the behavior it
  covers.
- **Tests are fast and deterministic.** No randomness, no large inputs, and
  no test cases generated by combining options, so the suite can run on
  every change. A test that takes over half a second is a defect: the
  harness prints each one with its time.
- **No golden files.** A golden file compares a whole dump of output, so it
  breaks when anything in the dump changes, whether or not the behavior it
  meant to check did, and it never says which fact mattered.
- **Fuzzing and benchmarks are tools, not tests.** They live in
  `stage0/tools/` and are run by hand. Each problem a fuzzer finds becomes a
  focused test of its own.
- **Tests share one checked standard library.** A test that needs the
  standard library creates its database over the standard library's package
  database, a SQLite file in the user's cache that every test's database
  attaches read-only. A test must not give a new database the library's
  sources: that parses and checks the whole library again, so every such
  test gets slower each time the library grows. A test whose probe module
  must be in the standard package, such as one that calls an intrinsic,
  extends a copy of that package database with
  `Database.For_testing.extend_package`, which checks only the files that
  it adds. Only `standard_library_tests` walks the whole library: for each
  module, one test checks and proves it, and one checks the invariants of
  its core forms and its MIR.
- **A test of the standard library is in the module it tests.** It goes in
  a file of the module's directory whose name ends in `.tests.truss`, such
  as `standard/http/hpack/hpack.tests.truss`. A test file is a file of its
  module, so its tests can call the module's private definitions, and the
  module need not export a definition only for its tests. The
  `standard_library` library embeds only the source files in `truss`, so a
  user's first check of the library checks no test. The `standard_tests`
  library embeds the test files for `module_tests`. `standard_library_tests`
  fails when a source file declares a test, because that test would ship in
  `truss` and never run. The test files of a module share its namespace, so
  a helper that several of them call is defined once, in the test file
  named after the module, such as `exchange` in
  `standard/http/http.tests.truss`.
- **A test whose only claim is that it passes is written in Truss.** It is
  in a test file of the standard library, or in a module of tests under
  `stage0/test/codegen/modules/`, which `module_tests` loads as the package
  `example`. The directories there, such as `modules/feature/` and
  `modules/owning/`, test the code generated for a construct.
  `module_tests` divides the modules by name into the shares that
  `TRUSS_TEST_SHARE` names, so the test files of one module are in one
  share. It adds the test files and the modules of its share to a copy of
  the standard package's database, builds their tests into one program,
  and runs it. The `runtest` alias runs two shares in parallel. A new test
  therefore adds its code to one build and starts no build of its own. A
  test of a panic goes in the module `library.panics`, which is
  `modules/library/panics.truss`: each of its tests must panic with a
  message that contains the test's name. A Truss test cannot expect a
  panic, so these tests stay out of the standard library. A test written
  in OCaml that compiles a program of its own is for what a passing test
  cannot show: a diagnostic, the generated code, a reported source
  location, or a whole program's output.
- **A test's Truss source is a fixture file, not an OCaml string.** The
  text a test checks lives in `fixtures/<suite>/<name>.truss` beside the
  suite, where it can be read, edited, and renamed as Truss.
  `embed_fixtures` compiles each directory of fixtures into the module
  `Fixtures`, so the test names one as
  `Fixtures.Prover.addition_that_can_overflow`, and a fixture that is
  missing fails to compile. Text that is not a whole module stays in OCaml:
  a template with a hole that the test fills, a line given to the lexer or
  the parser, and a snippet of one or two lines.
- **Checks against the documents are tests,** as long as each one states a
  single property, such as "SPECIFICATION.md's keyword list matches the lexer's".
  Each example in the documents is tested once by each suite that can:
  `parser_documents_tests` parses it and checks the grammar accepts it,
  `documents_tests` checks and proves it, and `program_tests` runs its
  tests when it has some.
- **One test can be run alone.** With `TRUSS_TEST` set, a test executable
  runs only the tests whose names contain it, for working on one:
  `TRUSS_TEST=standard.text _build/default/stage0/test/standard_library_tests.exe`.
  A test must not depend on what an earlier test did, since `TRUSS_TEST`
  and `TRUSS_TEST_SHARE` run it without the tests before it. The harness
  restores the environment after each test, so a test sets or unsets the
  variables it needs and does not restore them itself.
- **A test keeps its share.** `TRUSS_TEST_SHARE=index/count` runs the tests
  whose names hash to `index`, so adding or removing a test moves no other
  test to another share. The proofs of the standard library are the
  exception, below.
- **The standard library's proofs are placed in shares by their cost.**
  Proving a module takes from a tenth of a second to a minute, so hashing
  left one of CI's sixteen shares two minutes of proofs and another five
  seconds, and the slowest share is the critical path of the `proofs` job.
  `standard_library_tests` gives `Harness.plan_shares` the seconds that each
  module's proof took in CI, from `standard_library_seconds.tsv`, and the
  harness places the modules longest first, each in the share with the
  fewest seconds so far, so a module that takes longer than the average
  share has a share to itself. A module that the table lacks counts as the
  median. `.github/scripts/standard_library_seconds.py` rewrites the table
  from the latest CI run that passed on `main`; run it when a module's
  proof gets much slower or faster, or after modules are added.

## Notes for stage1

stage1 follows the structure of the program rather than the units of
stage0's database.

### Syntax tree

- **A container holds its methods.** `Trait`, `Impl` and `Capability`
  keep their methods in `methods: List[Definition]`, and the parser parses
  each method where it appears.
- **A definition numbers its own nodes.** A method's node ids index the
  method's span table, not its container's. A walk over a definition's
  nodes therefore never descends into `methods`; each method is walked as a
  definition of its own.
- **A definition carries what later stages read about its syntax.**
  `Definition.spans` gives each node's span in the file,
  `Definition.broken_parts` lists the parts that hold a syntax error, and
  `Definition.resolved_names` maps a name in derived code to the item it
  names, so the name resolves to that item whatever the file imports.

### Progress

- **A pass reports its progress to a callback that the driver passes.**
  The callback uses the driver's capabilities through `uses generic
  Granted`, so a package needs no grant of `Console` to report.
- **The driver's status line redraws at each hundredth of a pass's
  units.** A lambda cannot mutate a variable that it captures, so the
  callback keeps no record of what it drew. It draws when the count of
  units done is a multiple of a hundredth of the total.

### Declarations

- **`names.Program` holds every declared definition.** Declaration gives
  each definition, each method included, a dense `names.DefinitionId` in
  source order: a file's definitions in their order, a container before its
  methods, and the impls of a `derives` clause after the file's written
  definitions. Its `names.Declaration` records the definition's item path,
  kind, visibility, file, container, and methods, and whether it is a
  duplicate or derived.
- **A stage keys its result for a definition by the definition's
  `DefinitionId`.** No stage copies a definition's syntax:
  `Program.read_definition` lends it from its file's tree.
- **A node's location is its definition and its node id.** `Program.locate`
  gives the node's span in its file. A value that refers to a node of
  another definition, such as `catalog_front.Node.InDefinition` or the
  prover's `Quoted`, carries that definition's `DefinitionId`.
