# Instructions for agents

## Writing

These rules apply to everything written in this repository: identifiers,
error messages, documents, commit messages, and pull request descriptions.

Do not write comments, in code or in any other tracked file. Nothing
checks a comment against the code, so a comment goes stale. State a
reason, an invariant, or a pitfall in a name, in code that cannot be
misused, or in a test named after the failure it prevents.

The reader is a compiler engineer, human or agent. Write what you would say
to one aloud. Clear writing here means precise terms and direct sentences.
It does not mean everyday vocabulary.

1. **Use the standard term.** If compilers, type systems, or programming
   languages have a name for a thing, use the name. Do not describe the
   thing instead. A reader can look up a term. A description has to be
   decoded every time it appears.

   | Do not write | Write |
   |---|---|
   | what a match matches | the scrutinee |
   | what a call calls | the callee |
   | the function the lambda is written in | the enclosing function |
   | the view leaves the function | the view escapes |
   | what ends with the function | a value whose lifetime ends at return |
   | the two may be the same elements | the two may alias |
   | show them apart | prove them disjoint |
   | two tasks wait for each other's turn | deadlock |
   | given a value again | reinitialized |
   | worked out from | derived from, inferred from |
   | whatever its type parameters stand for | for every instantiation |
   | code that does not run | unreachable code |
   | what the loop has spent so far | the loop's cost so far |
   | what the callee promises | the callee's postcondition |
   | what they read, what the change reaches | their dependencies, the change's dependents |
   | what the method borrows | the borrowed place |
   | what the code means | the code's semantics |

   "What the X does" in place of a noun is the commonest form of this
   failure. When a sentence needs one, find the term it stands for.

2. **Keep Strat's own terms.** `view`, `own`, `mut`, `uses`,
   `provide`, capability, and cursor mean what GUIDE.md
   defines. Do not coin more terms. If a new concept needs a name,
   define the name once, where the concept is introduced.

3. **Name the failure that a rule prevents.** Write "this prevents a use
   after free", "a data race", "a deadlock", or "a dangling view". Do not
   only restate the rule in the checker's terms.

4. **State the change with its verb.** A commit title and the first
   sentence of a pull request start with Fix, Add, Remove, Rename, Reject,
   Allow, Move, or Split, followed by the thing changed under its real name.
   - Write "Reject match guards that mutate the scrutinee", not "Lend what
     a match matches while a guard is evaluated".
   - Write "Renamed `a` to `b`", not "`a` is `b`".

5. **Put one idea in a sentence, subject first.** If a sentence has two
   "what …" or "that …" clauses, find the term that replaces one of them.
   Give every pronoun an antecedent in the same sentence or the one before.

6. **Use a table for a mapping.** Renames, before-and-after behavior, and
   comparisons of options are tables. A heading is a label, such as
   "Renamed diagnostic codes", not a sentence.

7. **Name an identifier after what it is.** Prefer the standard noun:
   `scrutinee`, `callee`, `enclosing_loops`, `scope_end`, `may_alias`.
   A diagnostic code names the error: `ownership.data_race`, not
   `ownership.parallel_conflict`. A boolean reads as a predicate:
   `is_zero_size`, `has_break`, `may_fork`, not `zero_size` or `at_once`.

   Do not use a placeholder name. A placeholder says that a value was
   produced, not what the value is, so it fits every binding and spreads
   from one function to the next. These are placeholders:

   | Placeholder | Name the value instead |
   |---|---|
   | `found` | `place`, `matches`, `index`, `has_break` |
   | `made` | `fresh`, `outlined`, `call` |
   | `taken` | `arguments`, `arity`, `consumed` |
   | `kept` | `retained`, `prefix_length` |
   | `given` | `supplied_options`, `call_facts` |
   | `within` | `with_scope`, `is_inside`, `in_range`, `parent` |
   | `around`, `turns`, `go`, `aux` | the noun or verb for what it is, such as `scope_depth` or `scan` |

   A word on this list is fine as part of a longer name that says what the
   value is, such as `found_type` against `expected_type`.

   Do not use a letter where the value has a name: write `builder`, not
   `b`; `cache`, not `t`. A letter in place of a name says nothing about
   the value, and the next author copies it.

   A letter is the right name where it is the convention, and a longer
   name would read worse:

   | Use | Example |
   |---|---|
   | Mathematics: coordinates, real arguments, counts in a formula | `x`, `y`, `n` |
   | An index in a quantifier or a short loop | `forall i in 0..n`, `i < j` |
   | A name a published specification gives, so the code reads against it | SHA-2's `a` to `h` |
   | A test's program, where the name stands for nothing | `fn f(x: Int64)` |

   Rename for the reader, not for the rule: a new name must say more than
   the letter did.

8. **Do not copy the style of existing text.** Much of this repository
   describes around standard terms in everyday words. Fix that text; do not
   match it. When you edit a file, fix the vague names and roundabout
   sentences in the part you touch.

Before you commit, reread what you wrote against rules 1 to 7.

## The compiler

The compiler is written in Strat, in `strat/`, and compiles
itself. `install.sh` installs its latest release, and
[README.md](README.md) says how the release builds the compiler of a
checkout.

## Writing tests

These rules hold for the tests of the compiler, the standard library, and
the tools.

- **A test states one claim.** It gives a small input and asserts exact
  facts about the result, such as the tokens or a diagnostic's code and
  position. Its name names the behavior it covers.
- **A test is fast and deterministic.** It uses no randomness, no large
  input, and no cases generated by combining options, so every suite can
  run on every change. 
- **A test compares no golden file.** A golden file holds a whole dump of
  output, so its test fails when any part of the dump changes and never
  says which fact it meant to check.
- **Fuzzers and benchmarks are tools, not tests.** They go in
  `tools/`, and they run by hand. Each problem that a fuzzer finds
  becomes a focused test.
- **A test of a Strat module is in the module.** It goes in a file of the
  module's directory whose name ends in `.tests.strat`, such as
  `standard/http/hpack/hpack.tests.strat` or
  `strat/lexer/lexer.tests.strat`. A test file is a file of its
  module, so its tests can call the module's private definitions, and the
  module exports no definition only for its tests.
- **A test file shares its module's namespace.** A helper's name must not
  repeat a definition of the module: the parser defines `parse_body`, so
  the parser's tests parse statements with `parse_in_function`. A helper
  that several test files call is defined once, in the test file named
  after the module, such as `exchange` in `standard/http/http.tests.strat`.
- **`strat test` caches a deterministic test.** A test that declares at
  most `Panic` and `RunForever` keeps its result until the code it reaches
  changes. A test that declares any other capability runs every time.

### Tests of the compiler

- **The source under test is a string literal in the test.** A raw string
  holds source of several lines.
- **A test names a diagnostic by its `diagnostic.Code`,** such as
  `diagnostic.LexerCode.Semicolon`, so a test of a renamed or removed code
  fails to compile instead of failing when it runs.
- **A check crashes with the expected and the actual value.** A failed
  `assert` reports only its line. `support.testing` holds the checks that
  every stage's tests share: `expect_strings`, `expect_codes`, and
  `expect_diagnostic`, which checks a diagnostic's code, its message, and
  the occurrence of the source text where it starts. A test that calls
  them declares `uses Panic`.
- **A test does not widen its package's grants.** A grant in `strat.toml`
  covers the package's code as well as its tests, so a grant added for a
  test lets the package's code use the capability unchecked. A test that
  needs an operation it cannot prove safe, such as an index it cannot
  prove in bounds, checks the condition itself and crashes, as
  `testing.element` does.
- **A test of a whole program is in the `probes` package.** It builds the
  probe's packages in memory, runs the pipeline on them, and selects the
  diagnostics of the passes under test: `inference_passes` in
  `inference.tests.strat` selects resolution, imports, interfaces, and
  inference. These tests load the standard library from disk, which needs
  `FileRead` and `Environment` granted to `packages`, and `probes` keeps
  that grant out of every other package.
- **A probe adds no file to the `standard` package.** A probe is a
  program in a package of its own that depends on the prebuilt standard
  library. A rule that only code in `standard` can reach, such as the
  obligation of a call of an intrinsic, is a unit test of the pass that
  enforces it, as in `strat/prover/lowering/intrinsics.tests.strat`. A file
  added to `standard` makes the whole library the checked package, so the
  probe declares the library and loads its MIR and prover trees again.
- **A probe runs the pipeline once for each source.** Every run parses
  and declares the standard library again (reusing its resolutions,
  interfaces, and MIR from the shared probe database). A test that
  asserts several facts about one source checks the source once with
  `check_probe_text` and reads each fact from that frontend, as
  `expect_checked_type` does. It does not bind a copy of the source for
  each helper call.
- **A test of a stored result is a database test of `pipeline`.** Each
  probe clears its worker's local workspace in the shared database before
  checking, so a probe cannot compare two runs. A test of a result that is
  computed again after an edit is in the database tests of `pipeline`,
  such as `codegen_database.tests.strat`.
- **A check of a package checks its dependencies' test files.**
  `strat check -C strat/driver` checks the tests of every
  package that the driver reaches, but not those of `probes`, which no
  package depends on.
- **A fix of a known regression adds its test.** `strat/REGRESSIONS.md`
  lists the claims of the retired OCaml compiler's tests that the compiler
  does not meet. A fix adds a test of the claim and removes its entry.
- **A test of a span checks the compiler's representation.** The compiler
  records a node's span as its offset in the file and a syntax error as a
  broken part of its definition. The parser's tests of relative spans
  therefore check offsets in the file, and its tests of error spans check
  broken parts.

## Running tests

CI is the full gate. It builds the compiler of the pull request merged
with `main` from the latest release. With that compiler it proves the
standard library and the compiler, and runs the tests of the standard
library, the compiler, the probes, and the tools. It checks, proves, and
tests each `strat` block of the Markdown documents at the root of the
repository as a package of its own. Do not repeat it on the development
machine, which every session shares.

Before you push, run only these, with the installed release of `strat`:

1. For a change under `standard/`, `strat test --standard --skip-proofs`
   with the directories of the modules that the change edits:
   `strat test --standard --skip-proofs standard/json` for a change in
   `standard/json`. It checks the standard library and runs the tests of
   those modules. The compiler proves the standard library only as a
   whole, so CI proves it.
2. For a change under `strat/`, `strat test` of each package
   that the change edits, other than `probes`:
   `strat test -C strat/lexer` for a change in the lexer.
   `strat test` checks and proves the package, then builds and runs its
   tests.
3. For a change to a tool, `strat test` of the tool:
   `strat test -C tools/strat-lint` for a change in `tools/strat-lint`.
4. For a change to a `strat` block of a document, from the root of the
   repository, `strat run -C tools/strat-doctest -- *.md` and then
   `strat test -C _build/doctest`. The first writes each block as the
   `main.strat` of a package named after its document and the line of its
   opening fence. A diagnostic at line N of `guide_line_129/main.strat` is
   at line 129 + N of GUIDE.md.

If the change needs a feature that the release lacks, build the compiler
as [README.md](README.md) describes and run its tests with that compiler.

Then push. If CI reports a failure, fix it and push again.

- Do not run the proofs of the whole standard library.
- A change to documents that edits no `strat` block needs no local check.
- Each `strat` block must check, prove, and pass its tests as a package by
  itself. Show part of a program, or code that the compiler rejects, in a
  `text` block.
- Do not run the tests of `strat/probes` unless the user asks
  for them, even for a change that edits them. At present they take too
  long to run on the development machine.
- CI runs on Linux only. Run a changed sequence of system calls in a loop
  on the development machine as well.

## Building on macOS

On macOS, `/usr/bin/clang` is a shim that runs `xcrun` to find Xcode's
compiler every time it starts, and a build starts one compiler for each unit
that it compiles. Point `STRAT_CC` at Xcode's compiler, and pass the SDK that
`xcrun` would have chosen:

```sh
export STRAT_CC="$(xcrun --find clang)"
export STRAT_CFLAGS="-isysroot $(xcrun --show-sdk-path)"
```

Both variables are part of the fingerprint that names a compiled object, so
changing them never reuses a stale object. Do not set the SDK through
`SDKROOT`: the fingerprint leaves it out, so an object compiled against
another SDK is reused.

## The code database

`strat` keeps its results in one SQLite database for each user:
`~/Library/Application Support/strat/code.sqlite` on macOS, and
`strat/code.sqlite` under `$XDG_DATA_HOME`, else under `~/.local/share`, on
Linux. `STRAT_DATABASE` names another file. Every checkout and worktree
shares the database.

| Results of | Keyed by |
|---|---|
| The standard library | The compiler version and the library's source |
| Any other package | The compiler version, the project's root, and the package's name |

The compiler version is the path, size, and modification time of the
`strat` executable, or `STRAT_COMPILER_VERSION` when it is set. A new
worktree therefore reuses the standard library's results but checks and
proves its own packages from scratch, and an upgraded compiler starts every
package from scratch.

## God objects

God objects like `Context`, `State`, or `Environment` destroy encapsulation by
passing large, often stateful, objects through many callers. A signature should
show exactly its parameters, its effects, and its return type. Large god objects
destroy the contract. Our current implementation has many of these and we need
to work to them apart into their logical components. We must not add more values
to them and we must not introduce new god objects.

## Crash messages

A crash message shows what is already in scope. Never add a parameter, a
field, or a lookup to a function so that its crash message can show
more: the message then shapes the signature of every caller. Where no
declaration table is in scope, name a definition by its ID, and render a
type with `types.show_unnamed` or an item with `lowered.show_item_unnamed`.

## Circumventing the proof checker and capability system

Agents MUST never circumvent the proof checker by returning semantically invalid
results from a function to satisfy the proof or capability system. For example,
returning 0 as a sentinel value to avoid a crash is strictly forbidden. Using
saturating math to avoid an overflow is similarly forbidden. Any technique that
degrades the semantic meaning for the program to satisfy a constraint is the
wrong approach.
