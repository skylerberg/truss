# Divergences from stage0

The stage1 tests are ported from stage0's suites. A stage0 test whose claim
stage1 does not meet is not ported. It is listed here with the behavior that
differs and a verdict:

| Verdict | Meaning |
|---|---|
| Regression | stage1 is worse: it rejects valid code, accepts invalid code, crashes, or reports less or worse than stage0 |
| Neutral | stage1 differs, and neither behavior is better |
| Enhancement | stage1 is better than stage0 |

A regression is fixed in stage1, and its test is ported with the fix.

Some tests that were not ported are omitted here because we have deemed that we
do not want to pot them.

## Parser

| stage0 test | Divergence | Verdict |
|---|---|---|
| "a definition records where its syntax errors are" | stage0 parses each definition apart and stores its tree with spans relative to the definition's base, so that a moved definition keeps an equal tree and the database reuses what was computed from it. stage1 parses a file whole, with spans from the start of the file, and records no positions per definition. Without an incremental database nothing reads the relative positions. | Neutral |
| "a missing body's syntax error is where the body starts" | As above. | Neutral |
| "spans are relative to the definition" | As above. | Neutral |
| "moving a definition changes nothing in its tree" | As above. | Neutral |
| "interpolations are parsed with the definition's base" | As above. | Neutral |
| "a definition's diagnostics are placed in the file by its base" | As above. | Neutral |
| "moving a broken definition changes nothing in its tree" | As above. | Neutral |
| "an example's diagnostics include those of the methods declared inside it" | As above: stage1 has no parse of one definition apart from its file. | Neutral |

## Interfaces

| stage0 test | Divergence | Verdict |
|---|---|---|
| "a test declares Panic or RunForever, which leaves it deterministic" | stage1 does not tell a deterministic test from an external one, so its `truss test` cannot cache a test's result. | Regression |

## Core forms

| stage0 test | Divergence | Verdict |
|---|---|---|
| "every derived method of a record and of a sum type satisfies the invariants" | stage0 verifies every core form against its invariants with a core lint: each expression's type agrees with its operands, each place names a declared local, and each call's arguments match its callee's parameters. stage1 has no core lint, so a malformed core form reaches the later passes undetected. | Regression |
| "a method of a derived impl has the generated core form" | stage1 fails to check the derived `not_equal` of an `Equal` impl. | Regression |

## Capabilities

| stage0 test | Divergence | Verdict |
|---|---|---|
| "a capability's name alone grants only one of the prelude" | stage1 reports the call as `capabilities.not_granted`, as stage0 does, but reports no problem with the grant itself: a grant of `Ledger` names no capability of the prelude, and stage0 reports it as `Not_a_capability`. | Regression |
| "a call that a `for` loop makes is named by the loop" | stage1 names the loop's call as "this call" and does not say that the `for` loop makes it. | Regression |
| "a capability's implementation cannot take only the callbacks that terminate" | stage1 reports `types.signature_mismatch` at the impl and also the errors that follow from the wrong signature in its body. | Regression |
| "an impl cannot swap the capability parameters of its trait's callbacks" | As above. | Regression |
| "an impl cannot take only the callbacks that terminate where its trait takes any" | As above. | Regression |
| "an impl cannot take only the callbacks that use no capability" | As above. | Regression |
| "providing a dependency's type checks the grants for the capabilities of its impls" | stage1 reports `capabilities.not_an_implementation` and `capabilities.not_available` where stage0 reports `capabilities.not_granted`. | Regression |

## Manifests

| stage0 test | Divergence | Verdict |
|---|---|---|
| "a dependency is added after a manifest's other entries, granted nothing" | stage1 has no `truss add`, and its `manifest` package has no function that adds a dependency to a manifest's text. | Regression |
| "a dependency is added to a manifest with no dependencies, in a table of its own" | As above. | Regression |
| "a dependency a manifest already lists is not added again" | As above. | Regression |

## Logic

| stage0 test | Divergence | Verdict |
|---|---|---|
| "exponential DAG in goal aborts at the 2 MB query limit" | stage1's `show_query` crashes with `Panic.crash` at the same 2 MB limit, where stage0 raises `Compiler_bug.Bug`, which its test catches. A Truss test cannot observe a crash, so the test has no stage1 counterpart. | Neutral |
| "exponential DAG in definition body aborts at the 2 MB query limit" | As above. | Neutral |
| "many small facts exceeding 2 MB abort at the query limit" | As above. | Neutral |

## Registry

| stage0 test | Divergence | Verdict |
|---|---|---|
| "a version is three numbers" | stage1 has no package registry client: its driver has no `add`, `upgrade`, or `publish`, and nothing reads versions, lock files, or a store. | Regression |
| "versions compare by their numbers, not as text" | As above. | Regression |
| "a package's versions start with the number at the end of its name, or 1" | As above. | Regression |
| "a package's hash does not depend on the order its files are given in" | As above. | Regression |
| "a package's hash is the BLAKE3 hash of a line for each path and its bytes' hash" | As above. | Regression |
| "a package's hash changes with a file's bytes, and with its path" | As above. | Regression |
| "a lock file is read, and is written back as it is" | As above. | Regression |
| "a lock file with nothing in it has no package" | As above. | Regression |
| "a lock file without its first line is malformed" | As above. | Regression |
| "a line that is not a name, a version, and a hash is malformed, at its line" | As above. | Regression |
| "a prelude capability that a lock file holds by its full path is written by its name" | As above. | Regression |
| "a capability that a lock file holds is a name or a full path" | As above. | Regression |
| "a lock file's lines are in order of owner, and then of name" | As above. | Regression |
| "a version must start with the number its package's name ends in" | As above. | Regression |
| "a registry lists a package's versions in the order they were added" | As above. | Regression |
| "a version is fetched into a directory named by its hash, with every file" | As above. | Regression |
| "files that do not have the hash asked for are not kept" | As above. | Regression |
| "a version the registry does not hold is not fetched" | As above. | Regression |
| "a build uses the version its lock file names, and nothing newer" | As above. | Regression |
| "a build uses the highest version any of its packages was published with" | As above. | Regression |
| "a version the lock file names above every record's is kept" | As above. | Regression |
| "a package no dependency reaches is not in the build, whatever the lock file names" | As above. | Regression |
| "a dependency that nothing gives a version is a problem that names who wants it" | As above. | Regression |
| "a version whose files cannot be had is a problem" | As above. | Regression |
| "a record that names a version under another hash than the build's is a problem" | As above. | Regression |
| "a project's package is used whatever the registry has by its name" | As above. | Regression |
| "a package holds the capabilities the project grants it" | As above. | Regression |
| "a package holds only the granted capabilities that its user holds itself" | As above. | Regression |
| "a package holds every capability any of its users grants it" | As above. | Regression |
| "a package holds a capability that its user holds, whether each manifest writes it by its name or by its full path" | As above. | Regression |
| "where a lock file differs from the one a build gives is told for each package" | As above. | Regression |

## Compiler bugs

| stage0 test | Divergence | Verdict |
|---|---|---|
| "a bug carries its stage and its message" | stage1 reports a compiler bug with `Panic.crash`, which gives a message and a trace but no stage and none of the compiler's context, and a Truss test cannot observe it. | Regression |
| "a bug gathers the compiler's context, innermost first" | As above. | Regression |
| "a broken invariant the standard library finds is a bug of the stage that ran" | As above. | Regression |
| "a failed assert is a bug of the stage that ran" | As above. | Regression |
| "a bug reads as its stage, its message, and each step of its context" | As above. | Regression |
| "a contract's clauses are formulas that take the function's parameters" | The test process ends with signal 6, an abort, while stage1 checks the probe. | Regression |
| "a loop holds its clauses as formulas, and a `proof` block's statement its body" | As above. | Regression |
| "a law proven by induction is proven once for each constructor of its first value" | stage1 overflows the stack while it checks the probe. | Regression |
| "the laws of derived `Hash` over mutually recursive types are proven" | As above. | Regression |
| "a query's triggers hold no connective and no conditional" | stage1 runs past the test time limit of 600 seconds while it checks the probe. | Regression |

## Tests of stage0's internal forms

These stage0 tests read a form that only stage0 exposes to its tests. stage1
keeps the behavior that the form records, but exposes no counterpart to a
probe, so the test has nothing to read.

| stage0 test | Divergence | Verdict |
|---|---|---|
| "a call that passes fewer arguments than its target takes is a bug" | stage1's emitter makes the same check and reports it with `Panic.crash`, which ends the process. stage0 raises an exception that its test catches; a Truss test cannot observe a panic of the code it calls. | Neutral |
| "a return of nothing from a function with a result is a bug" | As above. | Neutral |
| "a value built with a field its type does not have is a bug" | As above. | Neutral |
| "a call that writes its result to a place it is also given is a bug" | As above. | Neutral |
| "a move out of a constant's static data is a bug" | As above. | Neutral |
| "a compiler bug says which item was being lowered" | stage1's lowering reports a compiler bug with the message of the check alone. Nothing adds the item that was being lowered, so a report of a stage1 compiler bug does not name the definition that triggered it. | Regression |
| "the evaluations of a check share one program for each layer of constants that read each other" | stage0 counts the programs its backend builds; stage1's backend keeps no such count, so a test cannot see how many programs one check builds. | Neutral |
| "the query of a template states the result of running its check" | The test compares a query built before the evaluation pass with one built after it. stage1 builds every query after its evaluation pass and exposes no query without the runs. | Neutral |
| "a constant drawn from the seed is computed when the program starts" | The test sets `TRUSS_SEED` in the process that runs the tests. A Truss test cannot set a variable of its own process, and stage1's `Backend.run_tests` passes no variables to the tests it starts. | Neutral |
| "a program reads the seed that TRUSS_SEED states" | As above. | Neutral |
| "the test runner reports each test's outcome, message, and echo output, a leak, and a worker that ends without a word" | The test builds a test program from fragments it writes by hand, among them one that leaks a block and one that calls `exit`. stage1's backend builds a test program only from the tests it lowers itself, so a test cannot give it such fragments. | Neutral |

## Command-line interface

| stage0 test | Divergence | Verdict |
|---|---|---|
| "dependents say which definitions read a definition's interface, and which its contract" | stage1's driver has no `dependents`, `dependencies`, or `hole` command, so nothing answers what reads a definition, or what a hole must be. | Regression |
| "dependencies list the parts of other definitions that a definition reads" | As above. | Regression |
| "a mut self method's dependents are found by its name without the receiver" | As above. | Regression |
| "a definition is found by its full path and by every suffix of its path" | As above. | Regression |
| "a suffix that ends inside a name finds nothing" | As above. | Regression |
| "a built-in type has no definition whose dependents could be listed" | As above. | Regression |
| "a name that is not a path is refused" | As above. | Regression |
| "a method of an impl is found through the implementing type" | As above. | Regression |
| "a hole has the type it must have and the names in scope with theirs" | As above. | Regression |
| "a hole whose type nothing fixes, such as one interpolated, is not decided yet" | As above. | Regression |
| "adding a package writes its entry, and a line for it and for each package it brings" | stage1's driver has no `add`, `upgrade`, or `publish` command, and reads no registry, store, or lock file. | Regression |
| "a package is added at the version it was published with, and nothing newer" | As above. | Regression |
| "a package is added at the version written after @" | As above. | Regression |
| "a package the registry does not hold is not added, and the manifest is left as it was" | As above. | Regression |
| "a dependency with no line in the lock file is reported once, by the lock file" | As above. | Regression |
| "registry packages that depend on each other in a cycle are a problem, and none is built" | As above. | Regression |
| "a project's package and a registry package that depend on each other form a cycle" | As above. | Regression |
| "a lock file that is not the one the manifests give is a problem" | As above. | Regression |
| "a line that no package uses is a problem" | As above. | Regression |
| "files in the registry that do not have the lock file's hash are not used" | As above. | Regression |
| "a package that is not in the store cannot be had without a registry" | As above. | Regression |
| "a project's package takes the place of the registry's package of its name" | As above. | Regression |
| "a registry package that does not check with this toolchain is a problem that names it" | As above. | Regression |
| "upgrading moves a package to its newest version and says so" | As above. | Regression |
| "upgrading a package that is at its newest version changes nothing" | As above. | Regression |
| "an upgrade says which signatures the project reads change, and which code breaks" | As above. | Regression |
| "an upgrade says which packages would hold a capability they did not" | As above. | Regression |
| "a package is published at the version it is given, and holds its files" | As above. | Regression |
| "a version that is not three numbers is not published" | As above. | Regression |
| "a version whose first number is not the one at the end of the name is not published" | As above. | Regression |
| "the name suggested for the next major version replaces the number at the end of the name" | As above. | Regression |
| "a release needs a version higher than the newest release's" | As above. | Regression |
| "a package with no owner in its name is not published" | As above. | Regression |
| "a package with an error is not published" | As above. | Regression |
| "a package with a todo or an echo is not published, and each is listed" | As above. | Regression |
| "a package whose test fails is not published" | As above. | Regression |
| "a package whose tests pass is published" | As above. | Regression |
| "a package is published with the versions of the packages its code uses" | As above. | Regression |
| "a published package is used by another project, with its dependencies at publication" | As above. | Regression |
| "a dependency that only a package's tests use is left out of its published lock file" | As above. | Regression |
| "a dependency that only a test uses is left out of the code's packages" | stage1 ports the first of the test's two claims as "a dependency that only a test uses is used". The second claim is about the code's packages: the dependencies that a package's code uses, apart from its tests. stage1 does not compute them, because their only reader is `publish`, which writes them in the published lock file. | Regression |
| "a package that depends on one of its project's that is not published is refused" | As above. | Regression |
| "a name that is not a package's makes nothing" | stage1's driver has no `new` command. | Regression |
| "a new package with an owner is made in a directory named without it" | As above. | Regression |
| "a new package checks cleanly" | As above. | Regression |
| "a path is shown relative to the directory it is read from" | stage1 shows every file by its path from the project's root, so it has no path relative to the working directory to show. | Neutral |
| "build refuses a program that can reach a hole in a proof" | stage1 refuses a release build only where `main`'s code reaches a `todo`, an `echo`, or a type defined as todo. A `todo` in a proof, a contract, a theorem, a law's proof, or the body of a function that a proof relies on leaves the proof unfinished, and stage1 builds the program anyway. | Regression |
| "build refuses a program that can reach a hole in a contract" | As above. | Regression |
| "build refuses a program whose proof relies on a theorem that relies on a hole" | As above. | Regression |
| "build refuses a program whose proof relies on a function whose body is a todo" | As above. | Regression |
| "build refuses a program that gives generic code an impl whose law proof is a hole" | As above. | Regression |
| "build refuses a program that gives generic code an unfinished impl of a trait with a law" | As above. | Regression |
| "a hole blocks the tests that can reach it, and only those" | stage1 lists no holes, so nothing says which tests and which `main` a hole blocks, and the type that a hole must have. | Regression |
| "a hole in a capability's method blocks the tests and main that call the method" | As above. | Regression |
| "a hole in a theorem that main's proofs rely on blocks main" | As above. | Regression |
| "a hole blocks a test that also reaches a type defined as todo" | As above. | Regression |
| "a hole blocks the tests that can reach it while other code has errors" | As above. | Regression |
| "a type defined as todo is a hole" | As above. | Regression |
| "a type defined as todo blocks main and the tests that reach it, and only those" | As above. | Regression |
| "a file narrows the tests to those defined in it" | stage1's `test` command matches each path it is given against the file's path from the project's root, so a path written from elsewhere, such as an absolute path, selects no test. | Regression |
| "the file-system root as a path keeps every test" | As above: `/` is no prefix of any path from the project's root, so it selects no test. | Regression |
| "the status line is cut by characters, never inside one" | stage1's status line hands its text to the terminal whole and cuts nothing to the terminal's width, so a status longer than the terminal wraps, and erasing it with `\r` leaves its first rows on the screen. | Regression |

## Type inference

| stage0 test | Divergence | Verdict |
|---|---|---|
| "a bound that a literal local's default type fails and several of its types meet is one error that says to declare the local with a type" | stage1 reports the mismatch without the note that says where the literal local took its default type and that it should be declared with a type. | Regression |
| "a bound that a literal local's default type fails is one error that says to declare the local with a type" | As above. | Regression |
| "a literal local given its default type by a member read is one error, with a note, that says to declare the local with a type" | As above. | Regression |
| "a local given its default type by a method call and expected as a type that is no number is not told to declare a type" | As above. | Regression |
| "a local's method of a trait that is not sealed gives the local its default type at the call, and the error says to declare the local with a type" | As above. | Regression |
| "a local's method that two sealed traits declare gives the local its default type at the call, and the error says to declare the local with a type" | As above. | Regression |
| "a loop variable given its default type by a method call says to declare the variable with a type" | As above. | Regression |
| "a statement whose types depend on a literal local gives the local its default type, and the error says to declare the local with a type" | As above. | Regression |
| "a default inside a type argument is explained at the mismatch" | As above. | Regression |
| "a bound's trait argument that two impls could give is not inferred" | stage1 reports `types.cannot_infer` with its generic message, and does not name the undecided type parameter, element type, or value parameter. | Regression |
| "a comparison of empty lists names the first list" | As above. | Regression |
| "a function value whose type argument nothing decides is reported at its name" | As above. | Regression |
| "a method of an empty list names the list, not the method's type parameter" | As above. | Regression |
| "a method of an empty map names the map" | As above. | Regression |
| "a type argument that nothing decides is an error at its call" | As above. | Regression |
| "an array length nothing decides is an error at its call" | As above. | Regression |
| "a later statement that excludes the types of a local's method of a sealed trait is one error, at the call" | stage1 decides a literal local by its default type before a later statement narrows the set of types it may take, so it reports a mismatch where stage0 reports the narrowing. | Regression |
| "a narrowing by an impl's condition reports the condition when a later use excludes it" | As above. | Regression |
| "a negated local of literals compared with a parameter that may be unsigned is an error" | As above. | Regression |
| "a negated local of literals decided unsigned is reported as a negated unsigned value" | As above. | Regression |
| "a loop over a range of literals in a local takes their type from an operand in the body" | As above, and the valid loop is rejected with `types.mismatched_integers`. | Regression |
| "an integer pattern excludes the types its value does not fit from the scrutinee" | As above: stage1 reports `types.mismatched_integers` where stage0 reports `types.literal_out_of_range`. | Regression |
| "a capability parameter takes no written type argument" | stage1 stops with a compiler bug in inference instead of reporting the error. | Regression |
| "a variant that its type does not have is one error" | As above. | Regression |
| "explicit type arguments give exactly the function's own" | As above. | Regression |
| "a call to a function whose signature fails a check reports nothing" | stage1 checks a call of a function whose signature has an error, and reports a mismatch at the call besides the error in the signature. | Regression |
| "the body of an impl's method whose signature is not its trait's is not checked" | As above: stage1 checks the method's body against its wrong signature and reports errors there. | Regression |
| "a constant of another type is not a type argument in an expression" | stage1 reports `types.cannot_infer` besides the mismatch of the constant. | Regression |
| "a constant whose value calls a function is one error as a type argument" | stage1 also reports `types.cannot_infer` at the type argument. | Regression |
| "a goal whose output cannot be inferred reports no later failure" | stage1 reports `types.unknown_member` before `types.cannot_infer`, in the other order. | Neutral |
| "a local used as two types is one error, at the second use" | stage1 reports a mismatch at every later use. | Regression |
| "a lending method lends a place in each branch, and a diverging branch lends nothing" | stage1 rejects the lend of a diverging branch with `types.lent_value`. | Regression |
| "an `own` loop over an `IntoCursor` impl whose `Cursor` is no cursor reports only the impl" | stage1 also reports `types.not_iterable` at the loop. | Regression |
| "an associated type in a cost operand that two traits declare is ambiguous" | stage1 reports the ambiguity twice at the same operand. | Regression |
| "an operator chooses the impl by both operands" | stage1's core form holds no call at the operator's node, so the impl that both operands choose is not recorded there. | Regression |
| "an ordering on Self in a trait's law is its compare" | stage1's core form of `<` on `Self` calls another method than the trait's `compare`. | Regression |

## Prover

| stage0 test | Divergence | Verdict |
|---|---|---|
| "a call's requires that may not hold has a note at the clause" | stage1 reports the failed `requires` with no note at the clause. | Regression |
| "a failing bit-vector assertion in a law's proof is cited by its impl's diagnostic" | stage1's diagnostic at the impl has no note that cites the failed assertion. | Regression |
| "a callee's clause in another file is named by its file and line" | stage1 does not say at which file and line the callee's clause is written. | Regression |
| "a failed obligation names a call whose contract a specification did not learn" | stage1 does not say that the specification learned nothing from the contract of a call that may not return. | Regression |
| "a callback with a requires that a condition chooses accepts every argument" | stage1 reports the `requires` twice. | Regression |
| "the same failure on another path is reported once" | stage1 reports the failure once for each path. | Regression |
| "a method's contract depends on the methods that a restated clause of it names" | stage1 reports one `prover.circular_proof` more than stage0. | Regression |
| "a law and a recursion that reach an impl through an associated type's bound are found" | stage1 does not find that the proof of a law assumes that law, so it reports no `prover.circular_proof`. | Regression |
| "a law is not proven through a derived impl that assumes its argument's laws" | As above. | Regression |
| "a law is not proven through a generic function named as a value" | As above. | Regression |
| "a law is not proven through a generic function that assumes its bound's laws" | As above. | Regression |
| "a law is not proven through a generic impl that assumes its bound's laws" | As above. | Regression |
| "a law proof that assumes laws proven from its own law is an error" | As above. | Regression |
| "a lambda whose body may not return gives no fact where it is not called" | stage1 learns the contract of a call that may not return, and proves the assertion that stage0 reports. | Regression |
| "a specification learns nothing from a function that never returns" | As above. | Regression |
| "a specification learns nothing from a function value that may abort" | As above. | Regression |
| "a specification learns nothing from a result past the allocation limit" | As above. | Regression |
| "a specification-only function learns nothing from a function that may abort" | As above. | Regression |
| "a var changed through a field passed mut must meet its invariant" | stage1 does not check a type's invariant after a field of a `var` is changed through a `mut` argument. | Regression |
| "an ensures that an early return breaks is reported at the `?` that returns" | stage1 reports the failed `ensures` without citing the clause. | Regression |
| "an ensures that the `else` of a `let ... else` breaks is reported at its `return`" | stage1 also reports a failure at the binding, and cites no clause. | Regression |
| "concurrent early exits preserve invariants of disjoint fields and allow sibling races" | stage1 reports the `ensures` at two returns where stage0 reports it at one. | Regression |
| "a loop's cost with a condition counts the loop only where the condition holds" | stage1 reports the loop's cost twice at the same loop, each time after the solver reaches its step limit. | Regression |
| "a template check whose code has errors is not run" | stage1 runs a template check whose code has errors. | Regression |
| "a constant whose evaluation uses too much CPU time is an error of its own check, and is evaluated again on the next check" | stage1 stops with the compiler bug "a value written out while compiling has bytes left over". | Regression |
| "derived methods of constant-time fields are constant time and allocate nothing" | stage1 reports `patterns.unreachable_arm` in the derived methods of a recursive type. | Regression |
| "recursive functions over a recursive type without bounded scalars prove" | As above. | Regression |
| "the derived laws of a type that holds itself in a field are proven from that field's validity" | As above. | Regression |
| "lending from inside `concurrent` or `provide mut` forgets concurrent and provided mutations" | stage1 rejects the lend with `types.lent_value` before the prover runs. | Regression |

## Ownership

| stage0 test | Divergence | Verdict |
|---|---|---|
| "a loop over a call's view, such as `keys()`, views each element" | stage1 reports a plain mismatch of `String` and `view String`, without saying that the loop variable holds a view where an owned value is expected. | Regression |
| "a view that a call returns is not passed `own`" | stage1 reports a plain mismatch, without the advice to copy the value with `copy()`. | Regression |
| "a view that a call returns is not passed `mut`" | stage1 reports `types.wrong_mode` twice at the same argument. | Regression |
| "a view of a `mut` parameter stored in another `mut` parameter escapes, with no fix" | stage1 advises taking the stored part as a type such as `view List`, where stage0 advises taking it as a view parameter of its own. | Regression |
| "an associated type that grows a type reaches the recursion limit" | stage1 reports no `types.recursion_limit`. | Regression |

## Code generation

| stage0 test | Divergence | Verdict |
|---|---|---|
| "a build checks each primitive operation that could fail, and evaluates no requires clause" | stage1 numbers a program's tests in the order they are written, and stage0 in the order of their names, so the records the test expects come under other numbers. | Neutral |
| "a test that reaches a constant whose evaluation reaches a todo is incomplete, and the others run" | As above. | Neutral |
| "a region nested in another reaches the enclosing function's locals through it, by address where the inner region writes them and by value where it only reads them" | stage1 numbers the outlined function's parameters after the enclosing function's locals, so the C text the test expects, such as `_NestedBody_0(int32_t l0, ...)`, names other locals. | Neutral |
| "a shared record that a region only reads arrives as a restrict pointer, not as a copy" | As above. | Neutral |
| "an outlined function's own local goes with it, a shared local it only reads arrives by value, and one it writes arrives as a restrict pointer" | As above. | Neutral |
| "a test that reaches a type defined as todo is incomplete, and the others run" | stage1 stops with the compiler bug "todo type" when it lowers a type defined as `todo`. | Regression |
| "build refuses a program whose main can reach a type defined as todo" | As above. | Regression |
| "build refuses a todo that main reaches beside a type defined as todo" | As above. | Regression |
| "a call of a function value in a copy that assumes its condition is unreachable" | stage1 does not compile a copy of the callee that assumes its condition, so the code a caller without `Panic` runs still panics. | Regression |
| "a caller without `Panic` calls a copy of a callee with a condition on values that panics nowhere" | As above. | Regression |
| "a release unit puts each call on the line of the Truss call" | stage1's release unit puts a call's `#line` on the line of the enclosing function, not the line of the Truss call. | Regression |
| "moving a definition changes only the line numbers of its release unit" | As above. | Regression |
| "every C line of an allocating assignment is on the line of its Truss call" | stage1 puts the allocation of an allocating assignment on the line before the Truss call's. | Regression |
| "a caller of a lending method receives a pointer, with no lend record and no zeroed declaration" | stage1 rejects the lending method with `types.lent_value`. | Regression |
| "a call of a lending method that never lends compiles, and the code after it is unreachable" | As above. | Regression |
| "a program whose capability method lends is not built yet" | stage1 stops with the compiler bug "capability method current cannot lend" instead of refusing the build. | Regression |
| "a panic prints the site of each call that led to it" | stage1 names a standard library file in a panic's call chain by its absolute path, and stage0 by its path from the repository's root. | Neutral |
| "a program waits for the signals it is sent" | stage1's program ends with the signal it is sent instead of waiting for it. | Regression |
| "Shared's operations need Tasks except directly in a method of a capability's impl, and its value must be Storable" | stage1 reports only the unmet `Storable` bound, and not the uses of `Tasks` outside a method of a capability's impl. | Regression |
| "the modules' tests build" | stage1 rejects the standard library's module tests with `types.not_a_value` at methods with type arguments, and with `types.lent_value`. | Regression |
| "branches use the enclosing capabilities and bind lets for the code after the block" | stage1's program runs out of memory. | Regression |
| "on threads, a task that leaves its thread in a coroutine resumes with any number of threads" | stage1 rejects the `provide` of `SeededTasks` with `capabilities.not_an_implementation`. | Regression |
| "build ignores an unreached todo in an impl of a trait without laws" | stage1 refuses no `todo` of the program, not even the one that `main` reaches through the impl. | Regression |
| "functions of one name in modules `a.b`, `a__b`, and `my-dir` build apart" | stage1 names a module by a path of identifiers, and `my-dir` is not one, so the probe cannot name the module. | Neutral |

## MIR

| stage0 test | Divergence | Verdict |
|---|---|---|
| "an integer's inherited `max` calls that integer's `compare` and no other type's" | stage1's MIR of the inherited `max` records no calls of `compare` or `equal`. | Regression |

## Resolution

| stage0 test | Divergence | Verdict |
|---|---|---|
| "a file with a syntax error reports no unused import" | stage1 reports `resolve.unused_import` in a file whose syntax error hides the import's use. | Regression |
| "an import used only in a part the parser could not read is not unused" | As above. | Regression |
