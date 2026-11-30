# Central diagnostics

Every diagnostic the compiler reports is defined in one catalog. A pass
reports a typed value from the catalog and never builds diagnostic text.
One renderer resolves the value's nodes to spans and its quotes to source
text.

## Goals

1. Audit every diagnostic the compiler can report from one place.
2. Read every diagnostic without reading the compiler's source.
3. Make a pass that builds diagnostic text fail to compile, not merely
   stand out in review.

## The compiler before the catalog

The survey ran over `origin/main` after #1250.

| Measure | Count |
|---|---|
| Diagnostic codes | 254: lexer 37, parser 56, resolve 16, types 85, patterns 4, usage 6, ownership 16, capabilities 7, prover 18, package 9 |
| Sentence literals that diagnostics are built from | 766, of which 459 have `%` holes |
| Literals no code is written near | 158, mostly fragments joined into a message elsewhere |
| Files that quote source text into a message | 19 |

Every message is a `string` that its call site builds. The wording of one
diagnostic is often spread over several functions: the prover joins
"` may not hold.`" to a quote and a context clause, and the capability
check builds sentences from `add_alternative` and `show_exceptions`. A
reader reconstructs a message by following the code that assembles it.

A diagnostic holds `Source.Definition_span.t` spans, so every pass
resolves its own origins to spans and reads text to quote it:

| Repeated mechanism | Copies |
|---|---|
| A `report` wrapper over `Diagnostic.make` | 8: `Resolve.Walk`, `Interface.Checking`, `Infer.State`, `Infer.Patterns`, `Infer.Capabilities`, `Ownership.Context`, `Usage`, `Package_checks` |
| Origin to span | `Interface.Elaborator.read_span`, `Resolve.Walk.read_span`, `Infer.State.read_span`, `Infer.Form.read_span`, `Infer.Patterns.read_span`, `Prover.resolve_location` |
| Quote source into a message | `Infer.State.quote_span`, `Infer.Form.quote`, `Facts.quote_home`, `Ownership.Context.show`, and the rest of the 19 files |
| Deferred quotes, resolved when the diagnostic is shown | The prover's `Obligation.piece` and `Prover.render` only |

Because a stored diagnostic holds spans, a reformat inside a definition
re-runs every unit that has a diagnostic there:
`Store.mark_position_holders_stale` selects them, so a reformat re-runs
type inference to move an error's span.

## The catalog

Each code becomes a constructor whose payload holds the facts the message
needs. A family is two modules, and it holds the diagnostics of one pass.
An interface-only module, such as `usage.mli`, defines the payload types
once, and the pass constructs them:

```ocaml
type t =
  | Unused_variable of { binding : Core.origin; constant : Path.t option }
  | Self_comparison of { comparison : Core.origin; operator : Language.Comparison.t; is_float : bool }
  | ...
```

A description module, such as `usage_description.ml`, describes each
value:

```ocaml
val describe : Usage.t -> Nodes.description
```

A `description` gives the code, the severity, the location, the message,
and the notes. A message is a list of pieces: text written in
the catalog, a quote of a node, or a printed value such as a type or a
path. Every sentence of every diagnostic is written in a `describe`, and
nowhere else.

| Payload field | Rendered as |
|---|---|
| `node` | The node's span, as a location, or its source text, as a quote |
| A written path, `Core.origin Description.range` over its names | Its source text, as a quote |
| `Path.t`, `Types.ty`, `Types.signature`, `Types.capability`, `Types.condition` | The printer of that type, called by the catalog |
| A name, such as a field or a label | The name, in backquotes |
| `Inference.witness`, a value a `match` misses | A pattern, printed by the inference family's description |
| A count, a keyword, a mode | Written by the catalog |

`Types.show_name` names a definition as a program writes it, and every
printer of a type uses it. A definition of a standard module that is
not in the prelude carries its module's last name, as in `core.Cursor`
and `map.Entry`, so the code that a message suggests resolves. Every
other definition prints as its bare name.

A pass prints nothing into a payload. A `string` field holds a name, or
text that comes from outside the compiler: the solver's reason for
giving up, a message that the compiled program reports when it panics,
and the C compiler's output.

A code names a topic, and a family names the pass that reports it, so a
family's `describe` may give codes of several topics:

| Family | Pass | Codes |
|---|---|---|
| `Resolve` | Resolution, and the check of a file's imports | `resolve` |
| `Derive` | The expansion of `derives` entries when a module is declared | `types` |
| `Interface` | Elaboration of headers and interfaces, and the signature check | `types`, and `capabilities.not_granted` |
| `Inference` | Inference of contracts and bodies | `types`, `capabilities`, `patterns` |
| `Usage` | The usage check of a body | `usage` |
| `Ownership` | The ownership check | `ownership`, and `usage.unmodified_part` |
| `Package` | The checks of impls, types, instantiations, and tests | `package` |
| `Unexported` | The check of unused functions and constants | `usage.unused_function`, `usage.unused_constant` |
| `Prover` | The prover | `prover` |

A later pass that finds an error of the interface reports it through its
family's `Interface` constructor. Inference reports `Bound_unmet` for a type
written in a body this way, and inference, the ownership check, and the
package checks each report the `Recursion_limit` that deciding a type's
properties raises. The message is written once, and the value still names
the pass that reported it.

The catalog has four libraries in one directory, `stage0/diagnostics`:

| Library | Families | Depends on |
|---|---|---|
| `description` | None: the generic description types and the renderer for file spans | `diagnostic`, `source` |
| `syntax_catalog` | `Lexing`, `Parsing` | `description`, `token`, `language` |
| `project_catalog` | The manifest, lock file, selection, layout, registry, and publishing problems | `path`, `grant` |
| `catalog` | Every family after parsing, and `Codegen`: the build failures and the stopped evaluations of code generation | `description`, `types`, `core`, `path`, `intrinsic`, `syntax` |

The project family's types are `Project_catalog.Problem`. The lexer and
the manifest parser keep their light dependencies, and an audit reads one
directory: every sentence of a family is in its description module.

## The renderer

The renderer is the only code that reads a definition's tree, spans, and
text for a diagnostic. It turns a description into a `Diagnostic.t`.

A pass returns catalog values, `Catalog.diagnostic` after parsing and
`Syntax_catalog.Syntax_diagnostic.t` before, and the database stores them
as they are. The database renders a value when it lists diagnostics, with
the definition's current spans and text. No unit reads spans or text to
report a diagnostic, so a reformat changes no stored fact and reruns no
check. A prover verdict stores its site and its failure the same way.

A node is an origin in the definition being checked, the definition
itself, or an origin in another definition. The prover quotes a callee's
clause through the last, and the renderer reads that definition's text
for the quote. A location is always in the definition being checked,
except the note that points at a cited clause in the same file; a clause
in another file is cited by its path and line.

The lexer and the parser report before a tree exists. Their payloads hold
spans in place of nodes, and the listing renders them with the file's
text.

## Enforcement

- A pass returns catalog values, and the database stores them. No pass
  has a channel for a rendered diagnostic.
- A rendered diagnostic is a private record, and `Diagnostic.make` is
  gone. Its one constructor, `Diagnostic.For_rendering`, is for the
  description library; `.github/scripts/for_rendering.sh` rejects its use
  anywhere else but tests and tools.
- The parser, resolution, the interface checks, and inference do not
  depend on the `diagnostic` library. The prover reads diagnostic codes
  to distinguish panic obligations from other obligations; it cannot
  build a rendered diagnostic.
- The passes' lookups, `Names.lookups`, offer no spans, no text,
  and no offset of a definition in its file. A pass sees the order and
  nesting of nodes, `Source.Node_order`, the parts that hold a syntax
  error, and a definition's file and index in it. The renderer, the
  driver's commands, and code generation read spans and text through
  `Names.source`.
- Two readers of source text remain, for text in the compiled program,
  not in a diagnostic: code generation, which writes a site's position
  and an assertion's text into a panic, and the derived `Deserialize`,
  which names a broken invariant in its error through
  `Infer.Lookups.read_clause_text`.

- Code generation reports a build failure or a stopped evaluation as a
  `Codegen` value, and the prover quotes the stop of an evaluation that
  a proof reads as that value. The CLI prints a failure through
  `Codegen_description`, and the backend renders through it the message
  of a test that a failure leaves incomplete.

What remains for review is the printers that the descriptions call.

## Conversion

One pull request converts everything, and the old mechanisms go in it:

1. Add the payload pieces, `description`, and the renderer. Store
   catalog values in the database, and render them where diagnostics are
   listed.
2. Convert one family at a time: its codes become catalog constructors,
   and its call sites report them. Delete the pass's `report` wrapper,
   `read_span`, and quoting helpers as its last call site goes.
3. Remove `Diagnostic.make`, and remove `read_text` and `read_spans`
   from the passes' lookups.

## Decisions

| Question | Decision |
|---|---|
| Do payloads hold `Types.ty` and `Path.t`, or text printed by the pass? | Typed values. The catalog calls every printer. |
| Does a payload hold names as a private type, so that a pass cannot format one? | No. A name comes from syntax, a type's field, or a path, so the private type needs a constructor from `string`, and a pass could format the string it passes. |
| Does a tool render every diagnostic from examples? | No. Examples for every constructor took about 5,300 lines, more than the sentences they render. The description modules are the audit. |
| Do manifest, lock file, and registry problems, which are `Project.problem` strings today, join the catalog? | Yes, as a family with no nodes. They are shown beside diagnostics, and an audit should see them. |
| Is a family the codes of one topic or the diagnostics of one pass? | One pass. The database lists a diagnostic by the checker that reported it: a test lists one pass's diagnostics, and a dependency's usage and package diagnostics do not stop a build. Families by topic left the same `Typing` value to the interface, inference, ownership, and the package checks, and the database told them apart by the stage that stored the row. A code keeps its topic, so a user reads `capabilities.not_available` whichever pass finds it. |
| Does a compiler bug's message join the catalog? | No. A bug's message is for the compiler's authors, and it names an internal state. |
