# The Strat Programming Language

## Introduction

Strat is a statically verified programming language. When `strat check` accepts
a program, no integer overflows, no index is out of bounds, no value is used
after free, no two concurrent branches race on the same value, and every function
satisfies its contract and terminates. Every effect (I/O, randomness, panicking,
divergence) is an explicit *capability* in the function signature.

Four rules define the language:

- **Signature-isolated verification.** Each definition is checked alone against
  the signatures it calls: types, capabilities, contracts, and costs. Callers
  rely only on signatures, never bodies.
- **No mutable aliasing.** Values have a single owner and are freed when their
  owner goes out of scope, with no garbage collector and no lifetime
  annotations. Functions mutate only `mut` parameters.
- **Effects are capabilities.** Functions declare effects with `uses` (a
  function with no `uses` clause is pure). Tests substitute in-memory fakes with
  `provide`, making test runs deterministic and cacheable.
- **Fallible operations are proof obligations.** Arithmetic overflow, division
  by zero, out-of-bounds indexing, and invalid shifts must be ruled out by
  contracts/control flow or handled explicitly. Crashing requires `uses Panic`.

Strat has no comments; intent lives in compiler-checked names, contracts,
invariants, laws, and tests.

CI checks and proves every `strat` code block below, and runs its tests, as
the main file of a package of its own. Plain text blocks show commands,
output, or rejected code with diagnostics.

### Contents

1. [Toolchain and Basics](#1-toolchain-and-basics)
2. [Ownership and Views](#2-ownership-and-views)
3. [Types, Invariants, and Pattern Matching](#3-types-invariants-and-pattern-matching)
4. [Contracts, Termination, and Testing](#4-contracts-termination-and-testing)
5. [Error Handling and Capabilities](#5-error-handling-and-capabilities)
6. [Packages, Modules, and Collections](#6-packages-modules-and-collections)
7. [Generics, Traits, and Laws](#7-generics-traits-and-laws)
8. [Lambdas and Function Types](#8-lambdas-and-function-types)
9. [Concurrency](#9-concurrency)
10. [Proof Engineering and Cost Bounds](#10-proof-engineering-and-cost-bounds)
11. [Advanced Features](#11-advanced-features)

Appendices: [A. Keywords](#appendix-a-keywords),
[B. Operators](#appendix-b-operators),
[C. The strat Command](#appendix-c-the-strat-command),
[D. The Standard Library](#appendix-d-the-standard-library).

## 1. Toolchain and Basics

### Setup and commands

The `strat` binary checks, tests, builds, and runs Strat code on Linux and macOS
(x86-64 and ARM64). It requires a C compiler (`clang` or `cc`, override with
`STRAT_CC`) and Z3 5.3.3 (`z3`, override with `STRAT_Z3`) on `PATH`.
`install.sh` installs the latest release into `~/.strat`:

```text
$ curl -fsSL https://raw.githubusercontent.com/skylerberg/strat/main/install.sh | sh
```

```text
$ strat new hello && cd hello
```

`strat new` creates a manifest `strat.toml` and `main.strat`:

```toml
[package]
name = "hello"
strat = "0.1"
```

```strat
fn main(arguments: List[String]) -> ExitCode
  uses Console
{
  Console.print_line("Hello, world!")
  ExitCode.success
}
```

- `fn main` receives command-line arguments (starting with the program name) and
  returns an `ExitCode`.
- `uses Console` declares the I/O capability; without it, `strat check` rejects
  `Console.print_line`.
- The final expression of a block is its return value. Strat has no semicolons.
  A line break ends a statement unless the next line starts with a token that
  cannot begin one, such as `+`, `&&`, `.`, or `else`. A `-` followed by a space
  continues the line as a subtraction. A `-` attached to its operand begins a
  statement as a negation. Inside `(` and `[`, a line break never ends a
  statement.

| Command | Effect |
|---|---|
| `strat check` | Check syntax, types, ownership, capabilities, and proofs |
| `strat test` | Check and run tests |
| `strat run` | Build for development and run |
| `strat build` | Build a release binary named after the package |
| `strat show PATH` | Print the signature of any package, module, type, or definition |

[Appendix C](#appendix-c-the-strat-command) lists all commands and flags.

### Diagnostics

```text
main.strat:3:3: error[capabilities.not_available]: This call uses `Console`, which is not available here. Declare it with `uses Console`, or `provide` an implementation.
  |   Console.print_line("Hello, world!")
  |   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

1 error
```

Any error (including a failed proof) stops `run`, `test`, and `build`; warnings
do not.

### Variables, constants, and naming

- `let` binds an immutable variable; `var` binds a mutable variable.
- Values, functions, fields, and modules use `lower_snake_case`; types,
  variants, traits, and capabilities use `UpperCamelCase`.
- **No shadowing:** redeclaring a name already in scope is an error.
- **Unused variables** produce a warning (use `_` to ignore). **Unused non-`Unit`
  expression values** are errors (use `let _ = expr` to discard explicitly).

A top-level `let` declares a compile-time constant with an explicit type.
Constants are pure data (no capabilities, `Panic`, `RunForever`, functions,
handles, or cycles), evaluated during `strat check`, and known to proofs:

```strat
let seconds_per_hour: UInt64 = 60 * 60

fn to_seconds(hours: UInt64) -> UInt64
  requires hours * 60 * 60 <= UInt64.maximum
{
  hours * 60 * 60
}

let seconds_per_day: UInt64 = to_seconds(24)

test "variables and constants" {
  let width = 5
  var area = width * 3
  area += 1
  assert area == 16
  assert seconds_per_hour == 3600
  assert seconds_per_day == 86400
}
```

Strat has no mutable globals: `var` is local to functions.

### Primitive types and conversions

The compiler infers variable types from their declaration when unambiguous; add
an annotation when needed (`let small: UInt8 = 3`).

| Type | Notes |
|---|---|
| `Int8`, `Int16`, `Int32`, `Int64` | Signed integers; integer literals default to `Int64` |
| `UInt8`, `UInt16`, `UInt32`, `UInt64` | Unsigned integers; sizes and lengths are `UInt64` |
| `Float32`, `Float64` | IEEE 754 floats (never panic: `/ 0.0` produces infinity/NaN); default `Float64` |
| `Bool` | `true` or `false`; no implicit truthiness |
| `Character` | Unicode scalar value; tagged literal `Character"é"` |
| `String` | UTF-8 text; `"${expr}"` interpolation; no `+` operator ([Chapter 6](#strings)) |
| `Unit` | Single value `Unit`; default return type when `->` is omitted |
| `Never` | Uninhabited type of diverging expressions (`return`, `break`, `continue`) |
| `Array[Element, count]` | Fixed-size inline array; literal `[a, b, c]` when an array type is expected |

**Integer types never convert implicitly.** Conversions are explicit methods on
the target type: `from_integer` (proven in range, or panicking under
`uses Panic`), `try_from_integer` (returns `Result`), `to_float64` /
`to_float32`, and `Int64.try_from_float64`:

```strat
test "primitives and conversions" {
  let mask: UInt8 = 0b1010_0101
  let color: UInt32 = 0xFF8800
  let permissions: UInt16 = 0o755
  let wide = UInt64.from_integer(mask)
  let flags: Array[Bool, 3] = [true, false, true]
  assert color == 16746496 && permissions == 493
  assert wide == 165 && wide.to_float64() == 165.0
  assert UInt8.try_from_integer(wide * 2).is_err()
  assert Character"é" != Character"e" && flags[2]
}
```

### Integer overflow

The compiler proves that no integer operation overflows, divides by zero, or
shifts past the type's bit width. An unbounded `left + right` on `UInt8` fails:

```text
main.strat:2:3: error[prover.overflow]: `left + right` may overflow `UInt8`. It can also be checked first with an `if`, or done with the checked operation.
  |   left + right
  |   ^^^^^^^^^^^^

1 error
```

Choose the contract or operation that fits the caller's needs:

```strat
fn add_in_range(left: UInt8, right: UInt8) -> UInt8
  requires left + right <= UInt8.maximum
{
  left + right
}

fn add_if_fits(left: UInt8, right: UInt8) -> Option[UInt8] {
  if left <= UInt8.maximum - right { Some(left + right) } else { None }
}

fn add_checked(left: UInt8, right: UInt8) -> Option[UInt8] {
  left.checked_add(right)
}

fn add_clamped(left: UInt8, right: UInt8) -> UInt8 {
  left.saturating_add(right)
}

fn add_or_panic(left: UInt8, right: UInt8) -> UInt8
  uses Panic unless left + right <= UInt8.maximum
{
  left + right
}

fn increment(value: UInt8) -> UInt8
  uses Panic
{
  add_or_panic(value, right: 1)
}

test "overflow handling" {
  assert add_in_range(100, right: 155) == 255
  assert add_if_fits(200, right: 100) == None
  assert add_checked(200, right: 55) == Some(255)
  assert add_clamped(200, right: 100) == 255
  assert add_or_panic(100, right: 155) == 255
}

test "caller with Panic" uses Panic {
  assert increment(41) == 42
}
```

- **Prefer `requires`**, `if` guards, `checked_*`, or `saturating_*` over
  `Panic`. Use `uses Panic unless` only when a function must serve both callers
  that prove the bound and callers that accept a crash; plain `uses Panic`
  propagates to every caller and disables overflow proofs in that function.
- **Arithmetic in contracts is exact** (`Integer`), so `left + right <= UInt8.maximum`
  cannot itself overflow.
- **Indexing is proven even under `uses Panic`** ([Chapter 5](#unrecoverable-errors-with-panic)).

### Functions and control flow

- Arguments are passed positionally, then by parameter label in any order,
  evaluated left to right. Parameters may declare defaults; a label skips
  earlier defaulted parameters (`connect(host, secure: false)`).
- Clauses (`uses`, `modifies`, `requires`, `ensures`, `decreases`, `cost`) sit
  between the signature and `{`.
- There is no overloading; definition order in a file does not
  matter.
- **Unused parameters** produce a warning: remove the parameter, and its
  argument from each call. A parameter that a clause or a `proof` block reads
  is used. A parameter whose only reads pass it unchanged to its own position
  in a call of the same function is unused. The warning skips `self`, `main`,
  the methods of traits and `impl`s, and a function named as a value, since
  something other than the function fixes each of their signatures. It also
  skips a function that holds a `todo`, whose unfinished part may read the
  parameter.
- `if` is an expression (both branches must share a type when used as a value;
  `if` without `else` has type `Unit`).
- `while` and `for` (`0..n` exclusive, `1..=n` inclusive) are statements with
  `break` and `continue`; `while true` with no `break` has type `Never`.
- `match` must be exhaustive (`_` is the wildcard).

```strat
fn greeting(name: String, punctuation: String = "!") -> String {
  "Hello, ${name}${punctuation}"
}

fn describe_count(count: UInt64) -> String {
  match count {
    0 => "none"
    1 => "one"
    2..=9 => "a few"
    _ => "many"
  }
}

test "functions and control flow" {
  assert greeting("Ada") == "Hello, Ada!"
  assert greeting("Ada", punctuation: "?") == "Hello, Ada?"
  assert describe_count(5) == "a few"
  var count = 0
  while count < 3 {
    count += 1
  }
  assert count == 3
  var seen: List[UInt64] = []
  for value in 1..=5 {
    if value == 2 { continue }
    if value == 5 { break }
    mut seen.push(value)
  }
  assert seen == [1, 3, 4]
}
```

### Comments

Strat rejects comments (`//`, `/*`, `#`). Express intent in checked constructs:
names (such as `treat_missing_account_as_empty`), `requires`/`ensures`, type
`invariant`s, trait `law`s, `cost` clauses, descriptive `test` names, or
Markdown docs beside the code.

## 2. Ownership and Views

Every variable owns its value, and no two names alias a mutable value. Values
are freed when their owner goes out of scope. There is no garbage collector, no
stored references, and no lifetime annotations.

### Copying and moving

The compiler classifies every type from its fields (opaque types declare
`derives Plain` or `derives Copyable` explicitly):

- **`Plain`**: fixed-size stack data with no heap allocations (numbers, `Bool`,
  `Character`, and records/sum types/arrays built solely from `Plain` types).
  Copied implicitly on assignment or pass.
- **`Copyable`**: heap-owning types (`String`, `List`, `Map`, `Set`, and types
  containing them). Copied only where `.copy()` is written.
- **Non-`Copyable`**: unique resources such as open file handles.

Moving transfers ownership of a non-`Plain` place with `own`. An owned value is
required wherever a value is stored: in a `var`, `own` parameter, record field,
collection element, or return value. A *place* (variable, field, or element)
there needs `own` or `.copy()`; a *temporary* (literal or call result) needs
neither.

```strat
fn collect_names(first: own String, second: own String) -> List[String] {
  var names: List[String] = []
  mut names.push(own first)
  mut names.push(own second)
  names
}

test "copy and move" {
  var first: List[Int64] = [1, 2]
  var second = first.copy()
  mut second.push(3)
  assert first == [1, 2] && second == [1, 2, 3]
  assert collect_names("Ada", second: "Grace") == ["Ada", "Grace"]
}
```

Using a variable after moving it fails:

```text
main.strat:3:22: error[ownership.use_after_move]: `name` is used after it was moved.
  |   mut names.push(own name)
  |                      ^^^^
  note: main.strat:2:22: `name` is moved here.

1 error
```

### Parameter modes

Every parameter has one of three modes, repeated at the call site for every
place passed:

| Parameter | Call site | Semantics |
|---|---|---|
| `items: List[Int64]` | `has_negative(items)` | Read-only view, zero copy |
| `items: mut List[Int64]` | `reset(mut items)` | Exclusive in-place mutation |
| `item: own String` | `keep(own item)` | Takes ownership from caller |

A read-only `List` parameter accepts a `List`, literal, `Array`, or slice
(`numbers[1..]`). A `mut` parameter accepts a slice (`mut numbers[1..]`) when
the function's `modifies numbers[..]` contract guarantees its length does not
change ([Chapter 4](#preconditions-postconditions-and-modifies)). A mode
keyword applies to the longest leading place: `mut config.servers.sort()` passes
`config.servers` as `mut`.

```strat
fn has_negative(numbers: List[Int64]) -> Bool {
  for number in numbers {
    if number < 0 {
      return true
    }
  }
  false
}

fn reset(numbers: mut List[Int64]) {
  for number in mut numbers {
    number = 0
  }
}

test "parameter modes" {
  var numbers = [3, -4, 5]
  assert has_negative(numbers) && !has_negative(numbers[2..])
  reset(mut numbers)
  assert numbers == [0, 0, 0]
}
```

### Views and mutable borrows

Read-only parameters, `let` bindings of places, `for` bindings, and slices are
*views* of their owner. A view returned from a function or stored in a field or
`var` writes `view T` for any type `T` (`view List[Int64]`, `view String`,
`view Cell`). Converting a place to a view is Strat's only implicit conversion.
A record or list containing a `view` field is itself a view. A view of a
`Plain` type without an `Array` is a copy, so `view Int64` is `Int64`, and a
view of an `Option` holds a view, so `view Option[String]` is
`Option[view String]`.

Two rules prevent use-after-free and dangling views:

1. **While a view is live (until its last use), its owner cannot be mutated or
   moved** (`error[ownership.mutated_while_viewed]`).
2. **A view cannot outlive its owner.** A function can return a view only of
   values viewed by its parameters (`error[ownership.view_escapes]`).

```strat
fn tail(items: List[Int64]) -> view List[Int64]
  requires items.length() > 0
{
  items[1..]
}

fn first_name(names: List[String]) -> Option[String] {
  match names.get(0) {
    Some(name) => Some(name.copy())
    None => None
  }
}

test "views and mutable borrows" {
  let items = [1, 2, 3, 4]
  assert items[1..3] == [2, 3]
  assert tail(items) == [2, 3, 4]
  assert first_name(["Ada", "Grace"]) == Some("Ada")
}
```

A method that gives read access to a part returns a view (for example,
`List.get(self, index: UInt64) -> Option[view Element]`). The caller keeps the
receiver borrowed while the view is live. A method that gives mutable access
returns a *mutable borrow* `mut T` or a wrapper such as `Option[mut T]` (for
example, `Map.get_mut` or `Map.get_or_insert`). A mutable borrow can be bound
with `let` (such as `let Some(entry) = mut map.get_mut(key) else { return }`)
and keeps its borrowed arguments exclusively locked until its last use. It
cannot be stored in `var`, in a collection, or in a `mut` parameter, and it
cannot escape its owner (`error[ownership.borrow_escapes]`). Indexing a place
(`names[0]`) yields a place, so `let first = names[0]` binds a view. A `let`
viewing a temporary (`let middle = make_list()[1..4]`) extends the temporary's
lifetime to the end of the block; `var` does not.

### Moving out of places and `match own`

You may move a field out of a value or move out of a `mut` parameter with `own`
provided it is reinitialized before use or return (`Option.take` uses this).

Patterns bind views of the scrutinee's fields by default. Write `match own`,
`if own x is ...`, or `let own ... else` to move fields out of an owned
scrutinee:

```strat
type Entry =
  | Empty
  | Named(name: String, count: UInt64)

fn into_name(entry: own Entry) -> Option[String] {
  match own entry {
    Empty => None
    Named(name, ..) => Some(own name)
  }
}

test "moving out of places and scrutinees" {
  var slot = Some("draft")
  assert mut slot.take() == Some("draft") && slot == None
  assert into_name(Entry.Named(name: "Ada", count: 1)) == Some("Ada")
  assert into_name(Entry.Empty) == None
}
```

| Failure prevented | Rule |
|---|---|
| Unexpected mutation | Only `mut` arguments change, marked at the call site |
| Use after free | Single owner; no view outlives its owner |
| Iterator/slice invalidation | Owner cannot mutate while any view is live |
| Data race | Concurrent branches cannot share mutable state ([Chapter 9](#9-concurrency)) |
| Hidden allocation | Non-`Plain` values copy only on explicit `.copy()` |

## 3. Types, Invariants, and Pattern Matching

### Records and tuple types

A *record* has unordered named fields. Construct it with field labels in any
order (or bare variable shorthand `Rectangle(width, height)`), update fields
non-destructively with `with`, attach field defaults or type constants, and
destructure by name with `let (x, y) = point`. A single-field record accepts a
positional argument (`UserId(7)`) and creates a distinct newtype.

A *tuple type* (`tuple type`) fixes field order, supports positional-then-labeled
construction, and destructures positionally without parentheses after `let`,
`var`, or `for`. Using another field's name in the wrong position
(`let end, start = span`) is a compile error. Map entries, `enumerate`, and
`zip` yield tuple types.

### Type invariants

An `invariant` on a type is proven at every construction and `with` update,
assumed on every received value, and carries zero run-time cost. Combined with
`public opaque` ([Chapter 6](#visibility)), invariants make invalid states
unrepresentable:

```strat
type Rectangle(width: UInt32, height: UInt32)
  derives Equal

type Config(retries: UInt64 = 3, verbose: Bool = false)
  derives Equal

let Config.quiet: Config = Config(retries: 0)

type UserId(number: UInt64)
  derives Equal

tuple type Span(start: UInt64, end: UInt64)
  invariant start <= end

type Percent(value: UInt8)
  invariant value <= 100

fn Percent.new(value: UInt8) -> Option[Percent] {
  if value <= 100 { Some(Percent(value)) } else { None }
}

fn Percent.complement(self) -> Percent {
  Percent(100 - self.value)
}

fn width(span: Span) -> UInt64 {
  let low, high = span
  high - low
}

test "records, tuple types, and invariants" {
  let frame = Rectangle(width: 30, height: 50)
  assert (frame with (width: 60)) == Rectangle(width: 60, height: 50)
  assert Config.quiet == Config(retries: 0, verbose: false)
  assert UserId(7) == UserId(number: 7)
  assert width(Span(2, 7)) == 5
  assert Percent.new(30).map(fn(p) { p.complement().value }) == Some(70)
  assert Percent.new(130).is_none()
}
```

### Methods

Methods are named `Type.method` in the type's module. A method taking `self`,
`mut self`, or `own self` is called with dot syntax (`frame.area()`) or
qualified (`Rectangle.area(frame)`); a method without `self` is an associated
function/constructor (`Rectangle.square(10)`). Strat has no overloading: every
method on a type or trait has a unique name.

```strat
type Rectangle(width: UInt32, height: UInt32)
  derives Equal

fn Rectangle.square(size: UInt32) -> Rectangle {
  Rectangle(width: size, height: size)
}

fn Rectangle.area(self) -> UInt64 {
  UInt64.from_integer(self.width) * UInt64.from_integer(self.height)
}

fn Rectangle.rotate(mut self) {
  let width = self.width
  self.width = self.height
  self.height = width
}

test "methods" {
  var frame = Rectangle(width: 30, height: 50)
  assert frame.area() == 1500
  mut frame.rotate()
  assert frame.width == 50 && Rectangle.square(10).area() == 100
}
```

### Sum types, recursive types, `Option`, and `Result`

Sum types list variants separated by `|`. Variants are qualified in expressions
(`Message.Move`) and unqualified in patterns (`Move(x, y)`), where fields match
by name (`Move(x: column, ..)` renames `x`). Mark recursive variants `indirect`
to heap-allocate their fields.

Strat has no null. The prelude defines `Option[Value]` (`Some(value)` / `None`)
and `Result[Value, Error]` (`Ok(value)` / `Err(error)`), whose variants are
written unqualified. Postfix `?` unwraps `Some`/`Ok` or returns `None`/`Err`
early from the enclosing function:

```strat
type Expression =
  | Number(value: Int64)
  | indirect Sum(left: Expression, right: Expression)
  | indirect Product(left: Expression, right: Expression)

fn Expression.evaluate(self) -> Option[Int64] {
  match self {
    Number(value) => Some(value)
    Sum(left, right) => left.evaluate()?.checked_add(right.evaluate()?)
    Product(left, right) => left.evaluate()?.checked_multiply(right.evaluate()?)
  }
}

test "sum types and Option" {
  let tree = Expression.Sum(
    left: Expression.Number(2),
    right: Expression.Product(left: Expression.Number(3), right: Expression.Number(4)),
  )
  assert tree.evaluate() == Some(14)
  assert UInt16.parse("8080").ok() == Some(8080)
  assert UInt16.parse("bad").ok().unwrap_or(80) == 80
}
```

### Pattern matching

| Pattern | Matches |
|---|---|
| `_` | Anything, binds nothing |
| `name` | Anything, binds `name` (bare names *always* bind variables, never constants) |
| `200`, `true`, `"text"` | That literal |
| `400..=499` | Inclusive integer or character range |
| `301 \| 302` | Either pattern (both branches must bind the same names) |
| `Some(v)`, `Move(x, y)` | Variant, binding fields by name (`Move(x: col, ..)` renames / skips) |
| `(x, y)` / `low, high` | Record fields by name / tuple type fields by position |
| `http.ok`, `Config.quiet` | Constant, qualified by its module or type |
| `pattern if cond` | Pattern when guard holds |

- `match left, right` matches multiple scrutinees per arm. Every `match` must
  be exhaustive (`error[patterns.not_covered]`); unreachable arms warn.
- `value is pattern` evaluates to `Bool`, bringing pattern bindings into scope
  on the right of `&&` and `==>`, and inside the `if` or `while` body.
- `let pattern = value else { ... }` binds for the enclosing block; the `else`
  block must diverge (`return`, `break`, `continue`, or crash).
- Plain `let`, `var`, `for`, and lambda parameters require irrefutable patterns.

```strat
fn classify(left: Int64, right: Int64) -> String {
  match left, right {
    0, 0 => "both zero"
    0, _ => "one zero"
    _, 0 => "one zero"
    x, y if x == y => "equal"
    _, _ => "different"
  }
}

fn first_long_word(words: List[String]) -> Option[UInt64] {
  if words.get(0) is Some(word) && word.length() > 3 {
    return Some(word.length())
  }
  None
}

fn double_first(numbers: List[Int64]) -> Option[Int64] {
  let Some(first) = numbers.get(0) else {
    return None
  }
  first.checked_multiply(2)
}

test "patterns, is, and let else" {
  assert classify(0, right: 4) == "one zero"
  assert classify(3, right: 3) == "equal"
  assert first_long_word(["strat", "go"]) == Some(5)
  assert double_first([21]) == Some(42) && double_first([]) == None
}
```

## 4. Contracts, Termination, and Testing

`strat check` proves contracts with Z3 in isolation: **a caller knows a callee
only by its signature, never its body.** Editing a function body never breaks
callers as long as its signature holds.

### Preconditions, postconditions, and `modifies`

- `requires P`: precondition proven at every call site (`error[prover.requires]`).
- `ensures Q`: postcondition proven at every return (`error[prover.ensures]`);
  `result` names the return value, and `old(expr)` names an expression's entry
  value.
- `modifies place`: lists the parts of a `mut` argument that the function may
  mutate. Unlisted parts keep their entry values in proofs, and the borrow
  checker allows live views or sibling read-only arguments of unmodified fields
  across the call. Missing parts are errors; unused parts
  warn.

State what callers need in `ensures` rather than mirroring the body.

```strat
fn double(value: Int64) -> Int64
  requires Int64.minimum <= value * 2 && value * 2 <= Int64.maximum
  ensures result == value * 2
{
  value * 2
}

fn quadruple(value: Int64) -> Int64
  requires Int64.minimum <= value * 4 && value * 4 <= Int64.maximum
  ensures result == value * 4
{
  double(double(value))
}

type Tally(count: UInt64, limit: UInt64)

fn Tally.increment(mut self)
  modifies self.count
  requires self.count < self.limit
  ensures self.count == old(self.count) + 1
{
  self.count += 1
}

fn add_two_to(tally: mut Tally)
  requires tally.count + 2 <= tally.limit
  ensures tally.count == old(tally.count) + 2
{
  mut tally.increment()
  mut tally.increment()
}

test "contracts and modifies" {
  assert quadruple(3) == 12
  var tally = Tally(count: 1, limit: 5)
  add_two_to(mut tally)
  assert tally.count == 3
}
```

### Loop invariants

Across loop iterations, the prover retains only what the loop's `invariant`
clauses state (checked on entry, preserved by each iteration, and available
after exit). In a range loop's clauses, the loop variable is the next index
(`0` on entry, `limit` on exit). In any `for` loop's clauses, `visited` is the
`Sequence` of elements or indexes already processed.

```strat
fn sum_below(limit: UInt64) -> UInt64
  requires limit * limit <= UInt64.maximum
  ensures result <= limit * limit
{
  var total: UInt64 = 0
  for value in 0..limit
    invariant total <= value * limit
  {
    total += value
  }
  total
}

fn all_positive(numbers: List[Int64]) -> Bool
  ensures result == (forall index in 0..numbers.length() => numbers[index] > 0)
{
  for index in 0..numbers.length()
    invariant forall earlier in 0..index => numbers[earlier] > 0
  {
    if numbers[index] <= 0 {
      return false
    }
  }
  true
}

test "loop invariants" {
  assert sum_below(4) == 6
  assert all_positive([1, 2]) && !all_positive([1, -2])
}
```

### Termination

**Every function terminates unless it declares `uses RunForever`.** Functions
using `RunForever` cannot declare a `time` cost and cannot be called in
specifications.

| Construct | Termination measure |
|---|---|
| `for` loop over a range or collection | Remaining elements |
| `for` loop over a `core.FiniteCursor` | `remaining()` |
| `while` loop starting with `<`, `<=`, `>`, or `>=` | Distance between the two sides |
| Structural recursion on a subvalue (`Expression.evaluate`) | Shrinking parameter |
| Loop or recursive function with `decreases m` | Non-negative integer `m` strictly decreasing each step |
| Generic loop or function with `decreases m when C` | `m` when `C` holds; otherwise requires `RunForever unless C` |

```strat
fn gcd(first: UInt64, second: UInt64) -> UInt64
  decreases second
{
  if second == 0 { first } else { gcd(second, first % second) }
}

fn first_power_of_two_above(limit: UInt64) -> UInt64
  requires limit <= UInt64.maximum / 2
{
  var power: UInt64 = 1
  while power <= limit
    invariant power >= 1
  {
    power *= 2
  }
  power
}

fn sum_popped(items: own List[UInt64]) -> UInt64 {
  var remaining = own items
  var total: UInt64 = 0
  while mut remaining.pop() is Some(value)
    decreases remaining.length()
  {
    total = total.saturating_add(value)
  }
  total
}

test "termination" {
  assert gcd(12, 18) == 6
  assert first_power_of_two_above(5) == 8
  assert sum_popped([2, 3, 5]) == 10
}
```

Without `invariant power >= 1`, `while power <= limit` fails with
`error[prover.termination]: This loop's measure may not decrease.`

### Testing, `todo`, and `echo`

- `test "name" { ... }` defines a test in any file of a module. `strat check`
  type-checks and proves tests like ordinary functions; tests calling panicking
  or diverging code declare `uses Panic` / `uses RunForever`.
- **Test files:** put a module's tests in files of its directory whose names
  end in `.tests.strat`: `json/json.tests.strat` beside `json/json.strat`, and
  a file per topic where one file grows long, such as `http/csrf.tests.strat`.
  A test file is a file of its module, so its tests can call private
  definitions, and the modules that only tests import stay out of the source
  files' `use` lines.
- `assert condition` fails the test when false (only valid in tests and proofs);
  subsequent lines in the test may rely on the asserted fact.
- **Deterministic caching:** A test whose `uses` names at most `Panic` and
  `RunForever` receives no real OS capabilities and is cached until code it
  reaches changes. A test naming any other capability (`test "..." uses Clock`)
  is *external*: it receives the real capability and is never cached.
- **Commands:** `strat test [PATH...]`, `--match TEXT`, `--release`.
  Default per-test time limit is 10 seconds (configurable under `[test]`).
- **`todo`** acts as a typed hole (expression, body, or type definition) that
  passes `strat check` so you can build top-down or debug a proof temporarily.
  The summary of `strat check` counts the holes, and `strat check --holes`
  lists each one: a value's type and the bindings in scope, or a proof's goal,
  its `ensures` to prove and its `requires` to assume. Tests reaching a `todo`
  (or an unfinished constant) report *incomplete*. `strat build` rejects any
  program whose `main` reaches a `todo` (including inside a `proof` or
  `theorem`).
- **`echo expression`** prints debug output for any type with source location
  (attached to test output or stderr) and returns the value unchanged. Wrap
  `echo` in parentheses when used as an operand (`cents + (echo cents / 10)`).
  `strat build` rejects reachable `echo` expressions.

```strat
fn price_with_tax(cents: UInt64) -> UInt64
  requires cents + cents / 10 <= UInt64.maximum
{
  cents + cents / 10
}

test "tax calculation" {
  assert price_with_tax(1000) == 1100
  assert price_with_tax(1005) == 1105
}
```

## 5. Error Handling and Capabilities

### Recoverable errors with `Result`

Strat has no exceptions. Recoverable failures return `Result[Value, Error]`,
typically with a custom sum type for `Error`:

```strat
type SettingError =
  | MissingEquals(line: String)
  | BadNumber(name: String, text: String)
  derives Equal

impl Display for SettingError {
  fn display(self, output: mut String) {
    match self {
      MissingEquals(line) => mut output.push("no `=` in `${line}`")
      BadNumber(name, text) => mut output.push("`${name}` is not a number: `${text}`")
    }
  }
}

type Setting(name: String, value: UInt64)
  derives Equal

fn parse_setting(line: String) -> Result[Setting, SettingError] {
  let parts = line.split_at_most("=", parts: 2)
  if parts.length() != 2 {
    return Err(SettingError.MissingEquals(line.copy()))
  }
  let name = parts[0].trim()
  let text = parts[1].trim()
  let value = UInt64.parse(text).map_error(fn(_) {
    SettingError.BadNumber(name: name.copy(), text: text.copy())
  })?
  Ok(Setting(name: name.copy(), value))
}

fn parse_settings(text: String) -> Result[List[Setting], SettingError] {
  var settings: List[Setting] = []
  for line in text.lines() {
    if line.trim().is_empty() {
      continue
    }
    mut settings.push(parse_setting(line)?)
  }
  Ok(own settings)
}

test "Result and ?" {
  assert parse_settings("retries = 3\n\ntimeout = 30") ==
    Ok([Setting(name: "retries", value: 3), Setting(name: "timeout", value: 30)])
  assert parse_settings("retries") == Err(SettingError.MissingEquals("retries"))
}
```

`?` returns an `Err` unchanged (no implicit conversion; mismatch is
`error[types.wrong_try]`). Convert errors explicitly with `map_error`, or
convert `Option` to `Result` with `option.ok_or(error)`. Key combinators:
`map`, `map_error`, `and_then`, `unwrap_or`, `ok`, `is_ok`, `is_err`.

### Unrecoverable errors with `Panic`

`unreachable` is a proof obligation: the facts on its path must prove it cannot
execute.

`Panic` is a capability: code can crash only if its signature declares
`uses Panic`. Panics cannot be caught (catching could expose broken invariants)
and exit with status 101 plus a stack trace.

- `option.expect(message)` / `result.expect(message)` declare
  `uses Panic unless self is Some(_)` / `Ok(_)`: callers that prove presence
  need no `Panic`. Standard checked operations (`List.remove_at`,
  `Duration.seconds`) use the same pattern.
- `Panic.crash(message)` diverges, so subsequent code may rely on the guarded
  condition being false.
- Indexing is still proven even under `uses Panic`; use `.get(i).expect(...)`
  to panic on an unproven index.

```strat
fn third(items: List[Int64]) -> Int64
  uses Panic
{
  items.get(2).expect("the list holds at least three items")
}

fn average(total: UInt64, count: UInt64) -> UInt64
  uses Panic
{
  if count == 0 {
    Panic.crash("average requires at least one sample")
  }
  total / count
}

test "Panic helpers" uses Panic {
  assert third([10, 20, 30]) == 30
  assert average(20, count: 4) == 5
}
```

| Situation | Approach |
|---|---|
| External input failure (user, file, network) | Return `Result` |
| Absent value as a normal case | Return `Option` |
| Rule that every valid value of a type satisfies | Type `invariant` |
| Precondition every caller must prove | `requires` |
| Fact already checked by an `if` | Nothing; the prover knows it |
| General operation serving both proving callers and panicking callers | `uses Panic unless condition` |
| Script or prototype where proving safety is deferred | `uses Panic`, `expect`, `Panic.crash` |

### Capabilities and `provide`

Every effect is a capability declared in `uses` and propagated up to `main`.
`main` receives real runtime implementations for its declared capabilities;
tests supply fakes via `provide impl { body }` (use `provide mut impl` when the
implementation mutates state; providing a type provides every capability it
implements). Providing an implementation requires any capabilities that the
implementation itself declares in `uses`.

| Capability | Purpose | Test fake |
|---|---|---|
| `Console` | Standard input, output, error | `console.CapturedConsole` |
| `FileRead`, `FileWrite` | Reading, writing, listing files | `files.MemoryFiles` |
| `Handles` | Using open OS handles | `files.MemoryFiles` (for files) |
| `NetworkClient`, `NetworkServer` | Outgoing/incoming network | `simulation.World` |
| `Clock` | Wall/monotonic time, sleeping | `time.FixedClock`, `time.ManualClock` |
| `Random` | OS randomness | `random.SeededRandom` |
| `Environment` | Env vars, cwd, platform | `environment.FixedEnvironment` |
| `Processes`, `Signals` | Subprocesses, OS signals | `simulation.World` |
| `Tasks` | `concurrent` tasks ([Chapter 9](#concurrent-code)) | `tasks.SeededTasks` |
| `Log` | Structured logging | `log.DiscardLog` |
| `Panic` | Crashing the process | None (uncatchable) |
| `RunForever` | Unproven termination | None |

`simulation.World` deterministically simulates files, networking, processes,
and clocks from a seed. Standard input in tests is empty unless a
`CapturedConsole` supplies input.

```strat
use standard.console
use standard.files
use standard.time

fn archive(name: String) -> Result[UInt64, SystemError]
  uses FileRead, FileWrite, Console
{
  let text = FileRead.read_text(files.Path.new(name))?
  FileWrite.write_text(files.Path.new("${name}.bak"), contents: text)?
  Console.print_line("archived ${name}")
  Ok(text.length())
}

fn stamp(message: String) -> String
  uses Clock
{
  "${Clock.now().unix_seconds()} ${message}"
}

test "providing fakes" uses RunForever {
  var disk = files.MemoryFiles.new().with_text(files.Path.new("notes.txt"), contents: "hello")
  var screen = console.CapturedConsole.new()
  let size = provide mut disk, mut screen {
    archive("notes.txt")
  }
  assert size == Ok(5)
  assert disk.text(files.Path.new("notes.txt.bak")) == Some("hello")
  assert screen.captured_output() == "archived notes.txt\n"
  let clock = time.FixedClock(time: Instant.from_unix_nanoseconds(1_700_000_000_000_000_000))
  assert (provide clock { stamp("started") }) == "1700000000 started"
}
```

`MemoryFiles` declares `uses RunForever` on its implementations, so tests
providing it declare `uses RunForever` while remaining deterministic and cached.

### Handles

A *handle* represents an OS resource (such as `FileReader` from
`FileRead.open`) and requires `Handles` to operate on. Handles are not
`Copyable` and are closed automatically on every exit path (closing never
fails):

```strat
use standard.files

fn count_lines(name: String) -> Result[UInt64, SystemError]
  uses FileRead, Handles, RunForever
{
  var reader = FileRead.open(files.Path.new(name))?
  var count: UInt64 = 0
  while mut reader.read_line()? is Some(_) {
    count = count.saturating_add(1)
  }
  Ok(count)
}

test "file handle" uses RunForever {
  var disk = files.MemoryFiles.new().with_text(files.Path.new("a.txt"), contents: "one\ntwo\n")
  let counted = provide mut disk {
    count_lines("a.txt")
  }
  assert counted == Ok(2)
}
```

### Custom and narrowing capabilities

Any type can implement a standard capability (for example, `impl capability Random for
LoadedDie`) or a user-defined `capability`. Capability declarations omit bodies
and `self`; implementations add `self` or `mut self`. Inside an implementation
that declares `uses Cap`, calling `Cap.method(...)` delegates to the next outer
provider (narrowing, like `files.FilesWithin`). Capability methods return once
and cannot retain views. Only standard capabilities have runtime defaults;
custom capabilities are provided in `main` or tests.

```strat
capability Inventory {
  fn count(item: String) -> UInt64
  fn take(item: String) -> Bool
}

type StockRoom(counts: Map[String, UInt64])

impl capability Inventory for StockRoom {
  fn count(self, item: String) -> UInt64 {
    self.counts.get(item).unwrap_or(0)
  }

  fn take(mut self, item: String) -> Bool {
    if self.counts.get(item) is Some(count) && count > 0 {
      self.counts[item.copy()] = count - 1
      true
    } else {
      false
    }
  }
}

type ReadOnly()

impl capability Inventory for ReadOnly
  uses Inventory
{
  fn count(self, item: String) -> UInt64 {
    Inventory.count(item)
  }

  fn take(self, item: String) -> Bool {
    false
  }
}

fn restock_report(item: String) -> String
  uses Inventory
{
  if Inventory.take(item) { "took ${item}" } else { "left: ${Inventory.count(item)}" }
}

test "custom and narrowing capability" {
  var room = StockRoom(counts: ["apple": 2])
  assert (provide mut room { restock_report("apple") }) == "took apple"
  assert (provide mut room { provide ReadOnly() { restock_report("apple") } }) == "left: 1"
}
```

## 6. Packages, Modules, and Collections

### Modules, paths, and visibility

- **Module:** every directory containing `.strat` files. All files in a
  directory share one namespace (file names have no semantic meaning). The
  directory with `strat.toml` is the package's root module (`geometry`);
  subdirectories extend the path (`geometry.measure`). A package's name may
  have several parts, and a path starts with all of them: the module
  `measure` of `acme.geometry` is `acme.geometry.measure`.
- **Imports (`use`):** `use geometry.measure` imports the module, never
  individual names; calls stay qualified as `measure.manhattan`. All paths
  start with a package name (no relative `super`/`self::`, no import aliases).
  Full paths work without `use`. A local variable shadows an imported module of
  the same name; importing two modules with the same final segment is an error;
  unused `use` warns; modules within a package may import cyclically.
- **Prelude:** built-in types, `Option`, `Result`, `List`, `Map`, `Set`,
  `String`, `ExitCode`, core traits (`Equal`, `Ordered`, etc.), and
  standard capabilities are in scope everywhere and cannot be redefined.
  The traits that give a type syntax (`core.Index`, `core.Iterable`,
  `core.Cursor`, `core.Add`, `list.FromElements`, `text.FromTemplate`, and
  the rest), `core.Range`, and `files.Path` are written with their module.

#### Visibility

| Keyword | Visible to |
|---|---|
| *(none)* | Current module (all files in directory); unused private definitions warn |
| `internal` | Entire package |
| `public` | All packages |
| `public opaque` | All packages can name the type, but only its package can see, construct, or match its fields |

Public signatures cannot mention private or internal types.

### Packages, capability grants, and projects

A package manifest (`strat.toml`) declares the package name (one or more
`lower_snake_case` parts joined by `.`, such as `app` or `acme.geometry`),
language version, and dependency capability grants:

```toml
[package]
name = "app"
strat = "0.1"

[dependencies]
geometry = ["Console"]
```

- A package with a root `main` is an executable; otherwise it is a library.
  `standard` is implicitly available to all packages.
- **Package names:** a dependency's name with `.` is written in quotes
  (`"acme.geometry" = []`). No package name in a build is a prefix of another,
  such as `acme.geometry` of `acme.geometry.extras`, since a path that starts
  with the longer name could then name a module of either package.
- **Capability grants:** each dependency entry lists the exact capabilities it
  may use (`geometry = []` restricts `geometry` to pure computation). Calling a
  dependency function that uses an ungranted capability fails with
  `error[capabilities.not_granted]`. No tool widens grants automatically. Unused
  dependencies warn.
- **Projects:** a parent `strat.toml` with `[project]` builds all child packages
  together and can configure `[test] time_limit = 10` and
  `[build] x86_64_level = "v2"` (`"v1"`..`"v4"`, default `"v3"`). A standalone
  package is its own single-package project.
- **Path packages:** the project's manifest gives the directory of a package
  outside the project in `[paths]`, relative to the manifest, such as
  `lexer = "../toolchain/lexer"`. Packages depend on a path package by name,
  as on a package of the project. `[paths]` lists every package outside the
  project that the build reaches, a path package's own dependencies
  included.

### Lists

`List[Element]` is a growable heap sequence. Empty literals require a type
annotation (`var names: List[String] = []`). Indexing (`numbers[1]`) and slices
(`numbers[1..3]`, `numbers[..2]`, `numbers[1..]`) are proven in bounds; `get`
returns `Option`.

| Loop form | Behavior |
|---|---|
| `for item in items` | Read-only view per element |
| `for item in mut items` | In-place `mut` element (cannot change length) |
| `for item in own items` | Moves elements out of the list |
| `for item in make_items()` | Moves elements out of a temporary list, with no keyword |
| `for index, item in items.enumerate()` | Index and view (tuple type) |
| `for item in items.reversed()` | Reverse order |

`core.Iterable` types (`List`, `Array`, ranges, `Map`) provide `map`, `filter`,
`filter_map`, `flat_map`, and `fold`. A callback passed to `map`/`filter` knows
only that its argument is an element of the collection (unless caller
`requires` bounds every element).

```strat
fn longest(names: own List[String]) -> Option[String] {
  var best: Option[String] = None
  for name in own names {
    match best {
      None => best = Some(own name)
      Some(current) => {
        if name.length() > current.length() {
          best = Some(own name)
        }
      }
    }
  }
  best
}

test "lists" {
  var numbers = [5, 3, 8]
  mut numbers.push(1)
  mut numbers.insert_at(0, item: 9)
  assert mut numbers.remove_at(1) == 5 && mut numbers.pop() == Some(1)
  assert numbers.sorted() == [3, 8, 9] && numbers[1..] == [3, 8]
  assert [1, 2, 3, 4].filter(fn(n) { n % 2 == 0 }) == [2, 4]
  assert ["1", "x", "3"].filter_map(fn(t) { Int64.parse(t).ok() }) == [1, 3]
  assert ["ab", "cde"].fold[UInt64](0, combine: fn(acc, w) {
    if w.length() > acc { w.length() } else { acc }
  }) == 3
  assert longest(["Ada", "Grace", "Alan"]) == Some("Grace") && longest([]) == None
}
```

### Strings

`String` is growable UTF-8 text. Slices such as `trim()` or `split()` return
`view String` (comparable directly with `String`; `.copy()` allocates a new
`String`).

- **String literals are static constants:** `let name = "Ada"` binds a view
  (zero allocation) and cannot be moved with `own`
  (`error[ownership.not_owned]`); pass `"Ada"` directly or `name.copy()` where
  an owned `String` is needed, or bind with `var`.
- **No `+` operator and no indexing:** build text with `"${...}"` interpolation
  or `mut text.push(...)` / `push_character`. `length()` is byte length; use
  `bytes()`, `characters()`, `graphemes()`, and `character_count()` for text
  units.
- **Escapes and raw strings:** `\n`, `\t`, `\r`, `\0`, `\\`, `\"`, `\${`,
  `\u{e9}`. Triple-quoted `"""..."""` raw strings ignore escapes and strip
  common leading indentation when multiline.
- **Parsing:** numeric types provide `parse` returning `Result`.

```strat
test "strings" {
  var text = "apples: "
  mut text.push("${3}")
  mut text.push_character(Character"!")
  assert text == "apples: 3!"
  let poem = """
    roses are red
    violets are blue
    """
  assert poem.lines().length() == 2 && """C:\path\to""".length() == 10
  assert "a,b,c".split(",").length() == 3 && "  hi  ".trim() == "hi"
  assert "naïve".length() == 6 && "naïve".character_count() == 5
  assert Int64.parse("-42") == Ok(-42) && UInt8.parse("300").is_err()
}
```

### Maps, sets, and `standard.collections`

`Map[Key, Value]` and `Set[Element]` preserve insertion order. Keys and set
elements require `Hash` (`derives Equal, Hash`). A lookup, insertion, or
removal hashes its key once and compares an expected constant number of
keys, averaged over the seed that the program draws when it starts; at
worst it compares every key.

- Empty map literal is `[:]`; non-empty is `["http": 80]`. `ports[key] = v`
  inserts/replaces; `ports[key]` requires proof of membership; `get` returns
  `Option`. `get_mut` returns `Option[mut Value]`; `update` mutates in place
  via a callback; `get_or_insert` returns `mut Value`. `for k, v in map` unpacks `map.Entry` tuple types;
  `keys()` and `values()` iterate one side.
- Set literals use `[1, 2]` when a `Set` type is expected.
- `standard.collections` also provides `Deque`, `Heap`, `SortedMap`,
  `SortedSet`, `BitSet`, and `LruCache`.

```strat
use standard.collections

fn count_words(text: String) -> Map[String, UInt64] {
  var counts: Map[String, UInt64] = [:]
  for word in text.split_whitespace() {
    mut counts.update(word.copy(), default: 0, change: fn(count) {
      count = count.saturating_add(1)
    })
  }
  counts
}

fn group_by_lowercase(words: List[String]) -> Map[String, List[String]] {
  var groups: Map[String, List[String]] = [:]
  for word in words {
    let key = word.to_lowercase()
    mut groups.get_or_insert(own key, default: []).push(word.copy())
  }
  groups
}

test "maps, sets, and deque" {
  assert count_words("the cat saw the dog").get("the") == Some(2)
  assert group_by_lowercase(["Ab", "ab"]).get("ab") == Some(["Ab", "ab"])
  var seen: Set[Int64] = [1, 2]
  mut seen.insert(3)
  mut seen.remove(1)
  assert seen.contains(3) && seen.length() == 2
  var queue: collections.Deque[String] = []
  mut queue.push_back("b")
  mut queue.push_front("a")
  assert mut queue.pop_front() == Some("a")
}
```

## 7. Generics, Traits, and Laws

### Generic functions, value parameters, and generic types

Type parameters go in brackets with optional trait bounds (`[Element: Ordered + Copyable]`).
The compiler infers type arguments at call sites or accepts explicit brackets
(`List[String].with_capacity(8)`). Generic code is monomorphized per
instantiation. Lowercase parameters (`[count: UInt64]`) are compile-time
`UInt64` value parameters usable in both bodies and contracts. Generic types
attach conditional method bounds directly on methods (`Pair[Value: Ordered].larger`):

```strat
fn largest[Element: Ordered + Copyable](items: List[Element]) -> Option[Element] {
  var best: Option[Element] = None
  for item in items {
    if best is Some(current) && current >= item {
      continue
    }
    best = Some(item.copy())
  }
  best
}

fn last_of[count: UInt64](values: Array[Int64, count]) -> Int64
  requires count > 0
{
  values[count - 1]
}

type Pair[Value](first: Value, second: Value)
  derives Equal

fn Pair[Value: Ordered].larger(self) -> view Value {
  if self.first >= self.second { self.first } else { self.second }
}

test "generics" {
  assert largest([3, 9, 4]) == Some(9) && largest(["b", "c", "a"]) == Some("c")
  let triple: Array[Int64, 3] = [1, 2, 3]
  assert last_of(triple) == 3
  assert Pair(first: 3, second: 8).larger() == 8
}
```

### Traits, `impl`, and coherence

- A `trait` declares required methods and optional *provided* methods (with
  bodies that an `impl` may override). Only non-overridable provided methods
  may declare default parameter values.
- Trait methods terminate by default unless declared `uses RunForever`.
- Supertraits use `:` (`trait Ordered: Equal`).
- **Orphan / coherence rules:** an `impl` must live in the module of the
  trait or the target type. Each type has at most one `impl` per trait.
- **Method lookup:** dot calls search the type's own methods, traits
  implemented in the target type's own module, prelude traits, traits in the
  current module, and traits in modules imported with `use` (along with their
  supertraits). Disambiguate colliding names with the trait
  (`Ordered.compare(first, second)`).

```strat
trait Summary {
  fn headline(self) -> String

  fn summarize(self) -> String {
    "Read more: ${self.headline()}"
  }
}

type Article(title: String, author: String)

impl Summary for Article {
  fn headline(self) -> String {
    "${self.title}, by ${self.author}"
  }
}

type Pair[Value](first: Value, second: Value)

impl Display for Pair[Value: Display] {
  fn display(self, output: mut String) {
    mut output.push("(${self.first}, ${self.second})")
  }
}

fn announce[Item: Summary](item: Item) -> String {
  "New! ${item.summarize()}"
}

test "traits and conditional impl" {
  assert announce(Article(title: "Strat", author: "Ada")) == "New! Read more: Strat, by Ada"
  assert "${Pair(first: 1, second: 2)}" == "(1, 2)"
}
```

### Standard traits, `derives`, operators, and associated types

| Trait | Provides | Implementation |
|---|---|---|
| `Equal` | `==`, `!=` | `derives` or manual |
| `Ordered` | `<`, `<=`, `>`, `>=`, `compare`, `max`, `min`, `clamp` | `derives` (requires `Equal`) or manual |
| `Encode` | `proof fn encoding`, the words that `hash` writes, where no unequal value's words start with another's | `derives Hash` writes it, or manual |
| `Hash` | `Map` key / `Set` element: `hash`, which writes the words of `encoding` | `derives` (requires `Equal`; writes `Encode` too) or manual |
| `Default` | `Type.default()` | `derives` or manual |
| `serialization.Serialize`, `Deserialize` | JSON, TOML, and other standard formats | `derives` or manual |
| `Display` | `"${...}"` via `fn display(self, output: mut String)` | Manual |
| `From[Source]`, `TryFrom[Source]` | `Type.from(v)`, `Type.try_from(v)` | Manual |
| `core.Add[R]`, `core.Subtract[R]`, `core.Multiply[R]`, `core.Divide[R]`, `core.Remainder[R]`, `core.Negate` | Arithmetic operators (`core.Add` uses `Panic unless add_is_defined`) | Manual |
| `core.Index`, `core.IndexMut`, `core.IndexAssign`, `core.Iterable`, `core.Cursor` | `[]` and `for` ([Chapter 11](#11-advanced-features)) | Manual |

`Copyable`, `Plain`, and `Storable` are compiler-assigned from fields (never
manually implemented). `derives` requires every field's type to implement the
trait.

Every method of `Equal`, `Ordered`, `Hash`, and `Default` states
`cost allocations == 0`, and the prover holds every `impl` to it, derived or
written. A type whose default allocates, such as one with the field default
`levels: List[Int64] = [1, 2]`, cannot implement `Default`.

Associated types (`type Output`, `type Key`) are chosen by each `impl`,
referenced in generic code as `Collection.Key`, and constrained in bounds as
`core.Cursor[Element = Int64]`.

```strat
use standard.core
use standard.json
use standard.serialization

type Account(owner: String, balance: Int64)
  derives Equal, serialization.Serialize, serialization.Deserialize

type Cents(amount: Int64)
  derives Equal, Hash, Ordered

impl core.Add[Cents] for Cents {
  type Output = Cents

  fn add_is_defined(self, right: Cents) -> Bool
    ensures result == (Int64.minimum <= self.amount + right.amount && self.amount + right.amount <= Int64.maximum)
    cost time O(1)
  {
    self.amount.checked_add(right.amount).is_some()
  }

  fn add(self, right: Cents) -> Cents
    uses Panic unless self.add_is_defined(right)
  {
    Cents(self.amount + right.amount)
  }
}

test "deriving and custom operators" {
  let account = Account(owner: "Ada", balance: 10)
  let decoded: Result[Account, json.Error] = json.decode(json.encode(account))
  assert decoded == Ok(own account)
  assert Cents(250) + Cents(100) == Cents(350) && Cents(1) < Cents(2)
}
```

### Laws

A `law` is a trait member with parameters, optional `requires` clauses, and a
specification as its body. The prover proves each law for every `impl` of the
trait. **It proves a law only from the contracts of the `impl`'s methods,
never from their bodies.** A law that the prover cannot prove is
`error[prover.law]`: "law `Trait.name` may not hold for `Type`". Code that
calls a trait method may assume the trait's laws, including through a generic
bound.

A derived `impl` needs no hand-written law proof. `derives` writes contracts
that discharge the laws, and for `Encode` it also writes the law proofs. The
prover checks what `derives` writes.

When the contracts are not enough, write a law proof, `proof law_name { ... }`,
as a member of the `impl`. A law proof has no parameter list. Its body names
the law's parameters, with the `impl`'s type substituted for `Self`. The body
calls theorems or asserts facts about those parameters. In the example, the
contracts of `Maximum` discharge both laws. From the contracts of `Flags`, the
solver reaches its step limit on the commutativity of `|`. The proof of
`commutative` for `Flags` therefore calls `or_is_commutative`, which asserts
the identity `by bit_vector`
([Chapter 10](#10-proof-engineering-and-cost-bounds)).

```strat
trait Combine: Equal + Storable {
  fn empty() -> Self
  fn combine(self, other: Self) -> Self

  law left_identity(value: Self) {
    Self.empty().combine(value) == value
  }

  law commutative(first: Self, second: Self) {
    first.combine(second) == second.combine(first)
  }
}

type Maximum(value: Int64)
  derives Equal

impl Combine for Maximum {
  fn empty() -> Maximum
    ensures result.value == Int64.minimum
  {
    Maximum(Int64.minimum)
  }

  fn combine(self, other: Maximum) -> Maximum
    ensures result.value >= self.value && result.value >= other.value
    ensures result.value == self.value || result.value == other.value
  {
    if self.value >= other.value { self } else { other }
  }
}

type Flags(bits: UInt64)
  derives Equal

impl Combine for Flags {
  fn empty() -> Flags
    ensures result.bits == 0
  {
    Flags(0)
  }

  fn combine(self, other: Flags) -> Flags
    ensures result.bits == (self.bits | other.bits)
  {
    Flags(self.bits | other.bits)
  }

  proof commutative {
    or_is_commutative(first.bits, second: second.bits)
  }
}

theorem or_is_commutative(first: UInt64, second: UInt64)
  ensures (first | second) == (second | first)
{
  assert (first | second) == (second | first) by bit_vector
}

fn combine_all[Item: Combine](items: List[Item]) -> Item {
  var total = Item.empty()
  for item in items {
    total = total.combine(item)
  }
  total
}

test "trait laws" {
  assert combine_all([Maximum(3), Maximum(7)]) == Maximum(7)
  assert combine_all([Flags(0b01), Flags(0b10)]) == Flags(0b11)
}
```

Strat has no trait objects (`dyn Trait` / interfaces). For heterogeneous
collections, wrap concrete types in a sum type and implement the trait on the
sum type via `match`.

## 8. Lambdas and Function Types

### Lambdas and function types

- `fn(x) { expr }` writes a lambda (always passed inside call parentheses).
- Parameter types flow outside-in from the call site; standalone lambdas must
  annotate parameters (`let halve = fn(x: Int64) { x / 2 }`). Return types are
  inferred from the body.
- Lambdas capture variables from their enclosing scope **read-only**
  (`error[types.not_assignable]` on mutating a capture) unless the lambda
  lists them in `modifies`: `fn(item) modifies total { total += item }`. Such
  a lambda is passed only to a parameter whose type says `modifies captures`,
  which the callee calls sequentially. A lambda parameter may be `mut`
  when the expected function type allows it.
- A read-only capture borrows only the fields that the lambda's body reads. The
  other fields of the variable can be moved or mutated while the lambda is in
  use, as `Readings.trim` does below. Reading an element borrows its whole
  collection, and matching a value borrows the whole value. A specification in
  the lambda borrows nothing: it refers to the values that the variables had
  when the lambda was created.
- Capabilities are inferred from the lambda body. `return` and `?` exit the
  lambda, not the enclosing function; `break`/`continue` cannot target outer
  loops.
- Clauses on function types go inside parentheses; a function type with no
  `uses` accepts only pure terminating functions. Named functions pass as
  values wherever their signature fits.

| Function type | Accepts |
|---|---|
| `fn(Int64) -> Int64` | Pure, terminating function |
| `(fn(String) uses Console)` | Function using `Console` |
| `(fn(String) uses RunForever)` | Potentially diverging function |
| `(fn(Item) uses generic Granted)` | Callback with polymorphic capabilities |
| `(fn(Item) modifies captures)` | Callback that may modify the variables it captured |
| `(fn(Int64) -> Bool cost time O(1))` | Constant-time predicate |
| `(fn(x: E) -> Out requires P ensures Q)` | Callback with contract clauses |

```strat
type Readings(values: List[Int64], limit: Int64)

fn Readings.trim(mut self) {
  mut self.values.retain(fn(value) { value < self.limit })
}

test "a lambda reads one field while the call mutates another" {
  var readings = Readings(values: [5, 1, 9, 2], limit: 5)
  mut readings.trim()
  assert readings.values == [1, 2]
}
```

### Capability parameters and callback contracts

- **`uses generic Granted`** declares a capability parameter instantiated from
  the passed callback's effects (every `generic Granted` in the same signature
  refers to the same set). Because `RunForever` is a capability, higher-order
  functions get *polymorphic termination* automatically.
- **Callback contracts:** a function-typed parameter can declare `requires` and
  `ensures`, and the enclosing function's `ensures` can reference a callback's
  postcondition relation via `callback.ensures(input, output)` (use a direct
  call `callback(input)` in specifications only when `callback` is pure).
  Lambdas have no explicit contract clauses; their body is their contract.
- **Returning and storing functions:** a capturing lambda is a view of its
  enclosing scope and cannot escape (`error[ownership.view_escapes]`). A
  non-capturing lambda can be returned or stored. Function parameters are
  callable only; parameters declared `own` can be stored and accept only
  non-capturing functions.

```strat
use standard.console

fn visit_all[Item](items: List[Item], visit: (fn(Item) uses generic Granted))
  uses generic Granted
{
  for item in items {
    visit(item)
  }
}

fn pick(
  items: List[UInt8],
  choose: (fn(count: UInt64) -> UInt64 uses generic Granted requires count > 0 ensures result < count),
) -> UInt8
  uses generic Granted
  requires items.length() > 0
{
  items[choose(items.length())]
}

fn mapped(value: Option[Int64], transform: (fn(Int64) -> Int64 uses generic Granted)) -> Option[Int64]
  uses generic Granted
  ensures match value {
    Some(inner) => result is Some(output) && transform.ensures(inner, output)
    None => result is None
  }
{
  match value {
    Some(inner) => Some(transform(inner))
    None => None
  }
}

fn halved(value: Option[Int64]) -> Option[Int64]
  ensures match value {
    Some(inner) => result is Some(half) && half == inner / 2
    None => result is None
  }
{
  mapped(value, transform: fn(inner) { inner / 2 })
}

fn parity_check() -> fn(Int64) -> Bool {
  fn(value) { value % 2 == 0 }
}

test "lambdas, capability parameters, and callback contracts" {
  var screen = console.CapturedConsole.new()
  provide mut screen {
    visit_all(["a", "b"], visit: fn(name) { Console.print_line(name) })
  }
  assert screen.captured_output() == "a\nb\n"
  assert pick([1, 2, 3], choose: fn(count) { count - 1 }) == 3
  assert halved(Some(4)) == Some(2)
  let is_even = parity_check()
  assert is_even(42)
}
```

## 9. Concurrency

`concurrent { ... }` runs each statement in the block as a task and joins at
block exit; `let` bindings in branches stay in scope afterward.
`concurrent for` runs each iteration as a task. Both use `Tasks`, which the
enclosing function declares with `uses` or a `provide` around them gives, as
`tasks.SeededTasks` does in tests. Both enforce the ownership rules of
[Chapter 2](#2-ownership-and-views), preventing data races
(`error[ownership.data_race]` if one branch mutates a place another branch
reads or mutates).

Branches may use the enclosing function's capabilities and may exit early
(`?`, `return`, `break`), which cancels all sibling tasks and waits for them to
finish before leaving. Blocking capability calls in a cancelled task return
immediately (`Err(SystemError.Cancelled)`, `None`, or `Unit`);
`Tasks.cancelled()` checks cancellation directly.

- **`tasks.SeededTasks.new(seed)`** schedules tasks deterministically in tests
  (panicking on deadlock and looping without a measure, so tests providing it
  declare `uses Panic, RunForever`).
- **`standard.tasks` primitives:** `Channel` (message passing; `send`/`receive`
  use `RunForever`), `Cell` (synchronized value; terminates), `Counter`
  (atomic-like counter; terminates), `Limiter` (concurrency cap), and `Pool`
  (resource reuse).
- **Shared `mut` capabilities:** a capability provided `mut` to `Tasks` code
  serializes calls with a lock and forbids effectful callbacks, preventing
  deadlock. Read-only capabilities need no lock.

```strat
use standard.files
use standard.tasks

fn same_contents(first: String, second: String) -> Result[Bool, SystemError]
  uses Tasks, FileRead
{
  concurrent {
    let one = FileRead.read_text(files.Path.new(first))?
    let two = FileRead.read_text(files.Path.new(second))?
  }
  Ok(one == two)
}

fn produce_and_consume() -> List[Int64]
  uses Tasks, RunForever
{
  let channel: tasks.Channel[Int64] = tasks.Channel.new()
  concurrent {
    {
      for number in 1..=3 {
        if channel.send(number) is Err(_) {
          break
        }
      }
      channel.close()
    }
    let received = {
      var numbers: List[Int64] = []
      while channel.receive() is Some(number) {
        mut numbers.push(number)
      }
      own numbers
    }
  }
  received
}

test "concurrent reads and channels" uses Panic, RunForever {
  var disk = files.MemoryFiles.new()
    .with_text(files.Path.new("a"), contents: "abc")
    .with_text(files.Path.new("b"), contents: "de")
  assert (provide mut disk, tasks.SeededTasks.new(1) { same_contents("a", second: "b") }) == Ok(false)
  assert (provide tasks.SeededTasks.new(7) { produce_and_consume() }) == [1, 2, 3]
}
```

## 10. Proof Engineering and Cost Bounds

### Specifications

Clauses, invariants, laws, and proofs use Strat's specification language:

| Form | Meaning |
|---|---|
| `forall i in 0..n => P(i)` | Universal quantifier over a range or collection (also executable in code) |
| `exists x in xs => P(x)` | Existential quantifier over a range or collection (also executable in code) |
| `forall x: Int64 => P(x)` | Universal quantifier over a type (specifications only) |
| `A ==> B` | Logical implication |
| `old(expr)` | Entry value of `expr` in `ensures` |
| `identical(a, b)` | Value identity for any type |
| `xs.model()` | Mathematical `Sequence`, `FiniteSet`, or `FiniteMap` view of a collection |

Arithmetic in specifications uses exact `Integer` (no overflow, mixed integer
comparisons allowed). Only `proof fn` declarations and pure terminating
functions (or capability-polymorphic functions given a pure callback) may appear
in specifications.

### Proof functions

A `proof fn` is a specification-only function that is never compiled. Its body
is a specification (with exact `Integer` arithmetic, type-domain quantifiers,
and proof-only types such as `Integer`, `Sequence`, `FiniteSet`, and
`FiniteMap`). A `proof fn` can be called or used as a value only in
specifications and proofs.

| Declaration | Compiled | Body | Use for |
|---|---|---|---|
| Pure `fn` | Yes | Runtime code | Computations called at runtime and in specifications |
| `proof fn` | No | Specification | Specification predicates, mathematical helpers over runtime or proof-only types, and specification trait methods such as `core.Model.model` and `Encode.encoding` |
| `theorem` | No | Proof | Lemmas that establish an `ensures` postcondition from `requires` preconditions, including proofs by induction |

A `proof fn` may accept and return runtime types, proof-only types, or both.
Plain `fn` declarations, `let` constants, and `type` fields cannot mention
proof-only types, and runtime code cannot call a `proof fn` or use one as a
value (`error[types.proof_only]`).

A `proof fn` may also be a method on a type, a trait, or an `impl`. A trait
method and its `impl` method must agree on `proof fn`: `core.Model.model` and
`Encode.encoding` are `proof fn` methods, so their implementations are declared
with `proof fn`.

```strat
use standard.core

type BoundedCounter(value: UInt64, limit: UInt64)
  invariant self.value <= self.limit

impl core.Model for BoundedCounter {
  type Value = Integer

  proof fn model(self) -> Integer
    ensures result == self.value
  {
    self.value
  }
}

proof fn is_sorted(items: List[Int64]) -> Bool
  ensures result == (forall index in 0..items.length() =>
    index == 0 || items[index - 1] <= items[index])
{
  forall index in 0..items.length() =>
    index == 0 || items[index - 1] <= items[index]
}

fn BoundedCounter.increment(mut self)
  requires self.value < self.limit
  ensures self.model() == old(self.model()) + 1
{
  self.value += 1
}

fn ordered_pair(first: Int64, second: Int64) -> List[Int64]
  ensures is_sorted(result)
{
  if first <= second {
    [first, second]
  } else {
    [second, first]
  }
}

test "proof functions" {
  var counter = BoundedCounter(value: 0, limit: 3)
  mut counter.increment()
  assert counter.value == 1
  assert ordered_pair(5, 2) == [2, 5]
}
```

### Cost bounds

A `cost` clause proves resource bounds from the body and callees' `cost`
clauses (any function called from a cost-bounded function must also state a
`cost` clause). Bounds may use parameters, fields, pure methods, `log(n)`
(smallest integer >= log₂(n + 1), with `log(0) == 0`), `power(base, exp)`, and
`time(callback)`.

| Clause | Guarantee |
|---|---|
| `cost time O(f)` | At most `c * f + d` steps for constants `c`, `d` |
| `cost allocations == 0` | Zero heap allocations |
| `cost allocated_bytes <= n` | At most `n` bytes allocated |
| `cost calls(visit) == items.length()` | Exact callback invocation count |
| `cost amortized time O(1)` | Amortized bound, only on a method of a type that declares `cost potential` (as on `List.push`) |

Without a loop `cost` clause, the prover multiplies the loop's iteration bound
by a single-iteration bound. Add a loop `cost` clause (stating cumulative cost
so far, verified on entry, per iteration, and on exit) when that estimate is
too loose (such as halving loops) or varies per iteration (nested loops over
`visited`). Loop `cost` clauses are never `amortized`. Callers count an
amortized bound as an ordinary `O(...)` bound. A function that calls
`List.push` once per item states plain `cost time O(items.length())`.

```strat
fn halvings(value: UInt64) -> UInt64
  cost time O(log(value))
{
  var remaining = value
  var count: UInt64 = 0
  while remaining > 0
    invariant count + remaining <= value
    decreases remaining
    cost time O(log(value) - log(remaining))
  {
    remaining = remaining / 2
    count += 1
  }
  count
}

fn count_cells(rows: List[List[Int64]]) -> UInt64
  cost time O(rows.length() + rows.model().sum(fn(cells) { cells.length() }))
{
  var count: UInt64 = 0
  for row in rows
    cost time O(visited.length() + visited.sum(fn(cells) { cells.length() }))
  {
    for _ in row {
      count = count.saturating_add(1)
    }
  }
  count
}

test "cost bounds" {
  assert halvings(0) == 0 && halvings(12) == 4
  assert count_cells([[1, 2], [], [3, 4, 5]]) == 5
}
```

### Theorems, `proof` blocks, `by bit_vector`, and `by evaluation`

- **`theorem`**: a ghost lemma (`requires` assumptions, `ensures` conclusions,
  no compiled code). A recursive theorem with `decreases` proves by induction;
  calling a theorem inside `assert forall i in ... => { ... }` instantiates it
  quantified over elements.
- **`proof { ... }`**: erased block inside a function containing theorem calls
  and statically proven `assert`s.
- **`assert cond by bit_vector`**: proves bitwise integer/boolean identities
  with Z3's bit-vector theory (include any needed surrounding hypotheses).
- **`assert cond by evaluation`**: evaluates a pure compile-time constant
  expression during `strat check` and makes the verified fact available to the
  prover (useful for compile-time lookup tables; prefer `ensures` for ordinary
  functions).

```strat
theorem power_of_two_exceeds(exponent: UInt64)
  ensures power(2, exponent) > exponent
  decreases exponent
{
  if exponent > 0 {
    power_of_two_exceeds(exponent - 1)
  }
}

theorem powers_exceed(exponents: view List[UInt64])
  ensures forall i in 0..exponents.length() => power(2, exponents[i]) > exponents[i]
{
  assert forall i in 0..exponents.length() => {
    power_of_two_exceeds(exponents[i])
    power(2, exponents[i]) > exponents[i]
  }
}

fn low_bit(value: UInt64) -> UInt64
  ensures result == value % 2
{
  proof {
    assert (value & 1) == value % 2 by bit_vector
  }
  value & 1
}

fn count_bits(nibble: UInt64) -> UInt64 {
  var value = nibble
  var bits: UInt64 = 0
  while value > 0
    decreases value
  {
    bits = bits.saturating_add(value & 1)
    value = value >> 1
  }
  bits
}

fn build_nibble_bits() -> List[UInt64] {
  var table: List[UInt64] = []
  for nibble in 0..16 {
    mut table.push(count_bits(nibble))
  }
  table
}

let nibble_bits: List[UInt64] = build_nibble_bits()

fn nibble_popcount(nibble: UInt64) -> UInt64
  requires nibble < 16
  ensures result <= 4
{
  proof {
    assert nibble_bits.length() == 16 by evaluation
    assert forall index in 0..16 => nibble_bits[index] <= 4 by evaluation
  }
  nibble_bits[nibble]
}

fn capacity_exceeds_bits(bits: UInt64) -> UInt64
  ensures result == bits
  ensures power(2, result) > bits
{
  proof {
    power_of_two_exceeds(bits)
  }
  bits
}

test "theorems, bit_vector, and evaluation" {
  assert capacity_exceeds_bits(10) == 10
  assert low_bit(7) == 1
  assert nibble_popcount(0b1011) == 3
}
```

### Troubleshooting failed proofs

The prover never guesses; it relies solely on `requires`, enclosing `if`
conditions, callee `ensures`, type invariants, and loop invariants.

| Diagnostic | Remedy |
|---|---|
| `"may not hold"` / `"may overflow"` (no solver limit) | Missing fact: add `requires`, an `if`, checked/saturating arithmetic, a callee `ensures`, or a loop `invariant` |
| `"This fails every time the code reaches it"` | Path assumptions refute the goal; fix the code or prove the path unreachable |
| `"The solver reached its step limit"` | Split reasoning with intermediate `assert`s in a `proof` block or a `theorem` |
| `ensures` fails at a `return` / `requires` fails at a call | Inspect the note pointing to the failing clause and strengthen the missing path fact |
| `forall` fails despite a per-element theorem | Instantiate the theorem inside `assert forall i in ... => { lemma(x[i]); prop }` |

## 11. Advanced Features

### Cursors

A *cursor* yields owned values one at a time via `core.Cursor` (`type Element`,
associated capability set `capability Uses`, `fn next(mut self) ->
Option[Self.Element] uses Self.Uses`). Implementing `core.FiniteCursor`
(`remaining()`) proves that `for` loops and provided terminal methods terminate without
`RunForever`.

- Provided methods: `to_list`, `count`, `last`, `fold`, `find` (declare
  `uses Self.Uses, RunForever unless Self: core.FiniteCursor`) and chainable
  adapters `skip`, `take`, `step_by`, `chain`, `zip`, `enumerate`, `peekable`.
  `take` is always a `core.FiniteCursor`; `skip`, `step_by`, `enumerate`, and `zip`
  preserve finiteness (`zip` from its first cursor); `chain` and `peekable`
  yield plain `core.Cursor`.
- `core.IntoCursor` (`items.cursor()`) yields an owning finite cursor used by
  `for item in own items`.

```strat
use standard.core

type Countdown(left: UInt64)

impl core.Cursor for Countdown {
  type Element = UInt64

  fn next(mut self) -> Option[UInt64]
    ensures (result is Some(_)) ==> self.left < old(self.left)
  {
    if self.left == 0 {
      return None
    }
    self.left -= 1
    Some(self.left)
  }
}

impl core.FiniteCursor for Countdown {
  fn remaining(self) -> UInt64
    ensures result == self.left
  {
    self.left
  }
}

test "cursors" {
  assert Countdown(left: 5).take(2).to_list() == [4, 3]
  assert Countdown(left: 5).skip(3).to_list() == [1, 0]
  assert Countdown(left: 4).count() == 4
}
```

### Indexing and looping over custom types

| Syntax | Trait | Key methods |
|---|---|---|
| `for x in xs` | `core.Iterable` | `count(self) -> UInt64`, `element(self, position: UInt64) -> view Element` |
| `for x in mut xs` | `core.IterableMut` | `element_mut(mut self, position: UInt64) -> mut Element` |
| `for x in own xs` | `core.IntoCursor` | `cursor(own self)` |
| `xs[k]` | `core.Index` / `core.IndexMut` | `contains_key(self, key)`, `at(self, key) -> view Output`, `at_mut(mut self, key) -> mut Output` |
| `xs[k] = v` | `core.IndexAssign` | Insert/update entry (as on `Map`) |

`core.Iterable` automatically provides `map`, `filter`, and `fold`. Both
`contains_key` and `count` need `ensures` so `at` and `element` can prove
bounds. A `Bool` is `Plain`, so `at` and `element` return `Bool`, which is
`view Bool`.

```strat
use standard.core

type Board(cells: List[Bool])

impl core.Index for Board {
  type Key = UInt64
  type Output = Bool

  fn contains_key(self, key: UInt64) -> Bool
    ensures result == (key < self.cells.length())
    cost time O(1)
  {
    key < self.cells.length()
  }

  fn at(self, key: UInt64) -> Bool
    requires key < self.cells.length()
  {
    self.cells[key]
  }
}

impl core.Iterable for Board {
  type Element = Bool

  fn count(self) -> UInt64
    ensures result == self.cells.length()
  {
    self.cells.length()
  }

  fn element(self, position: UInt64) -> Bool {
    self.cells[position]
  }
}

test "custom Index and Iterable" {
  let board = Board(cells: [true, false, true])
  assert board[2]
  var total: UInt64 = 0
  for cell in board
    invariant total <= visited.length()
  {
    if cell { total += 1 }
  }
  assert total == 2
}
```

### Returning mutable borrows

Write `-> mut T` (or a finite wrapper such as `-> Option[mut T]` or
`-> (mut A, mut B)`) to return exclusive mutable access to a place inside one
or more `mut` parameters. Callers can mutate the result directly or bind it
with `let`. In `ensures`, `result` denotes the initial value of the borrowed
place, `final(result)` (or `final(v)` for a destructured binding `v: mut T`)
denotes its value when the borrow ends, and `self` denotes the post-borrow-end
state.

```strat
type Item(name: String, count: UInt64)
type Shelf(items: List[Item])

fn Shelf.first_item(mut self) -> mut Item
  requires self.items.length() > 0
  ensures self.items.length() == old(self.items.length())
{
  mut self.items[0]
}

test "returning a mutable borrow" {
  var shelf = Shelf(items: [Item(name: "pen", count: 1)])
  let item = mut shelf.first_item()
  item.count = 5
  assert shelf.items[0].count == 5
}
```

### Tagged templates

Tagging a string literal with a type (`Tag"..."`) validates the literal at
compile time and constructs a `Tag` value (and can be used in constants).
Standard tags: `regex.Regex`, `html.Html` (auto-escapes interpolations),
`url.Url`, `json.Value`, `files.Glob`, `processes.Command`, `http.Route`,
`time.Layout`, `Character`, and `UInt8`. Define custom tags by implementing
`text.FromTemplate` (`is_valid_template`, `type Interpolation`,
`from_template`; see `strat show text.FromTemplate`).

```strat
use standard.html
use standard.regex

fn greeting_page(name: own String) -> html.Html {
  html.Html"<p>Hello, ${own name}</p>"
}

test "tagged templates" {
  let word = regex.Regex"[a-z]+"
  assert word.is_full_match("strat") && !word.is_full_match("Strat")
  assert greeting_page("<script>").text() == "<p>Hello, &lt;script&gt;</p>"
}
```

## Appendix A: Keywords

Reserved everywhere:

```text
assert break concurrent continue echo else exists false fn for forall if in is
let match mut own proof provide public return self Self todo true unreachable
use var view while with
```

Reserved for future use (compile error if written):

```text
async await defer unsafe
```

Contextual keywords (ordinary identifiers elsewhere):

| Words | Meaning |
|---|---|
| `amortized`, `expected`, `time`, `allocations`, `allocated_bytes`, `calls`, `O`, `potential` | `cost` clauses |
| `result` | Return value in `ensures` and `cost` |
| `old(expr)` | Entry value in specifications |
| `identical(a, b)` | Value identity in specifications |
| `visited` | Prior elements/indexes in loop clauses |
| `final(result)` | Lent value on lend exit in `ensures` |
| `log(n)`, `power(base, exp)` | Exact integer functions in specifications |
| `by bit_vector`, `by evaluation` | Proof strategy after `assert` |
| `generic` | Capability parameter prefix in `uses` |
| `tuple` | Before `type`, to declare a tuple type |

## Appendix B: Operators

From tightest to loosest binding:

| Operators | Meaning |
|---|---|
| `.field`, `.method()`, `[index]`, `(args)`, `?`, `with (...)` | Access, call, error propagation, record update |
| `-a`, `!a`, `~a`, `mut place`, `own place` | Unary negation, logical/bitwise not, modes |
| `*`, `/`, `%` | Multiply, divide toward zero, remainder with LHS sign |
| `+`, `-` | Add, subtract |
| `..`, `..=` | Exclusive and inclusive ranges |
| `==`, `!=`, `<`, `<=`, `>`, `>=`, `is` | Comparisons and pattern test |
| `&&`, `\|\|` | Short-circuit logical and / or (do not mix without parens) |
| `==>` | Logical implication |

- **Precedence is a partial order:** bitwise ops (`&`, `|`, `^`, `<<`, `>>`)
  combine only with themselves; `&&`/`||` do not mix; comparisons, `is`,
  ranges, and `==>` do not chain. Parenthesize explicitly.
- Compound assignments (`+=`, `-=`, `*=`, `/=`, `%=`, `&=`, `|=`, `^=`, `<<=`,
  `>>=`) are statements.
- Rejected sequences from other languages: `//`, `/*`, `#`, `;`, `'`, `` ` ``,
  `@`, `++`, `--`, `===`, `!==`.

## Appendix C: The strat Command

| Command | Effect |
|---|---|
| `strat new NAME` | Create package `NAME` in a new directory |
| `strat check [--holes]` | Report all diagnostics for the project and dependencies; prove the code once it has no errors; count the `todo` holes (`--holes` lists each with its type or goal and the bindings in scope) |
| `strat test [PATH...]` | Check and run uncached tests (`--match TEXT`, `--release`) |
| `strat run [--release] [ARG...]` | Build and run (use `--` before args starting with `-`) |
| `strat build [-o PATH] [--dev]` | Release build; rejects reachable `todo` or `echo` |
| `strat install [DIRECTORY]` | Release build installed into `~/.strat/bin` (`--root DIRECTORY`, `--name NAME`) |
| `strat show PATH...` | Print signatures (`--body` includes implementations) |

- Every command accepts `-C DIRECTORY`, and every command but `new` accepts
  `--json` and `--skip-proofs`. Exit codes: `0` (ok), `1` (code error), `2`
  (invocation/tool error).
- A command writes a table of its steps to stderr: for each step, the items
  it computed, the items it reused from the code database or the object
  cache, and the time it took. On a terminal, the running step is redrawn as
  it advances; elsewhere, as in CI, each step's row is written once it ends.
  `--json` writes no table.
- `STRAT_CC` and `STRAT_Z3` override the C compiler and Z3 paths.
  `STRAT_CFLAGS` adds arguments to every compile and link of C. It splits
  into arguments as a POSIX shell splits words, without expansion: blanks
  separate arguments, single quotes keep every character, double quotes keep
  every character but read `\"` and `\\` as `"` and `\`, and a backslash
  outside quotes keeps the next character. Release
  builds include debug line tables and frame pointers; x86-64 CPU level is set
  under `[build]` ([Chapter 6](#packages-capability-grants-and-projects)).
- Useful `strat show` queries: `strat show List`, `strat show String.split`,
  `strat show Console`, `strat show standard.json`,
  `strat show FixedWidthInteger`, `strat show Int64.checked_add`. Show one
  standard module at a time rather than all of `standard`.

## Appendix D: The Standard Library

Import with `use standard.name`, then reference `name.Item`.

| Module | Contents |
|---|---|
| `arguments` | CLI parser (flags, values, subcommands, help) |
| `base32`, `base64`, `hex` | Byte/text encodings |
| `binary` | Big/little-endian binary codecs |
| `checksum` | CRC, Adler, xxHash |
| `collections` | `Deque`, `Heap`, `SortedMap`, `SortedSet`, `BitSet`, `LruCache` |
| `compression` | Data compression/decompression |
| `console` | `CapturedConsole`, terminal styles, secret input |
| `core` | `Range`, and the traits that give a type syntax: `Index`, `IndexMut`, `IndexAssign`, `Iterable`, `IterableMut`, `Cursor`, `FiniteCursor`, `IntoCursor`, `Model`, and the arithmetic traits |
| `cron` | Cron schedule parsing and execution |
| `cryptography` | Hashing, MACs, ciphers, signatures, key agreement |
| `csv` | CSV reader/writer |
| `cursors` | `Skip`, `Take`, `Zip`, `Chain`, `Enumerate`, `Peekable`, `StepBy` |
| `der`, `x509`, `jwk`, `jwt` | Certificates, keys, tokens |
| `environment` | `FixedEnvironment`, platform/architecture/standard directories |
| `files` | `Path`, `MemoryFiles`, `FilesWithin`, file handles, metadata, globs, file helpers |
| `graph` | `strongly_connected_components` of the directed graph reachable from a list of roots |
| `html` | `Html` template, escaping, sanitizing |
| `http` | HTTP client/server, routes, cookies, forms, CORS, CSRF |
| `json` | JSON parse/encode/decode, `json.Value` template |
| `list`, `map`, `set` | Prelude collections `List`, `Map`, `Set`; `list.FromElements` and `map.FromEntries` for literals |
| `log` | Structured logging, `ConsoleLog`, `DiscardLog` |
| `mail` | SMTP client |
| `math` | `BigInteger`, `Decimal`, statistics (`mean`, `median`) |
| `metrics` | Counters, gauges, histograms |
| `network` | TCP/UDP sockets, listeners, IP addresses |
| `otp`, `password` | OTPs and password hashing |
| `processes` | Subprocesses, `Command` template |
| `random` | `below`, random bytes, `Generator`, `SeededRandom` |
| `regex` | `Regex` template and matching |
| `serialization` | Shared `Serialize` and `Deserialize` traits |
| `simulation` | `World` deterministic full-machine test simulator |
| `specification` | `Sequence`, `FiniteSet`, `FiniteMap` |
| `streams` | Buffered handle readers/writers |
| `tasks` | `Channel`, `Cell`, `Counter`, `Limiter`, `Pool`, `SeededTasks`, `with_timeout` |
| `text` | `String`, `Parse`, `FromTemplate`, `Template` |
| `time` | `Instant`, `Duration`, dates, time zones, layouts, `FixedClock`, `ManualClock` |
| `tls` | TLS client/server |
| `toml` | TOML parse/encode/decode, each key's line and column (`parse_document`) |
| `trace` | Distributed tracing context |
| `unicode` | Categories, the identifier properties `XID_Start` and `XID_Continue`, `Bidi_Control`, normalization, case folding, display width |
| `url` | URL parsing/building, `Url` template |
| `uuid` | Random, time-ordered, and name-based UUIDs |
