# Truss Language Specification

This document defines the Truss language: its grammar, and the rules that
decide a program's semantics and whether it compiles. [DESIGN.md](DESIGN.md)
gives the reasons for these rules.

## Contents

- [Notation](#notation)
- [Source files](#source-files)
- [Lexical elements](#lexical-elements): [Names](#names), [Keywords](#keywords), [Number literals](#number-literals), [String literals](#string-literals), [Punctuation](#punctuation), [Rejected sequences](#rejected-sequences), [Line breaks](#line-breaks)
- [Files and definitions](#files-and-definitions): [Scope](#scope)
- [Types](#types): [Built-in types](#built-in-types), [Type definitions](#type-definitions), [Tuple types](#tuple-types), [Recursive types](#recursive-types), [Type expressions](#type-expressions), [Generic parameters](#generic-parameters), [Invariants](#invariants)
- [Values and ownership](#values-and-ownership): [Parameter modes](#parameter-modes), [Copying](#copying), [Views](#views)
- [Constants](#constants)
- [Functions](#functions): [Calls and arguments](#calls-and-arguments), [Explicit type arguments](#explicit-type-arguments), [Clauses](#clauses), [Conditions](#conditions), [Changed parts](#changed-parts), [Termination](#termination), [Cost clauses](#cost-clauses), [Function types](#function-types), [Capability parameters](#capability-parameters), [Callback contracts](#callback-contracts)
- [Methods](#methods): [Lending methods](#lending-methods), [Cursors](#cursors)
- [Statements and blocks](#statements-and-blocks): [Patterns](#patterns), [`match`](#match), [`is`](#is), [`let ... else`](#let--else), [Updating records](#updating-records), [Lambdas](#lambdas), [Errors](#errors), [Loops](#loops), [Ranges](#ranges), [Collection literals](#collection-literals), [Indexing](#indexing)
- [Expressions](#expressions): [Operators](#operators), [Integers](#integers), [Floats](#floats)
- [Failure](#failure)
- [Capabilities](#capabilities): [Standard capabilities](#standard-capabilities), [Handles](#handles), [main](#main)
- [Parallelism](#parallelism)
- [Concurrency](#concurrency): [Shared state](#shared-state)
- [Strings](#strings): [Tagged templates](#tagged-templates)
- [Traits and laws](#traits-and-laws): [Implementations](#implementations), [Associated types](#associated-types), [Associated capability sets](#associated-capability-sets), [Equality](#equality), [Deriving](#deriving), [Method lookup](#method-lookup)
- [Tests](#tests)
- [Proofs](#proofs): [Bodies and contracts in proofs](#bodies-and-contracts-in-proofs), [Circular proofs](#circular-proofs), [Writing specifications](#writing-specifications)
- [Unfinished code](#unfinished-code)
- [Debug output](#debug-output)
- [Modules and visibility](#modules-and-visibility): [Module paths](#module-paths), [The prelude](#the-prelude), [Visibility](#visibility)

## Notation

The grammar is written in EBNF:

| Notation | Meaning |
|---|---|
| `rule = ... ;` | Defines `rule` |
| `"fn"` | The literal token `fn` |
| `UPPER_NAME` | A token class, defined in [Lexical elements](#lexical-elements) |
| `a b` | `a` followed by `b` |
| `a \| b` | `a` or `b` |
| `[ a ]` | `a`, optional |
| `{ a }` | `a`, zero or more times |
| `( a )` | Grouping |

`list(item)` is a comma-separated list that may be empty and may end with a
comma. `lines(item)` is items separated by line breaks:

```ebnf
list(item)  = [ item { "," item } [ "," ] ] ;
lines(item) = [ item { NEWLINE item } ] ;
```

[`grammar/truss.mly`](grammar/truss.mly) is the whole grammar written for
Menhir.

Some examples show a signature without a body. In a program, every function
has a body, except a method declared in a trait or a capability.

## Source files

- A source file is UTF-8. A byte order mark may appear only as the first
  character, and is ignored.
- Tab and space are whitespace. A carriage return followed by a line feed is
  one line break; a carriage return on its own is an error.

These characters are an error anywhere in a file, including inside string
literals:

- the bidirectional controls: U+061C, U+200E, U+200F, U+202A to U+202E, and
  U+2066 to U+2069
- U+0000 to U+001F, U+007F, and U+0080 to U+009F, except tab, line feed, and
  a carriage return before a line feed
- every other character with the Unicode property
  `Default_Ignorable_Code_Point`, except U+200C, U+200D, and the variation
  selectors

An ordinary string writes such a character as an escape, such as `\u{2068}`.

## Lexical elements

```ebnf
token = UPPER_NAME | LOWER_NAME | "_" | keyword
      | INTEGER | FLOAT | STRING | TAGGED_STRING
      | punctuation | NEWLINE ;
```

Whitespace and line feeds separate tokens, and a line feed becomes a
`NEWLINE` only as [Line breaks](#line-breaks) says.

### Names

```ebnf
letter   = "a" ... "z" | "A" ... "Z" ;
raw_name = letter { letter | digit | "_" } ;
```

A `raw_name` that is a keyword is that keyword. Otherwise it is an
`UPPER_NAME` if it starts with an uppercase letter, and then contains no
`_`. It is a `LOWER_NAME` otherwise, and then contains no uppercase letter,
does not end with `_`, and does not contain `__`.

A letter outside ASCII where a name is written is an error.

Types, constructors, traits, and capabilities are `UpperCamelCase`. Values,
constants, functions, fields, modules, and files are `lower_snake_case`. In a
pattern, `Circle` is therefore a constructor and `radius` a binding.

### Keywords

Reserved everywhere:

```text
assert break capability concurrent continue cost decreases derives echo else
ensures exists false fn for forall if impl in indirect internal invariant is law
lends let match modifies mut opaque own parallel proof provide public requires
return self Self test theorem todo trait true type unless unreachable use uses
var view when while with
```

Reserved for later use, and an error if written:

```text
as async await const defer extern loop macro static unsafe where
```

These words are not reserved. Each has its meaning only where this table
says, and is an ordinary name elsewhere:

| Words | Meaning |
|---|---|
| `amortized`, `expected`, `time`, `allocations`, `allocated_bytes`, `calls`, `O`, `potential` | The fixed words of a `cost` clause |
| `time(...)`, `allocations(...)`, `allocated_bytes(...)`, `calls(...)` | The cost functions, inside a `cost` bound |
| `log(...)`, `power(...)` | Functions on exact integers, inside a specification |
| `result` | The return value, inside `ensures` and `cost` |
| `old(e)` | The value of `e` when the function was called, inside a specification |
| `identical(a, b)` | Whether two values of the same type are identical, inside a specification |
| `visited` | In a `for` loop's clauses, the `Sequence` of values from prior iterations |
| `captures` | In the `modifies` of a parameter's function type, the variables that the argument captures |
| `final(result)` | In a lending method's `ensures`, the lent part as the caller left it |
| `by`, `bit_vector`, `evaluation` | After an `assert` condition: `assert condition by bit_vector`, `assert condition by evaluation` |
| `generic` | In a `uses` list, before a capability parameter name |
| `tuple` | Before `type`: a tuple type (see [Tuple types](#tuple-types)) |

A parameter cannot be named `result`, a lending method's parameter cannot be
named `final`, and no function can be named `old` or `identical`. The
keyword `ensures` may also follow `.`, where `visit.ensures(...)` names a
callback's postcondition (see [Callback contracts](#callback-contracts)). In
`fn wait(time: Duration) cost time O(time.seconds())`, the second `time` is
the resource and the third is the parameter.

Inside a `cost` bound, `log`, `power`, and the cost functions always refer
to the table entries above. In any other specification, a local or module
definition named `log` or `power` takes precedence.

### Number literals

```ebnf
INTEGER  = whole | "0x" hex_digits | "0b" binary_digits | "0o" octal_digits ;
FLOAT    = whole "." decimal [ exponent ] | whole exponent ;
exponent = "e" [ "+" | "-" ] decimal ;

whole         = "0" | nonzero_digit { [ "_" ] digit } ;
decimal       = digit { [ "_" ] digit } ;
hex_digits    = hex_digit { [ "_" ] hex_digit } ;
binary_digits = binary_digit { [ "_" ] binary_digit } ;
octal_digits  = octal_digit { [ "_" ] octal_digit } ;

digit         = "0" ... "9" ;
nonzero_digit = "1" ... "9" ;
hex_digit     = digit | "a" ... "f" | "A" ... "F" ;
binary_digit  = "0" | "1" ;
octal_digit   = "0" ... "7" ;
```

A number literal cannot be directly followed by a name character, so `3u8`
is an error.

Literal types are inferred from context, as in `let small: UInt8 = 3`. A
local initialized purely from literals takes its type from the first use
that constrains it: after `let limit = 10`, comparing `count < limit` with a
`UInt8` count types `limit` as `UInt8`, and `let digit: UInt8 = index` in
`for index in 0..10` types `index` as `UInt8`. Earlier method calls on the
local compute for that resolved type. When nothing constrains a literal, it
defaults to the first of `Int64`, `UInt64`, or `Float64` that fits its value
and satisfies its uses, so `9223372036854775808` defaults to `UInt64`.

- **Binary operands:** A literal operand of an arithmetic operator,
  comparison, or range takes the other operand's type if its value fits;
  otherwise it takes its default type. Two literal operands must share a
  type, so mixing an integer literal and a float literal is an error. In a
  specification, an unconstrained literal defaults to `Integer`.
- **Shift amounts:** A shift amount is an unsigned integer, defaulting to
  `UInt64` for literals.
- **Range checks:** A literal that does not fit its resolved type is an
  error. Negated literals are checked after negation, so `-128` fits `Int8`.
- **Generic integer bounds:** A literal typed as a generic parameter bounded
  by a sealed integer trait must fit every conforming type: -128 to 127 for
  `SignedInteger`, 0 to 255 for `UnsignedInteger`, and 0 to 127 for
  `FixedWidthInteger`.
- **Bounds and method calls on undecided literals:** Sealed numeric bounds
  and methods unique to one sealed numeric trait narrow a literal's
  candidate types (for example, `Value: UnsignedInteger` resolves `3` to
  `UInt64`, and `count.integer_square_root()` narrows `count` to unsigned
  integers). Non-sealed bounds are checked once the literal's type resolves.
  Any other method, an ambiguous trait method (such as
  `absolute_difference`), or a statement whose type depends on an operator
  or trait result over an undecided literal forces the literal to its
  default type.

### String literals

```ebnf
STRING        = ordinary_string | raw_string ;
TAGGED_STRING = UPPER_NAME string_start ;

ordinary_string = '"' { ordinary_char | escape | interpolation } '"' ;
ordinary_char   = ? any character except '"', '\', and a line feed ? ;
escape          = '\n' | '\t' | '\r' | '\0' | '\\' | '\"' | '\${'
                | '\u{' hex_digit [ hex_digit ] [ hex_digit ] [ hex_digit ]
                        [ hex_digit ] [ hex_digit ] '}' ;

raw_string = { "$" } quotes raw_body quotes ;
quotes     = '"""' { '"' } ;

interpolation = "${" expression "}" ;
```

A `TAGGED_STRING` has no whitespace between its tag and the string.

- `\0` is NUL, and `\${` is the text `${`. A `\u{...}` escape names a Unicode
  scalar value.
- A raw string has no escapes. Its closing delimiter has as many quotes as
  its opening one, at least three, and a longer run of quotes is an error.
- If the opening delimiter is followed by a line feed, the raw string is
  multi-line. Spaces and tabs between the delimiter and the line feed are
  ignored. The closing delimiter is on a line of its own, and the whitespace
  before it is the indentation, which every other line starts with and
  which is removed. A line of only whitespace that does not start with the
  indentation is an empty line. The line feeds after the opening delimiter
  and before the closing one are not part of the string.
- Otherwise the raw string is on one line, and its text cannot start or end
  with `"`.
- A line break in a raw string is `\n`, whatever line endings the file uses.
- In an ordinary string and a raw string opened with no `$`, an
  interpolation starts at `${`. In a raw string opened with *n* `$`s, it
  starts at *n* `$`s followed by `{`. Every other `$`, `{`, and `}` is text.
- An interpolation ends at the `}` that matches its `{`, and may hold
  strings, so `"Players: ${names.join(", ")}"` is one string. An
  interpolation contains no line break and is not empty.

```truss
let query = SqlQuery"""
  select name, email
  from users
  where id = ${user_id}
    and active = true
  """

let script = Shell$$"""
  echo "${HOME}/$${folder}"
  """
```

`query` starts with `select`, and its `and` line keeps two spaces. In
`script`, `${HOME}` is text and `folder` is interpolated.

### Punctuation

```text
(  )  [  ]  {  }  ,  :  .  ..  ..=  ->  =>  ?  |
=  +=  -=  *=  /=  %=  &=  |=  ^=  <<=  >>=
+  -  *  /  %  ==  !=  <  <=  >  >=  &&  ||  ==>  !  &  ^  ~  <<  >>
```

The lexer takes the longest match.

### Rejected sequences

These sequences are errors:

```text
//  /*  #  ;  '  `  @  ++  --  ===  !==  ::
```

### Line breaks

A line feed becomes a `NEWLINE` token exactly when the token before it can
end a statement and the token after it can begin one, outside `(` and `[`:

1. While the innermost open bracket is `(` or `[`, line feeds are skipped.
2. Otherwise, a line feed becomes a `NEWLINE` token when both of these hold:
   - the last token before it **can end a statement**: a name, `_`, a number
     or string literal, `)`, `]`, `}`, `?`, `true`, `false`, `self`, `Self`,
     `todo`, `unreachable`, `break`, `continue`, `return`;
   - the first token after it **can begin a statement**: a name, `_`, a
     number or string literal, `(`, `[`, `{`, `-`, `!`, `~`, a reserved word,
     or one of the keywords `assert`, `break`, `capability`, `concurrent`,
     `continue`, `echo`, `exists`, `false`, `fn`, `for`, `forall`, `if`,
     `impl`, `internal`, `law`, `let`, `match`, `mut`, `own`, `parallel`,
     `proof`, `provide`, `public`, `return`, `self`, `Self`, `test`,
     `theorem`, `todo`, `trait`, `true`, `type`, `unreachable`, `use`, `var`,
     `while`.
3. Several line feeds in a row produce at most one `NEWLINE`.
4. At the end of the file, a `NEWLINE` follows the last token if it can end a
   statement.

So no `NEWLINE` comes before a closing `}`, and statements, arms, and members
are separated by `NEWLINE`s. A `NEWLINE` before a `{` that must open a body
is ignored. A line that starts with `.`, `else`, a clause keyword, `when`,
`unless`, or a binary operator other than `-` continues the line before:

```truss
let active_names = users
  .filter(fn(user) { user.is_active })
  .map(fn(user) { user.name.copy() })
```

## Files and definitions

```ebnf
file        = { use NEWLINE } { definition NEWLINE } ;
use         = "use" module_path ;
module_path = LOWER_NAME { "." LOWER_NAME } ;

definition = [ visibility ] ( function | type_definition | trait
                            | capability | constant | theorem )
           | impl | test | law_proof ;
visibility = ( "public" | "internal" ) [ "opaque" ] ;
```

Each directory of a package is a module, and its files share one namespace
(see [Module paths](#module-paths)). Nothing about a definition depends on
its file or its position in the file.

### Scope

- A name in a body is resolved in local scopes (innermost first), then the
  module's definitions, then the prelude.
- A local, parameter, or generic parameter cannot shadow another in an
  enclosing scope or a prelude name (`let name = name.trim()` is an error).
- A local or parameter may shadow a function, constant, theorem, or module.
- A generic parameter cannot shadow a type, trait, or capability of its
  module, so `impl Shown for Box[Marker]` is an error if `Marker` is a type
  in the module.
- In an expression, a name before `.` resolves as a local, an imported
  module, a module definition, or a package name, with locals shadowing the
  other three: in `for network in subnets { network.contains(address) }`,
  `network` is the local even if the file imports a `network` module.
- Within a module, definitions, submodules, and imported module short names
  must be distinct.
- A module may define a name matching a package's first path segment; any
  path starting with that ambiguous name is an error.
- After a module prefix, a path matches the longest module path before
  selecting a definition: in `standard.json.parse`, `standard.json` is the
  module and `parse` is its function.

## Types

### Built-in types

| Type | Values |
|---|---|
| `Int8`, `Int16`, `Int32`, `Int64` | Signed integers |
| `UInt8`, `UInt16`, `UInt32`, `UInt64` | Unsigned integers |
| `Float32`, `Float64` | IEEE 754 binary floating point |
| `Bool` | `true` and `false` |
| `String` | UTF-8 text |
| `Character` | A Unicode scalar value |
| `Array[Element, count]` | Exactly `count` elements, stored in place |
| `Unit` | One value, also written `Unit`: the result of a function that returns nothing |
| `Never` | No values: the result of a function that never returns |

Integer types never convert implicitly.

### Type definitions

```ebnf
type_definition = [ "tuple" ] "type" UPPER_NAME [ generics ]
                  ( fields | "=" variants | "=" "todo" )
                  { type_clause } ;
fields          = "(" list(field) ")" ;
field           = LOWER_NAME ":" type [ "=" expression ] ;
variants        = [ "|" ] variant { "|" variant } ;
variant         = [ "indirect" ] UPPER_NAME [ fields ] ;
type_clause     = "invariant" expression
                | "derives" path_type { "," path_type }
                | "cost" "potential" expression ;
```

```truss
type Point(x: Float64, y: Float64)

type Shape =
  | Circle(center: Point, radius: Float64)
  | Rectangle(corner: Point, opposite_corner: Point)
  | Empty

type Option[Value] =
  | Some(value: Value)
  | None

type DiscardLog()
```

```truss
let origin = Point(x: 0.0, y: 0.0)
let unit_circle = Shape.Circle(center: origin, radius: 1.0)
let answer = Some(3)
```

- A record has named fields; a sum type has variants, each with fields or
  none.
- A value is built the way a function is called (see
  [Calls and arguments](#calls-and-arguments)), and a field can have a
  default, as a parameter can.
- In an expression, a variant is written under its type, as in
  `Shape.Circle`, and from another module under the module too, as in
  `geometry.Shape.Circle`. The prelude's `Some`, `None`, `Ok`, and `Err`
  are written bare.
- A `type_clause` after the last variant belongs to the whole type.
- Field order has no semantic meaning except in tuple types and derived
  `Ordered` and `serialization.Serialize`. Record memory layout is
  unspecified.
- A record with one field has none of its field's methods or operators:
  `type UserId(number: UInt64)` is a type of its own.

### Tuple types

```truss
public tuple type Span(start: UInt64, end: UInt64)

fn length(span: Span) -> UInt64
  requires span.start <= span.end
{
  let start, end = span
  end - start
}
```

- A tuple type is a record whose fields are in the order they are declared,
  and a tuple pattern matches them by position (see [Patterns](#patterns)).
- A tuple type has two or more fields. It is constructed as a function is
  called ([Calls and arguments](#calls-and-arguments)): positional arguments
  in field order, then labeled ones in any order. A positional argument that
  is a variable named like another field is an error. It is read, updated
  with `with`, and matched in parentheses by name like any record.

### Recursive types

```truss
type Expression =
  | Number(value: Int64)
  | indirect Sum(left: Expression, right: Expression)
  | Call(function: String, arguments: List[Expression])
```

- An `indirect` variant keeps its fields on the heap, in one allocation.
  Building one costs one allocation, which `cost` clauses count; mutating or
  moving its fields allocates nothing.
- Every cycle of types that contain each other passes through an `indirect`
  variant or a collection.
- A variant that is not recursive may be `indirect` too.
- In its own fields, at any depth, a type does not occur in the input of a
  function type without `RunForever`: `type Knot(run: fn(Knot) -> Bool)` is
  an error, and `type Knot(run: (fn(Knot) -> Bool uses RunForever))` is
  legal.

### Type expressions

```ebnf
type           = path_type
               | "view" type
               | "Self" [ "." UPPER_NAME ]
               | UPPER_NAME "." UPPER_NAME
               | function_type
               | "(" function_type { function_type_clause } ")" ;

path_type      = [ module_path "." ] UPPER_NAME [ type_arguments ] ;
type_arguments = "[" type_argument { "," type_argument } [ "," ] "]" ;
type_argument  = type | INTEGER | LOWER_NAME | UPPER_NAME "=" type ;
```

- `view T` is the type of a view of a `List` or a `String`
  ([Views](#views)). `view` before any other type is an error.
- `Items.Element` names an associated type of a type parameter. It names
  no associated type of an associated type: `Source.Cursor.Element` is
  written through a parameter, as in
  `[Items: core.Cursor, Source: core.IntoCursor[Cursor = Items]]` and
  `Items.Element`.
- An `INTEGER` or `LOWER_NAME` argument is the value of a `UInt64` generic
  parameter, as in `Array[UInt8, 32]`.
- `UPPER_NAME "=" type` constrains an associated type, as in
  `core.Iterable[Element = Int64]`, including one that a required trait
  declares, as in `core.IterableMut[Element = Int64]`.

### Generic parameters

```ebnf
generics          = "[" generic_parameter { "," generic_parameter } [ "," ] "]" ;
generic_parameter = UPPER_NAME [ ":" bound ]
                  | LOWER_NAME ":" type ;
bound             = path_type { "+" path_type } ;
```

- A `LOWER_NAME` parameter has type `UInt64`, and its value is known at
  compile time.
- A generic function cannot call itself (directly or mutually) with a type
  argument constructed from its own type parameters, and a generic type
  cannot contain itself with different type arguments.
- **Type and trait arguments must satisfy their declared bounds** wherever
  written, including in `impl` and method headers. Given
  `type Sorted[Element: Ordered]`, `impl Display for Sorted[Element]` is an
  error and must be written `impl Display for Sorted[Element: Ordered]`.
  Given `trait Getter[Value: Display]`, `impl Getter[Point] for Box`
  requires `Point: Display`.

### Invariants

```truss
public type DateRange(start: Date, end: Date)
  invariant start <= end

public type Interval =
  | Closed(low: Int64, high: Int64)
  | Unbounded
  invariant match self {
    Closed(low, high) => low <= high
    Unbounded => true
  }
```

- `self` names the value, and a record's fields can be named directly.
- Multiple `invariant` clauses all hold, and each may rely on the clauses
  before it.
- An invariant (or `cost potential`) cannot call a function whose proof
  depends on its type (see [Circular proofs](#circular-proofs)), whether it
  takes `self` (`invariant self.value() <= 10`) or constructs the type
  indirectly (`invariant through(count) >= 0`). It states its condition over
  the fields of `self` and may call functions on field types, as in
  `invariant used <= span.width()`.
- Invariants are proven at compile time, never checked at run time. An
  invariant must hold whenever external code can observe the value: upon
  construction (directly or after all updates of `with`), when passed to a
  call or returned, at the end of a `var`'s scope, on return from a `mut`
  parameter or `mut self`, and, for a variable that a lambda's `modifies`
  lists, when the lambda is passed to a call and when each call of the
  lambda returns ([Lambdas](#lambdas)). A `List` or `Array` element must satisfy
  its invariant when a write to it or to a part of it completes (including
  after a mutating call returns).
- An invariant clause that calls a module-private definition is visible only
  in that module. Other modules assume the clause for existing values and
  can prove it only for values obtained from parameters or calls, so they
  cannot construct the type directly from its fields.

## Values and ownership

Every variable holds its own value, and no two names alias a value that
either can mutate.

- **A place** is a variable, `self`, or a constant, followed by any number of
  field accesses and indexes: `config.servers`, `scores[0]`. A constant is a
  read-only place.
- **A temporary** is any other value. It is passed as owned.
- **An owned value is needed** by a `var`, an `own` parameter, a record field,
  a collection element, and a return value. A place there is written with
  `own`, which moves it, or is copied with `copy()`. A view, a constant, an
  element, or a part of one cannot be moved, so it is copied.
- **There is no mutable global state.** A top-level `let` is a constant, and
  `var` is allowed only inside functions.

### Parameter modes

A parameter is read-only by default. `mut` lets the function mutate the
caller's value, and `own` gives the function ownership of it. The call site
repeats the keyword on a place that it passes to a `mut` or `own`
parameter. A temporary takes no keyword:

| Call | Meaning |
|---|---|
| `sort(mut scores)` | `scores` may be mutated. |
| `push(mut names, item: own name)` | `name` is moved. |
| `push(mut names, item: name.copy())` | `push` gets a copy. |

A mode keyword applies to the longest place expression at the start of its
operand. The first method call or `with` after that place takes it, a
method call as its receiver and `with` as its base, and the rest of the
expression works on the result:

| Expression | Place the keyword applies to |
|---|---|
| `mut config.servers.sort()` | `config.servers` |
| `mut config.load_servers().sort()` | `config`, for `load_servers` |
| `own config with (port: 443)` | `config`, for `with` |
| `sort(mut items[..middle])` | `items[..middle]` |

An expression that does not start with a place takes no mode keyword.

`own` can move one field out of a record. The record's other fields stay
usable, and the whole record is usable once the field is reinitialized. A
place lent `mut` can be moved out of in the same way:

```truss
fn Option[Value].take(mut self) -> Option[Value] {
  let previous = own self
  self = None
  previous
}
```

- The place is a `mut` parameter, `mut self`, the variable of a `mut` loop, a
  `mut` binding of a `match`, or a lambda's `mut` parameter, or a field of
  one.
- It is reinitialized on every path before the function returns or the
  iteration or arm ends. Until then it is not read.

### Copying

- **`Plain` types copy implicitly.** A type made only of fixed-size data with
  nothing on the heap, such as the integers, floats, `Bool`, `Character`,
  and records, sum types, and `Array`s built only from those, is `Plain`. A
  type that declares a `cost potential` is not (see
  [Amortized costs](#amortized-costs)).
- **A name bound to a `Plain` value is a copy.** A `let`, or a pattern of a
  `match` or an `is`, that binds a `Plain` value without `mut` copies it, so
  the place it was bound from can be assigned while the name is live. A
  compound assignment's `Plain` operand is a copy too, so an index key of
  the target can assign the operand's place. The variable of a `for` loop is
  not copied: the loop borrows its collection for the body.
- **`Copyable` types have `copy()`,** whose result is identical to the
  original. A copy of a `List`, a `String`, or an `Array` costs one unit of
  time and at most one allocation, plus the cost of copying each element:
  `text.copy()` is within `cost time O(text.length())`. A copy of any other
  type costs `time(T.copy)`.
- **Handles are not `Copyable`,** nor is a type that holds one.
- `Copyable` and `Plain` are prelude traits that the compiler implements and
  no `impl` can, and `Plain` requires `Copyable`. The compiler derives them
  from a type's fields, except for a `public opaque` type, which has them
  only when it declares them with `derives`. The compiler checks the declaration, and
  other packages rely only on it.
- A generic type implements `Copyable` or `Plain` under the bounds required
  by its fields. Generic code may copy only when a `Copyable` bound allows
  it.

### Views

A view refers to the elements of a `List` or the bytes of a `String` owned
by another value. Read-only parameters, `let` bindings of places or string
literals, `for x in items` loop variables, and ranges are views:

```truss
let middle = items[1..4]
let total = middle.sum()
mut items.push(9)
```

`items[1..4]` is a place of type `List[Int64]`. Binding it allocates nothing
and copies no elements. While a view is live (until its last use), the
underlying place cannot be mutated or moved. Here `push` is allowed because
`middle` is not used afterward.

A view that is stored or returned is declared with `view`:

```truss
type Token(text: view String, line: UInt64)

fn first_word(text: String) -> view String

var longest: view String = words[0]
```

- **`view T` is a view of `T`** for every type `T`. It provides the
  read-only methods of `T`, is read-only, and is `Plain`: copying it views
  the same value, and dropping it frees nothing.
- **View types normalize.** `view view T` is `view T`. `view P` is `P` when
  `P` is `Plain` and holds no `Array`, because a view of such a value is a
  copy of it. `view W[A, B]` is `W[view A, view B]` when `W` is a wrapper
  ([`ViewByValue`](#viewbyvalue)), so `view Option[String]` is
  `Option[view String]`.
- **A view has a fixed size.** A view of a header
  ([`ViewByValue`](#viewbyvalue)) is a copy of the header's bytes, which
  shares everything they point to. A view of any other type is the value
  itself when the type is at most 16 bytes and holds no `Array`, and
  otherwise a pointer to the value. Making, passing, or returning a view
  never copies a value of unbounded size.
- **A place of type `T` converts to `view T`** wherever a view is expected:
  arguments, record fields, collection literal elements, annotated bindings,
  assignments, and return values. An `Array` converts to a `List` of its
  elements wherever a read-only `List`, `mut List`, or `view List` is
  expected.
- **A place of a header type given to an undecided type parameter infers a
  view.** In `let found = Some(names[0])`, the `String` place without `own`
  resolves the type parameter to `view String`, giving `Option[view String]`.
  - Applies to `own` parameters of generic functions, constructed fields,
    list literal elements, and map literal keys and values.
  - Applies to places of a header type, such as `List`, `String`, or `Map`,
    including constants. A place of any other type is given as itself, so
    its type parameter is decided as the place's type.
  - `Some(own name)` moves `name` and `Some(names[0].copy())` copies it,
    both yielding `Option[String]`.
  - Applies only when `view T` satisfies every bound on the type parameter;
    under `Value: Storable`, the place is treated as an owned value (which
    cannot be moved).
  - Type parameters resolve left to right from arguments (or first from an
    explicit type annotation such as `let found: Option[String] = ...`).
    Once decided as `String` (as in `pick("fig".copy(), second: names[0])`),
    subsequent places do not infer a view.
  - Unannotated list and map literals infer their element, key, and value
    types independent of element order: when any element is a `view T` or a
    borrowed place of a header type `T`, all elements match `T` or `view T`,
    and `view T` satisfies every bound on the type variable, the literal
    infers `view T` and converts every element to `view T`.
- **A view never converts implicitly to an owned value.** Use `copy()` to
  make an owned value. `copy()` of a wrapper of views gives the wrapper of
  owned values: `Option[view String]` copies to `Option[String]`.
- **Read-only parameters ignore `view` when matching types.** A read-only
  parameter of type `T` accepts a `view T` for every `T`. Inside a type
  argument, it ignores `view H` only when `H` is a header, whose view is laid
  out like `H`: a `List[String]` parameter accepts `List[view String]`, and
  `Map[String, Int64]` accepts a `view String` lookup key, but a
  `List[Declaration]` parameter does not accept a `List[view Declaration]`,
  which is a list of pointers. When a read-only argument is a construction or
  an `if`, `match`, or block yielding constructions, the expected type
  propagates `view` into header type arguments whose bounds accept `view`
  (and wraps an `if`, `match`, or block of a header type in `view`).
- **A parameter declared `view T` may be stored in the result or a `mut`
  parameter.** A plain `T` parameter is borrowed only for the duration of
  the call; storing a view of it is an error.
- **Nothing is written through a view.** A view cannot be passed `mut`, have
  its elements assigned, or be iterated with `mut`. A `var` of type `view T`
  may be reassigned to view different elements.
- **`let` binds a place read-only; `var` binds an owned value.**
  `let rest = items[1..]` views the range, whereas `var rest = items[1..]`
  is an error and must be written `var rest = items[1..].copy()` or
  `var rest: view List[Int64] = items[1..]`. A `let` initialized by an `if`,
  `match`, or block is a view when every branch yields a place of a header
  type.
- **Being a view is a property of a type.** `view T`, any capturing lambda,
  and any composite type containing a view (such as a record with a
  `view String` field or `List[view String]`) are views.
- **`Storable`** is the compiler-derived prelude trait satisfied by every
  non-view type; no type declares it explicitly.
- **A view never outlives the place it views.** It may be bound, passed, and
  held in local records or collections, but cannot be used where `Storable`
  is required.
- **A returned view may view only parameters or places they view.** Callers
  treat a returned view as borrowing every read-only and view argument
  except `Plain` arguments that contain no `Array` (an `Array` is stored in
  place, so viewing its elements borrows the argument), and every argument
  passed `mut`. While the returned view is live, an argument passed `mut`
  may be read but not mutated or moved, which prevents a dangling view. A
  value cannot hold a view of a part of itself.
- **A view implements a trait via a derived `impl` from its viewed type.**
  `view T` implements `Trait` whenever a derived `impl` that forwards each
  method written in `T`'s `impl` (as `T.method(self, ...)`) and inherits all
  other trait methods with `Self = view T` satisfies every `impl` rule,
  including required traits. Forwarded calls pass arguments normally, so a
  view cannot satisfy `mut` or `own` parameters or return `Self`. Thus
  `view String` implements `Equal`, `Hash`, `Display`, and `Ordered`,
  allowing `List[view String]` to be sorted and `Map[view String, Int64]` to
  be keyed by views.
- **`mut` access is never stored.** It exists only as a `mut` parameter, a
  `mut` loop variable, a lambda's `mut` parameter, or a variable that a
  lambda's `modifies` lists, lasting for that call, iteration, or
  `provide mut` block. A lambda's `modifies` lends its variables for the call
  that the lambda is passed to ([Lambdas](#lambdas)). Disjoint ranges of the
  same `List` or `Array` can be passed `mut` side by side (such as
  `sort(mut items[..middle])` and `sort(mut items[middle..])`) when the
  prover verifies non-overlap.
- **A range passes `mut` only to a parameter declared `modifies items[..]`**
  ([Changed parts](#changed-parts)), guaranteeing the callee does not change
  the length.
- **A call with `modifies` mutates only the listed parts.** The callee still
  reads the whole `mut` argument, while views of disjoint unmodified parts
  remain live across the call and may be passed as read-only sibling arguments
  ([Changed parts](#changed-parts)).
- **A temporary is dropped at the end of its statement,** except when a
  `let` extends its lifetime to the end of the enclosing block. A temporary
  in the tail expression of an `if`, `match`, or block branch that is
  converted to a view or viewed by a returned view stays alive until the end
  of the enclosing statement (or the enclosing block when bound by a `let`);
  locals declared inside a branch still end with that branch. A `let`
  extends the lifetime of any temporary converted directly to a view, any
  temporary base of a bound element or range (directly or through fields),
  any read-only or view argument (including the receiver) of a call
  returning a view type that may borrow from that argument, and any such
  temporary inside a constructed record/variant field, `with` update,
  collection literal, `if`, `match`, or block tail. For example, both
  `let middle = make_list()[1..4]` and `let first = first_word(make_text())`
  keep their temporary alive for the `let`'s block, whereas a `var` does not
  extend temporaries. Using a view after its owner is dropped is an error.

#### `ViewByValue`

`ViewByValue` is a prelude trait that the compiler implements and no `impl`
can. A type implements it only by declaring `derives ViewByValue`, and the
compiler checks the declaration. A type that declares it is one of two kinds:

- **A wrapper** has a field whose type is one of its type parameters. Every
  field's type is a type parameter, or a `Plain` type that holds no `Array`
  and mentions no type parameter. A `public opaque` type cannot be a wrapper,
  because other packages could not see the fields that decide its normal form. A
  wrapper has no `indirect` variant: its view would build the variant again
  in a new block, which nothing frees, since a view is never dropped.
  `view W[A, B]` is `W[view A, view B]`. `Option`, `Result`, `core.Pair`,
  `core.Indexed`, and `map.Entry` are wrappers.
- **A header** has no field whose type is one of its type parameters. Every
  field's type is laid out like its view: `intrinsic.Storage[_]`, a `Plain`
  type that holds no `Array`, a header type (the type itself included), or a
  wrapper whose type arguments are header types or `Plain` types without an
  `Array`. A view of a header is a copy of its bytes. `List`, `String`,
  `Map`, `Set`, `collections.Deque`, and `collections.SortedMap` are headers.

A type that declares nothing is neither: its view is the value itself or a
pointer to it. Deriving `ViewByValue` from the fields alone would make a view
of every record of `String` fields a copy of all of them.

Where the fields of a header `H` are visible, a constructor of `H` whose
expected type is `view H` takes a view of each field's type and builds a
`view H` that owns nothing. This hands out a view of a part that no place
holds, as a range of a list does:

```truss
public opaque type Rope(pieces: List[String], count: UInt64)
  derives ViewByValue

public fn Rope.pieces_between(self, first: UInt64, stop: UInt64) -> view Rope
  requires first <= stop && stop <= self.pieces.length()
{
  Rope(pieces: self.pieces[first..stop], count: stop - first)
}
```

A field given an owned value that is not `Plain` makes the result a view of
a temporary, which is an error.

## Constants

```ebnf
constant      = "let" constant_name ":" type "=" expression ;
constant_name = LOWER_NAME | type_head "." LOWER_NAME ;
```

```truss
public let pi: Float64 = 3.141592653589793
public let UInt8.maximum: UInt8 = 255
public let seconds_per_day: Int64 = 24 * 60 * 60
public let greeting_length: UInt64 = "hello".length()
public let word: Regex = Regex"[a-z]+"
```

- A *constant expression* consists of literals, constants, function and
  method calls, operators, indexing, tagged templates, interpolated strings,
  quantifiers over ranges or collections, and records, variants, or
  collection literals built from them. It names no local variables or
  parameters and contains no `if`, `match`, or lambdas (which belong in a
  called pure function).
- Constant definitions, parameter defaults ([Calls and
  arguments](#calls-and-arguments)), and `assert ... by evaluation`
  conditions ([Statements and blocks](#statements-and-blocks)) are all
  constant expressions.
- A constant expression uses no capabilities (so every call terminates and
  cannot panic) and must prove every callee's `requires`.
- A constant expression is evaluated at compile time, and the program
  embeds the result as static data.
- Proofs know the value of a constant. For a constant that calls functions,
  proofs know the evaluated value up to visibility boundaries: scalars and
  fields of visible records and variants are known concretely, while
  collections and foreign opaque types are known through the contracts of
  the calls that built them.
- **A constant's value must be pure data.** Every stored value (the value
  itself and its fields and elements) must either be constructed solely from
  literals, constants, records, and variants, or have a type containing no
  functions, handles, or shared task state. The result of a function call or
  operator must also have a concrete type mentioning no type parameters.
  Collection literals are checked on their elements and their own type's
  fields (with their type parameters). Thus `shutdown: Option[Shutdown] = None`
  and `items: List[Item] = []` are valid, whereas `tasks.Cell.new(0)` is
  rejected.
- A constant cannot depend on itself through other constants, omitted field
  defaults, or called functions.
- A constant used in a type (such as `Array[UInt8, digest_size]`) cannot
  call functions: `1 << 5` is allowed, whereas `"digest".length()` is not.
- Reading or viewing a constant allocates nothing.

## Functions

```ebnf
function      = "fn" function_name [ generics ] parameters [ result ]
                { clause } body ;
function_name = LOWER_NAME | type_head "." LOWER_NAME ;
type_head     = [ module_path "." ] UPPER_NAME [ generics ] ;

parameters    = "(" list(parameter) ")" ;
parameter     = [ mode ] "self"
              | LOWER_NAME ":" [ mode ] type [ "=" expression ] ;
mode          = "mut" | "own" ;

result        = "->" type | "lends" "mut" type ;
body          = block ;
```

```truss
fn area(shape: Shape) -> Float64 {
  match shape {
    Circle(radius, ..) => math.pi * radius * radius
    Rectangle(corner, opposite_corner) =>
      (opposite_corner.x - corner.x) * (opposite_corner.y - corner.y)
    Empty => 0.0
  }
}
```

- A function without a result type returns `Unit`.
- Inside a body, type inference stops at the statement: each `let` or `var`
  fixes its variable's type. When the initializer alone does not decide the
  type (as in `var names = []`), an explicit type annotation is required.
  Locals initialized solely from numeric literals are the sole exception
  (see [Number literals](#number-literals)).
- `self` may appear only as the first parameter of a method (see
  [Methods](#methods)).

### Calls and arguments

```ebnf
argument = [ LOWER_NAME ":" ] expression ;
```

```truss
fn copy(source: files.Path, destination: files.Path)
  uses FileRead, FileWrite
fn connect(host: HostName, port: UInt16 = 443, secure: Bool = true) -> Result[Connection, NetworkError]
  uses NetworkClient

copy(original, backup)
copy(destination: backup, source: original)
let connection = connect(host, secure: false)?
```

1. Positional arguments match parameters in declaration order.
2. `label: value` matches the parameter named `label`.
3. Labeled arguments follow positional ones in any order. A positional
   argument after a labeled one, or a duplicate parameter, is an error.
4. Arguments are evaluated in the order written.

- A parameter default is a constant expression ([Constants](#constants)).
  Omitting the argument passes the default value: read-only parameters view
  it, while `mut` and `own` parameters (and record fields) receive a copy
  (even for non-`Copyable` types). A default referencing a type parameter is
  evaluated once per instantiation. Functions, type methods, capability
  methods, and trait methods with bodies may declare defaults ([Traits and
  laws](#traits-and-laws)).
- Record and variant construction takes labeled arguments in any order,
  evaluated as written. A bare variable matching a field name passes to that
  field (optionally with a mode keyword). Only single-field records/variants
  (such as `Some(3)`) and [tuple types](#tuple-types) accept positional
  arguments.
- Calls through function values pass arguments positionally without labels.

### Explicit type arguments

```truss
let value = parse[Int64](text)?
let builder = List[String].with_capacity(64)
let words = List[view String].with_capacity(64)
```

Type arguments that cannot be inferred are written in brackets after the
callee's name.

- `name[...]` passes type arguments when `name` is a generic function, type,
  or trait, and indexes otherwise. After `.`, it passes type arguments when
  the name is a method on the receiver.
- Explicit arguments correspond positionally to the declared generic
  parameters.
- A view type argument is written `view T`.
- Capability parameters take no explicit type arguments:
  `for_each[String](names, visit: greet)` passes only `Item`.

### Clauses

```ebnf
clause               = "uses" capability_use { "," capability_use }
                     | "requires" expression [ "when" condition ]
                     | "ensures" expression [ "when" condition ]
                     | "decreases" expression { "," expression } [ "when" condition ]
                     | "modifies" modifies_target { "," modifies_target }
                     | "cost" cost [ "when" condition ] ;
modifies_target      = ( LOWER_NAME | "self" )
                       ( "." LOWER_NAME { "." LOWER_NAME } [ "[" ".." "]" ]
                       | "[" ".." "]" ) ;
capability_use       = capability_reference [ "unless" unless_condition ] ;
capability_list      = capability_reference { "," capability_reference } ;
capability_reference = path_type
                     | "Self" "." UPPER_NAME
                     | UPPER_NAME "." UPPER_NAME
                     | "generic" UPPER_NAME ;
```

```truss
public fn binary_search[Element: Ordered](sorted: List[Element], target: Element) -> Option[UInt64]
  requires is_sorted(sorted)
  ensures match result {
    Some(index) => sorted[index] == target
    None => !contains(sorted, target)
  }
  cost time O(log(sorted.length()) * time(Element.compare))
  cost allocations == 0
{
  todo
}
```

| Clause | Meaning | Count |
|---|---|---|
| `uses` | Capabilities the function may use (omitted means pure) | At most one |
| `requires` | Precondition proven at every call | Any |
| `ensures` | Postcondition proven for the body | Any |
| `decreases` | Termination measure for recursion | At most one |
| `modifies` | Parts of `mut` parameters the function may change (omitted means any part may change) | At most one |
| `cost` | Proven resource bound | Any |

- Repeated clauses all hold. Each `requires` may rely on preceding
  `requires`, and each `ensures` may rely on all `requires` and preceding
  `ensures`. A conditional clause relies only on clauses whose conditions
  its own condition implies.
- A function's *contract* consists of its `requires`, `ensures`,
  `decreases`, and `cost` clauses.
- No contract clause is evaluated at run time.
- `Self.Uses` and `Source.Uses` name associated capability sets (see
  [Associated capability sets](#associated-capability-sets)).
- Every clause except `uses` and `modifies` may end with `when` and a bound
  condition; each capability in `uses` may end with `unless` and a condition
  (see [Conditions](#conditions)).

### Conditions

```ebnf
condition        = bound_condition { "&&" bound_condition } ;
unless_condition = unless_atom { "&&" unless_atom } ;
unless_atom      = bound_condition | comparison ;
bound_condition  = ( UPPER_NAME | "Self" ) ":" bound ;
```

```truss
public fn List[Element].collect[Source: core.Cursor[Element = Element]](source: own Source) -> List[Element]
  uses Source.Uses, RunForever unless Source: core.FiniteCursor
  ensures result.length() <= old(source.remaining()) when Source: core.FiniteCursor
```

A *bound condition* states trait bounds on type parameters; a clause with a
condition applies only to instantiations satisfying it.

- `T: Trait` holds when the type argument for `T` implements `Trait`, and
  `T: First + Second` holds when it implements both. `&&` conjoins
  conditions.
- A condition names a type parameter in scope (from the definition, type, or
  `impl`) or `Self` in a trait or `impl`. Associated types are constrained
  through a type parameter bound to them, such as
  `[Element, Items: core.Cursor[Element = Element]]` with
  `when Element: Display`.
- A `when` clause applies when its condition holds; an `unless` capability
  is required only when its condition does not hold. All function and loop
  clauses (`requires`, `ensures`, `decreases`, `cost`, `invariant`) accept
  `when`.
- **Conditional clauses are checked and proven under their condition's
  bounds.** The `ensures` above may call `source.remaining()` from
  `core.FiniteCursor`, and the proof assumes the condition's bounds (including
  trait contracts and callee clauses implied by those bounds). The body
  itself is type-checked without the condition's bounds.
- **Calls inherit every callee clause whose condition holds.** A condition
  holds when satisfied by an `impl`, the caller's bounds, or the caller's
  clause condition. For example, `List.collect(word.characters())` does not
  use `RunForever` (since `Characters: core.FiniteCursor`),
  `List.collect(channel.messages())` does, and a generic caller over
  `Items: core.Cursor` uses `RunForever unless Items: core.FiniteCursor`.
- If a call's type arguments leave a `requires` condition undecided, the
  caller proves the `requires` assuming that condition's bounds.
- Conditional `impl`s propagate conditions:
  `Skip[Source]: core.FiniteCursor` holds when
  `Source: core.FiniteCursor` holds via
  `impl core.FiniteCursor for Skip[Source: core.FiniteCursor]`.
- A conditional capability requirement `X unless C` is satisfied if the
  enclosing `uses` declares `X` unconditionally or `X unless D` where `D`
  implies `C` (including supertrait implications:
  `Short: core.FiniteCursor` means `RunForever unless Items: Short` covers
  `RunForever unless Items: core.FiniteCursor`).
- Written function types cannot carry conditions. Naming a function as a
  value retains any conditions undecided by its type arguments.
- A condition mentioning no type parameter or `Self`, or one that no
  instantiation can satisfy, is an error.

#### Conditions on values

```truss
public fn Option[Value].expect(own self, message: String) -> Value
  uses Panic unless self is Some(_)
  ensures self is Some(held) && identical(result, held)
```

```truss
fn report(count: UInt64, quiet: Bool)
  uses Console unless quiet
{
  if !quiet {
    Console.print_line("${count}")
  }
}
```

- **Any capability in `uses` may take `unless P`,** where `P` is a `&&` of
  `Bool` expressions over parameters evaluated at entry (like `requires`).
  Value conditions cannot be mixed with bound conditions in the same
  `unless`.
- **A caller without the capability proves `P` like a `requires`.** A caller
  holding the capability proves nothing; a caller declaring `X unless C`
  proves `P` assuming `C`.
- **The body is verified with all declared capabilities, plus once per
  value-conditioned capability assuming `P` without that capability.** That
  extra check proves calls using the capability unreachable (and without
  `Panic` proves all potentially failing operations; without `RunForever`
  proves all loops and recursion terminate).
- **Specifications may call functions whose only capabilities are
  value-conditioned** by proving their conditions at the call site, as in
  `forall i in 0..text.length() => text.byte(i) < 128`.
- **Trait methods may declare value conditions.** An `impl` method may omit
  the capability or state its own `unless` condition implied by the trait's.
  Direct calls to an `impl` prove the `impl`'s condition; calls through a
  trait bound prove the trait's.
- Naming a function as a value treats value-conditioned capabilities as
  unconditional. Capability methods, written function types, and `when`
  clauses cannot take value conditions, and a function with a
  value-conditioned `RunForever` cannot state a `cost time` clause.

### Changed parts

```truss
type Reader(text: String, position: UInt64, lines: UInt64)
  invariant position <= text.length()

fn Reader.skip_spaces(mut self)
  modifies self.position
  ensures old(self.position) <= self.position
{
  while self.position < self.text.length() && self.text.byte(self.position) == 32
    invariant old(self.position) <= self.position
  {
    self.position += 1
  }
}

fn Reader.start_word(mut self) -> UInt64
  modifies self.position
  ensures self.lines == old(self.lines)
{
  mut self.skip_spaces()
  self.position
}
```

- **`modifies` lists the parts of `mut` parameters a function may change.**
  Each entry is a `mut` parameter or `self` followed by record field names
  (such as `self.position` or `cursor.region.stop`). Collection elements and
  variant fields are not fixed paths, so the clause names the enclosing
  field.
- **Appending `[..]` targets only the elements of a `List` or `String`**
  (such as `modifies items[..]` or `modifies self.rows[..]`). The function
  may mutate elements while preserving length, letting callers keep
  `items.length()` and pass ranges such as `sort(mut items[..middle])`
  ([Views](#views)). Omitting `[..]` permits length changes.
- **Unlisted parts of a named parameter stay unchanged.** In `start_word`,
  `skip_spaces` names only `self.position`, so `self.lines` retains its
  prior value. A call reads each `mut` parameter as a whole and mutates only
  its listed parts. Views of disjoint unmodified parts remain live across the
  call, may be passed as read-only sibling arguments, and may be read in
  another `parallel` or `concurrent` branch. Because the callee may still
  read unlisted parts, those parts must remain initialized at the call and
  cannot be passed `mut` as sibling arguments or mutated in a sibling
  `parallel` or `concurrent` branch.
- **Any `mut` parameter omitted from `modifies` (or when `modifies` is
  absent) may change completely.**
- **The body may mutate only the listed parts.** Assignments, `mut`
  arguments, `mut` bindings, `mut` loop variables, and `mut` lends mutate
  their target places (or the parts listed in a callee's `modifies`).
  A call that is passed a lambda mutates the whole of each variable that the
  lambda's `modifies` lists, so a method whose lambda lists `self` changes
  all of `self`. Mutating any unlisted part of a named parameter is an
  error.
- Callers that cannot see a foreign opaque type's fields treat the entire
  parameter as modified.
- **An `impl` method may modify only a subset of its trait method's
  `modifies` parts** (inheriting the trait's clause if omitted).
- **Function types may declare `modifies`**, naming their inputs as with
  `requires` and `ensures`. Calling a function value preserves unnamed
  parts of `mut` arguments and permits passing a range `mut` when the
  function type declares `modifies items[..]`. A function or function value
  widens to a function type when its `modifies` parts are a subset of the
  target's (or when the target omits `modifies` for that parameter); a
  lambda checked against a function type with `modifies` may mutate only
  the listed parts.

### Termination

```truss
fn serve(listener: mut Listener)
  uses NetworkServer, Handles, RunForever
{
  while true {
    respond(mut listener.accept())
  }
}
```

- **A function terminates unless its `uses` names `RunForever`.** A function
  with `uses RunForever unless C` terminates when `C` holds
  ([Conditions](#conditions)). Unbounded loops ([Loops](#loops)) and calls
  to diverging functions require `RunForever`. Otherwise `RunForever` behaves
  like any other capability: function types without it accept only
  terminating functions, and capability parameters propagate it
  ([Capability parameters](#capability-parameters)).
- `RunForever` has no methods and cannot be implemented by `provide`. A
  `parallel` branch or quantifier may diverge only if its enclosing function
  may.
- A function with unconditional `RunForever` cannot state a `cost time`
  clause. With `RunForever unless C`, any `cost time` clause must have a
  `when` condition implying `C`.
- A capability method terminates unless declared with `uses RunForever`.
  Waiting for external I/O (such as `Console.read_line`) does not require
  `RunForever`. A capability `impl` whose body may diverge declares
  `uses RunForever` on the `impl`, requiring `RunForever` at `provide`.
- A trait method may diverge only if its `uses` names `RunForever` (with no
  holding `unless` condition) or an associated capability set containing
  `RunForever` ([Associated capability sets](#associated-capability-sets)).
- **Structural recursion requires no `decreases`.** A recursive group without
  `decreases` terminates if every call cycle passes some parameter a
  strictly smaller sub-value (a field or element extracted via pattern,
  field access, indexing, or `for` loop). Passing a parameter or a range of
  it unchanged preserves its size:

  ```truss
  fn depth(tree: Tree) -> UInt64
    cost time O(tree.size())
  {
    match tree {
      Leaf => 0
      Node(left, right, ..) => 1 + depth(left).max(depth(right))
    }
  }
  ```

- Different cycles may shrink different parameters while other parameters
  grow arbitrarily (size-change termination). Below, `chain` shrinks on
  every call while `reversed` grows:

  ```truss
  fn reverse_onto(chain: Chain, reversed: own Chain) -> Chain {
    match chain {
      End => reversed
      Link(value, rest) => reverse_onto(rest, reversed: Chain.Link(value, rest: own reversed))
    }
  }
  ```

- **Non-structural recursion** in a function without `RunForever` requires a
  `decreases` clause: an integer expression (or lexicographic list of
  expressions) over parameters that stays non-negative and decreases on
  every recursive call. Every function in a mutual cycle states one.
- A function with `RunForever` may still declare `decreases`; any call from
  it to a recursive callee that also declares `decreases` must decrease the
  measure.
- A conditional `decreases ... when C` pairs with `uses RunForever unless C`
  and proves termination when `C` holds (such as
  `decreases source.remaining() when Source: core.FiniteCursor`).
- **Call-graph edges resolve to the target code each call runs:**

  | Callee | Target code |
  |---|---|
  | Function or type method | That function or method |
  | Trait method on a concrete `impl` | The `impl`'s written, derived, or inherited method |
  | Trait method through a type-parameter bound | Code passed by the caller (below) |
  | Function value | Code passed by the caller (below) |

  An inherited default method runs its trait body for that `impl` (so calls
  on `Self` target the same `impl`'s methods). The trait's default body is
  also checked once generically, where calls on `Self` target the trait's
  methods.
- **Higher-order arguments contribute indirect call edges:**

  | Higher-order argument | Code passed |
  |---|---|
  | Type argument for a bounded generic parameter (on a function, `impl`, derived type, or trait method) | All methods of the argument's `impl` for that bound and its supertraits |
  | Function named as a value | That function, plus code passed via its type arguments |
  | `provide` | All methods of the provided `impl` |

- **Parametricity for higher-order structural recursion:** A generic
  function can obtain values of an unconstrained type parameter `T` only
  from its own arguments, so callbacks and bound methods receive only
  arguments of type `T` or sub-values extracted from arguments containing
  `T`. This also applies to an associated-type projection (such as
  `Self.Element` in `core.Iterable.map` or `C.Element` for
  `C: core.Iterable`) when
  the concrete `impl` defines that associated type as an unconstrained
  generic parameter of the `impl` occurring within `self`'s type. This
  assumption does not apply when the generic function or `impl` can
  fabricate fresh values of `T`, namely if:
  - a bound method returns `T` or mutates `mut T` without ensuring the
    result is identical to an input (unlike `Ordered.max`),
  - a parameter holds `T` outside a value sub-part (in a function return
    type, an associated type, or a non-collection opaque type), or
  - another type parameter's bound mentions `T`.

- **Every cycle reaching a function without `RunForever` must be proven to
  terminate or is rejected:**

  | Edge closing the cycle | Requirement |
  |---|---|
  | Direct call, written `impl` method, or trait call on `Self` | Size-change termination, or `decreases` on every function in the cycle |
  | Higher-order code passed to a generic function | Size-change termination (`decreases` is not tracked through generic code) |
  | Derived or inherited trait method | Rejected |
  | `provide` | Rejected |

  Functions declaring `RunForever` are not rejected; recursive calls are
  checked only when both caller and callee state `decreases`.

  For example, on `type Tree(children: List[Tree])`, `Tree.equal` calling
  `self.children == other.children` passes `Tree`'s `Equal` `impl` to
  `List.equal`, which invokes it only on child elements, so size-change
  termination succeeds.
- **Induction hypothesis for structural recursion:** Proofs in a structurally
  recursive group without `decreases` may assume callees' contracts on
  strictly smaller arguments along the termination order.

### Cost clauses

```ebnf
cost        = [ "amortized" ] [ "expected" ] resource bound ;
resource    = "time" | "allocations" | "allocated_bytes"
            | "calls" "(" call_target ")" ;
call_target = LOWER_NAME | path_type [ "." LOWER_NAME ] ;
bound       = "O" "(" expression ")" | ( "<=" | "==" ) expression ;
```

```truss
public fn load_configs(paths: List[files.Path]) -> Result[List[Config], ConfigError]
  uses FileRead
  cost calls(FileRead.read) == paths.length()
  cost time O(paths.length())
```

- The target of `calls(...)` is a function parameter, a capability method,
  or an entire capability (never an associated capability set).
- **`calls` on a capability counts calls reaching the caller's provider.**
  Calls inside a `provide` block go to the provided `impl`: they count as 0
  if the `impl` does not use the counted capability, and have an unknown
  count if it does. A capability method whose declaration uses another
  capability may call that other capability any number of times.
- `O(f)` means the cost is at most `c * f + d` for every input, for some
  constants `c` and `d`.
- `time` counts abstract steps: each primitive operation and each call
  counts as 1.
- Omitted defaults count as constant reads: read-only defaults cost nothing,
  while copies for `mut`/`own` parameters or record fields count toward the
  caller's cost.

A bound is an exact integer expression built from parameters, `self`,
fields, pure methods, `result`, `+`, `*`, non-negative `/` and `-`, and:

| Term | Value |
|---|---|
| `log(n)` | Smallest integer `>= log₂(n + 1)` |
| `power(base, exponent)` | `base` raised to `exponent` |
| `time(visit)`, `allocations(visit)`, `allocated_bytes(visit)` | Upper bound on that resource for any single call of function parameter `visit` |
| `time(Element.equal)`, `allocations(Element.equal)`, `allocated_bytes(Element.equal)` | Upper bound on that resource for a trait method on a type parameter, `Self`, or an associated type (e.g., `time(Source.Element.equal)`) |

The last two rows are *callee cost terms*: each represents a single
argument-independent upper bound.

| Context for a callee cost term | Rule |
|---|---|
| `O(...)` or `<=` bound on the matching resource | Allowed |
| `==` bound | Rejected (the term is only an upper bound) |
| Clause for a different resource | Rejected (`time(...)` bounds only `time`, etc.) |
| Operand other than a function parameter or bound method | Rejected |

- `time(visit)` is a constant for `(fn(Item) cost time O(1))`, an unknown
  finite constant for any other terminating callback, and undefined for a
  callback that may diverge (so `time(visit)` requires `visit`'s type to
  omit `RunForever`).
- `allocations(visit)` is `n` when `visit`'s type states
  `cost allocations <= n` or `== n`, an unknown constant for any other
  allocation-bounded callback, and undefined if unbounded.
  `allocated_bytes(visit)` behaves identically. Either term may name any
  function parameter.
- Operators count as their underlying trait methods (`==` spends
  `time(Element.equal)` and `allocations(Element.equal)`; `<` spends
  `time(Element.compare)`).
- At a call site, callback cost terms resolve from the passed function
  ([Callback contracts](#callback-contracts)), and bound-method cost terms
  resolve from the concrete `impl`'s bound whenever that bound mentions no
  parameters, `result`, or `old`. For example, `Int64` gives constant
  `time(Element.equal)` and `allocations(Element.equal) == 0`;
  `Array[Int64, 4]` gives `time(Element.compare)` as
  `4 * time(Int64.compare)`.
- A bound depending on parameters (such as `List`'s
  `O(self.length() * time(Element.compare))`) gives the callee cost term no
  value, making any enclosing bound that mentions it unbounded.
- A trait method with its own generic or capability parameters supplies a
  callee cost term only when its bound is an integer literal.
- `time(...)` is undefined for a method that mutates or returns a type with
  potential (except derived `Default`, whose body cost includes its value's
  potential), or for an `impl` method that may diverge. `allocations(...)`
  and `allocated_bytes(...)` are undefined when the `impl` states no bound
  on that resource.
- A function with an `==` cost bound may call a callback only if the
  callback's cost on that resource is exact (`==` or `0`).

```truss
fn List[Element: Equal].contains(self, item: Element) -> Bool
  cost time O(self.length() * time(Element.equal))
  cost allocations <= self.length() * allocations(Element.equal)
```

#### Amortized costs

```truss
public opaque type List[Element](buffer: Buffer[Element], length: UInt64, capacity: UInt64)
  invariant length <= capacity
  cost potential growth_credit(length, capacity)

fn List[Element].push(mut self, item: own Element)
  cost amortized time O(1)
```

- A `cost potential` is a non-negative integer expression over a type's
  fields. A value's total potential is its own potential plus the potential
  of its parts; `copy()` pays for the copy's potential. Views hold no
  potential (potential stays with the owner, so `List[view String]` holds
  only the list's own potential).
- **Potential follows ownership:** `own` transfers it, `mut` lends it (with
  the callee's bound accounting for changes), and read-only access leaves it
  unchanged.
- Types with `cost potential` (directly or in fields) cannot be `Plain`; a
  type parameter bounded by `Plain` has zero potential.
- `cost amortized` applies only to `O(...)` bounds on `time`, `allocations`,
  or `allocated_bytes` (never `calls`, `<=`, or `==`). It guarantees that
  actual cost plus the net potential increase of mutated or returned values
  is `O(f)`.
- A function may state both a plain bound and an amortized bound on the same
  resource; callers use whichever kind matches their own clause.
- **Amortized callers** count an amortized callee at its declared amortized
  bound without inspecting its potential changes. For a callee with only a
  plain bound, they add the callee's bound plus the net potential change of
  values the call mutates, consumes, or returns. They also count potential
  introduced directly by value construction and field writes.
- **Plain callers** count a callee's plain bound when present. A callee may
  state several plain bounds on one resource; each holds, so a call counts
  the least of them. When calling
  an amortized-only callee, they count its bound plus any net potential
  spent (potential saved by one call may offset potential spent by a later
  call, but never pays for caller steps). Pushing onto a freshly created
  empty list therefore satisfies a plain bound.
- **Capability method `O(...)` bounds** (plain or amortized) include changes
  in the provider's potential, checked in the `impl`. A `provide` block's
  enclosing plain bound pays for the provider's initial potential on entry.

#### Expected costs

```truss
fn parity(value: UInt64) -> Integer
  ensures result == value % 2
{
  value % 2
}

fn probe(count: UInt64) -> UInt64
  cost time O(count + count * parity(core.seed().point))
  cost expected time O(2 * count)
{
  proof {
    core.seed_total_is_bounded(fn(each) { parity(each.point) }, bound: 1)
  }
  count
}
```

- A program has one seed, `core.seed()`, of type `core.Seed`. The
  runtime draws it uniformly from the values of `core.Seed` when the program
  starts, and proofs know only that it is one of them.
- `TRUSS_SEED=point,scale,shift` in a program's environment sets its seed
  instead, so a run can be repeated.
- A constant whose value reads `core.seed()`, directly or through another
  constant, is computed when the program starts, after the seed is drawn,
  and before any other code runs. Constants that read each other start in
  the order of their reads. A constant `Set` or `Map` is such a constant,
  since its index hashes its keys. Proofs know such a constant only
  through the contracts of the calls that build it.
- `assert condition by evaluation` cannot read `core.seed()`: the
  condition is evaluated at compile time, and the seed is drawn at run
  time.
- A plain cost bound holds for every seed. `cost expected R O(f)` bounds the
  average over every seed of the cost, for every input.
- `expected` applies only to `O(...)` bounds on `time`, `allocations`, or
  `allocated_bytes`, never to a loop's `cost`.
- **An expected bound averages the function's plain bound** on the same
  resource, with the same `amortized`: the function must state a plain
  `cost R O(h)`, preferably one that names `core.seed()`. Because the actual
  cost is `O(h)` for every seed, the average of `h` bounds the average cost.
- **The average is taken by linearity.** `h` is expanded into a sum of
  products over `+`, `-`, `*`, and integer literals; any other subterm is a
  factor. In each product, the factors that name `core.seed()` form one
  term `t`, and the other factors are constant for the average. The proof
  must show that the sum, over the products, of the constant factors times
  `core.seed_total(fn(s) { t' })` (or times `core.seed_count()` when the
  product names no seed) is at most `f * core.seed_count()`, where `t'` is
  `t` with `core.seed()` replaced by `s`. A theorem called in a `proof`
  block, such as `core.seed_total_is_bounded`, bounds each
  `core.seed_total`.
- Callers count a callee's plain bound, never its expected bound. A function
  may state a worst-case plain bound beside one that names `core.seed()`,
  such as `O(log(n))` beside `O(1 + collisions(core.seed()))`, and callers
  count the least of them.

### Function types

```ebnf
function_type        = "fn" "(" list([ LOWER_NAME ":" ] [ mode ] type) ")" [ "->" type ] ;
function_type_clause = "uses" capability_list | "cost" cost
                     | "modifies" function_modified { "," function_modified }
                     | "requires" expression | "ensures" expression ;
function_modified    = modifies_target | "captures" ;
```

```truss
fn sort_by(items: mut List[Item], compare: fn(Item, Item) -> Ordering)
fn serve(handle: (fn(Request) -> Response uses Database, Log))
fn transform_slice(items: mut List[Int64], f: (fn(items: mut List[Int64]) modifies items[..]))
fn for_each(items: List[Item], visit: (fn(Item) modifies captures uses generic Granted))
```

- A function type without `uses` is pure; its `uses` cannot reference
  parameters.
- Cost bounds in a function type must be integer literals, as in
  `(fn(Item) cost time O(1) cost allocations <= 2)`. Value-dependent bounds
  belong in the enclosing function's `cost` clause via `time(visit)`.
- **A function type accepts only functions whose capabilities are a subset
  of its `uses`** (so omitting `RunForever` accepts only terminating
  functions).
- **A function type with `modifies` names every input and accepts only
  functions whose modified parts for each constrained `mut` parameter are a
  subset of its `modifies` clause.** A function type omitting `modifies`
  for a `mut` parameter accepts any function for that parameter.
- Function-type cost bounds match only bounds of the same kind (plain with
  plain, amortized with amortized).
- Clauses written after a definition's return type belong to the definition,
  not the return type.
- `requires` and `ensures` in a function type define a callback contract
  ([Callback contracts](#callback-contracts)).
- A function-typed parameter is non-escaping by default. Declaring it `own`
  allows storing it and restricts callers to non-capturing functions.
- **`modifies captures` accepts functions that modify the variables they
  capture,** which are lambdas whose `modifies` lists a variable
  ([Lambdas](#lambdas)). A function type without it accepts only functions
  that modify no captured variable.
- A function type with `modifies captures` accepts every function that its
  type without the clause accepts. A function whose type has the clause
  passes only to a parameter whose type has it too.
- `modifies captures` names no input, so it needs no named inputs. It is
  written only on the type of a function's parameter, not on a field's,
  result's, or binding's type.
- **A function that may modify its captures is called and passed only by its
  name.** No `let`, `var`, `for`, or `match` binding holds it, no `if`,
  `match`, or block yields it, and no type argument holds it, so it has no
  alias. Generic code cannot tell that a value of a type parameter may modify
  its captures. Calling the function, or passing it to a parameter whose type
  says `modifies captures`, changes the variables it captured, so:
  - two branches of a `parallel` or `concurrent` block cannot both call it or
    pass it on, and the body of a `parallel for` or `concurrent for` cannot
    ([Parallelism](#parallelism)), which prevents a data race on those
    variables;
  - a lambda that calls it or passes it on lists it in its `modifies`, and
    cannot assign it.
- **A function calls the functions it receives with `modifies captures`
  sequentially, one at a time.** Two such functions may modify the same
  variables, so two branches of a `parallel` or `concurrent` block cannot
  call or pass on two different ones either. In exchange, one call may take
  several arguments that modify the same variables: two lambdas that list
  the same variable, or one function passed through two parameters.
- A function whose parameter's type says `modifies captures` is an ordinary
  function value: `let run = for_each` binds it.

### Capability parameters

```truss
public fn for_each[Item](
  items: List[Item],
  visit: (fn(Item) uses generic Granted),
)
  uses generic Granted
  cost calls(visit) == items.length()
  cost time O(items.length() * time(visit))
```

A capability parameter propagates the capabilities (including `RunForever`)
used by callbacks.

- `generic Granted` refers to a capability parameter of the enclosing
  function, method, or theorem; every occurrence in the same signature
  denotes the same parameter without a separate declaration.
- Capability parameters appear only in `uses` clauses of functions, methods,
  theorems, and their bodies (never in types, constants, `impl`s, or tests).
- Any capability parameter in a definition's own `uses` must also appear in
  a parameter or return type.
- Calls infer capability parameters from the passed functions without
  explicit arguments ([Explicit type arguments](#explicit-type-arguments)),
  including `RunForever` from diverging callbacks and `Panic` from lambdas
  with inferred `Panic` ([Failure](#failure)).
- A definition lists `uses generic Granted` only if it invokes a callback
  using it; a function that only returns or stores the callback omits it:

  ```truss
  fn later(run: (fn() uses generic Granted)) -> (fn() uses generic Granted) {
    run
  }
  ```

- `for_each` terminates when the callbacks passed for `generic Granted`
  terminate. Inside its body, a diverging lambda calling `visit` has type
  `(fn() uses generic Granted, RunForever)`.
- An `impl` method must use the exact capability parameter names of its
  trait method.
- `O(items.length() * time(visit))` becomes unbounded when `visit` may
  diverge, so it holds for every `Granted`; a time bound that omits
  `time(visit)` requires `visit`'s type to bound its time.
- A type with a function field writes concrete capabilities in the field's
  type.

### Callback contracts

```truss
type Card(rank: UInt8, suit: UInt8)

fn pick[Item: Copyable](
  items: List[Item],
  choose: (fn(count: UInt64) -> UInt64 uses generic Granted requires count > 0 ensures result < count),
) -> Item
  uses generic Granted
  requires items.length() > 0
{
  items[choose(items.length())].copy()
}

fn deal(deck: List[Card]) -> Card
  uses Random
  requires deck.length() > 0
{
  pick(deck, choose: fn(count) { Random.next() % count })
}

fn Option[Value].map[Output](
  own self,
  transform: (fn(own Value) -> Output uses generic Granted),
) -> Option[Output]
  uses generic Granted
  ensures match self {
    Some(value) => result is Some(output) && transform.ensures(value, output)
    None => result is None
  }
  cost time O(time(transform))
  cost allocations <= allocations(transform)

fn halved(value: Option[Int64]) -> Option[Int64]
  ensures match value {
    Some(inner) => result is Some(half) && half == inner / 2
    None => result is None
  }
  cost allocations <= 0
{
  value.map(fn(inner) { inner / 2 })
}
```

A *callback contract* specifies the assumptions and guarantees for a
function parameter: the `requires` and `ensures` on the parameter's
function type, plus the terms `time(visit)`, `allocations(visit)`,
`allocated_bytes(visit)`, and `visit.ensures(...)`.

- **`requires` and `ensures` in a function type appear only at the top level
  of a definition's parameter type,** which must name its inputs. Both may
  reference those inputs and earlier parameters of the definition; `ensures`
  also binds `result` and `old(input)` for `mut` inputs.
- **The callee proves the callback's `requires` at each invocation and
  assumes its `ensures` afterward.**
- **Callers prove the passed function meets both clauses:** a lambda body
  may assume `requires` and must prove `ensures`; a named function must
  accept all inputs allowed by `requires` and satisfy `ensures` on them; a
  caller's own function parameter is accepted if its clauses imply the
  callee's. Other function values guarantee nothing.
- **An `impl` method keeps its trait method's callback contracts.** A
  parameter with no callback clauses inherits the trait's; if the `impl`
  restates them, its `requires` and `ensures` must be equivalent to the
  trait's under the method's precondition.
- **`visit.ensures(...)` is a specification-only relation** stating that the
  function passed for parameter `visit` may produce the given result for the
  given inputs (a `mut` input passes its entry value followed by its exit
  value, followed by the return value if non-`Unit`, as in
  `transform.ensures(value, output)`).
- **`visit.ensures` is a relation, not a mathematical function.** Each
  invocation establishes `visit.ensures` for that call alone; for a pure
  callback with no `mut` inputs and no `modifies captures`,
  `visit.ensures(value, output)` holds if and only if `output` is its unique
  result. A callback whose type says `modifies captures` may give different
  results for the same inputs, and so may a function that takes such a
  callback.
- **At a call site, callback contract terms resolve from the passed
  function:**

  | Passed function | `time(visit)`, `allocations(visit)`, `allocated_bytes(visit)` | `visit.ensures(...)` |
  |---|---|---|
  | Lambda | Bound on its body for all inputs | Holds when its body can return that result for those inputs; never known for a lambda with `modifies` |
  | Named function | Constant for `time O(n)`; `n` for `allocations`/`allocated_bytes` `<= n` or `== n` (literal `n`) | Holds when its `ensures` holds |
  | Caller's parameter | Caller's own cost term | Caller's own `visit.ensures` |

  Unbounded or `amortized` callbacks provide no value for the corresponding
  cost term, leaving any caller bound referencing that term unbounded.
- **Laws over callback behavior are written as implications over
  `visit.ensures`,** so callbacks satisfying the law inherit the conclusion
  while callbacks violating it lose only that conclusion:

  ```truss
  fn List[Element].max_by(
    self,
    compare: (fn(Element, Element) -> Ordering uses generic Granted),
  ) -> Option[view Element]
    uses generic Granted
    ensures (result is Some(_)) == (self.length() > 0)
    ensures self.model().is_totally_ordered_by(compare) ==> match result {
      Some(largest) => forall i in 0..self.length() => !compare.ensures(self[i], largest, Ordering.Greater)
      None => true
    }
  ```

## Methods

```truss
fn List[Element].with_capacity(capacity: UInt64) -> List[Element]

fn List[Element].push(mut self, item: own Element)

fn List[Element: Ordered].sort(mut self)
  modifies self[..]
  cost time O(self.length() * log(self.length()) * time(Element.compare))

fn List[Element].zip[Other](self, other: List[Other]) -> Zipped[Element, Other]
```

- A method is declared as `fn Type.name`. A method whose first parameter is
  `self` can be called with dot syntax, and every method can be called via
  its type name (`List.length(names)` is equivalent to `names.length()`).
- **Naming a method as a value produces a function taking `self` first**
  (`Point.size` has type `fn(Point) -> Int64`). A trait method may be named
  via an implementing type (`Point.size`), a bounded type parameter
  (`Value.size`), or the trait itself (`Measure.size`, resolving `Self` from
  the expected type).
- `self` has the type named before `.`, written `self`, `mut self`, or
  `own self`.
- The type's generic parameters (with any additional bounds needed by the
  method) appear before `.`, and the method exists only when those bounds
  hold. The method's own generic parameters follow its name.
- A method must be defined in its type's package, where the type is visible.
  From another module in the package, qualify the type with its module:
  `fn hourly.Forecast.summary(self) -> String`.
- **Truss has no overloading.** Every method on a type or trait has a unique
  name.

### Lending methods

A *lending* method declares `lends mut` instead of `->` to lend its caller
`mut` access to a place of its first parameter for the rest of the caller's
statement.

```truss
fn Grid.cell(mut self, position: Position) lends mut Cell {
  mut self.cells[position.row * self.width + position.column]
}

mut grid.cell(position).visit()
```

- **A lending method takes its first parameter `mut` and lends a place of
  it,** written `mut part`, or a place that a lending call on it lends. It
  never lends a part of an owned local or of another parameter, which would
  dangle once the method returns.
- **A lent part is a place, never a value.** A lending method cannot lend a
  constructed record or variant, a literal, or the value a call returns:
  the caller's changes to such a value would be written nowhere. Lend each
  place from a method of its own, or return the value with `->`.
- **`lends` without `mut` is an error.** A method gives read access to a
  part by returning a view, as in `-> view Cell` or `-> Option[view Cell]`
  ([Views](#views)).
- **No code in the method runs after it lends.** Owned locals of the method
  are dropped when it lends, before the caller uses the lent part.
- **The lend lasts for the rest of the caller's statement,** even if the
  statement exits early.
- **In an `if` or `while` condition, the lend ends after the condition** if
  every variable bound by the condition is a copy (a non-view `Plain`
  binding without `mut`), allowing the guarded block to use the receiver.
  Otherwise the lend lasts through the then-block or loop body. A lend
  never extends into an `else` block.
- **In `match`, each arm decides independently** using the scrutinees,
  patterns, and guard as the condition and the arm body as the guarded
  block. A scrutinee's lend stays active while testing arms; a failing guard
  ends its lends before testing the next arm.
- **While lent, the entire receiver is borrowed:** the statement cannot use
  the receiver elsewhere, which prevents a data race on the lent part.
  Disjoint elements or ranges of the same `List` or `Array` may be lent
  simultaneously when the prover verifies non-overlap.
- The lent part is mutated without repeating `mut`.
- **A lent part cannot be kept:** it cannot be moved, returned, stored, or
  bound with `let` except by copying it.
- **A lending method cannot be named as a function value.**

#### Contracts of lending methods

```truss
impl core.IterableMut for List[Element] {
  fn element_mut(mut self, position: UInt64) lends mut Element
    requires position < self.count()
    ensures identical(result, old(self.model())[position])
    ensures identical(self.model(), old(self.model()).update(position, value: final(result)))
  {
    mut self[position]
  }
}
```

- **An `ensures` mentioning `result` without `final(result)` holds at the
  point of the lend:** `result` is the lent part, and parameter names refer
  to their values at that point (callers know other `mut` parameters only
  via `old`).
- **Every other `ensures` holds when the lend ends,** describing the
  receiver after the caller finishes mutating the lent part. Other `mut`
  parameters in such clauses still refer to their values at the point of
  the lend (not later writes by the caller).
- **`final(result)` denotes the lent part when the lend ends** (while
  `result` still denotes the part as initially lent).
- **Callers must restore the invariant of any `mut`-lent part before the
  lend ends.**

### Cursors

A *cursor* yields owned values one at a time by implementing
`core.Cursor`:

```truss
trait Cursor {
  type Element
  capability Uses
  fn next(mut self) -> Option[Self.Element]
    uses Self.Uses
}
```

```truss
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
```

- `next()` returns `Some` of the next owned value, or `None` when exhausted.
- `Uses` declares the capabilities used by `next()`, resolved from the
  providers in scope at each call site.

A terminating cursor implements `core.FiniteCursor`:

```truss
trait FiniteCursor: Cursor {
  fn remaining(self) -> UInt64

  fn next(mut self) -> Option[Self.Element]
    uses Self.Uses
    ensures (result is Some(_)) ==> self.remaining() < old(self.remaining())
}

impl core.FiniteCursor for Countdown {
  fn remaining(self) -> UInt64
    ensures result == self.left
  {
    self.left
  }
}
```

- `core.FiniteCursor` restates `next` to ensure that returning `Some`
  strictly decreases `remaining()` ([Traits and laws](#traits-and-laws)).
- Loops over a `core.FiniteCursor` terminate without an explicit
  `decreases` clause ([Loops](#loops)). Potentially infinite cursors (such
  as a channel's `Messages`) implement only `core.Cursor`.

## Statements and blocks

```ebnf
block     = "{" lines(statement) "}" ;

statement = "let" binding_pattern "=" expression [ "else" block ]
          | "var" binding_pattern "=" expression [ "else" block ]
          | expression [ assignment_operator expression ]
          | "for" binding_pattern "in" expression { loop_clause } block
          | "while" expression { loop_clause } block
          | "parallel" block
          | "parallel" "for" binding_pattern "in" expression { loop_clause } block
          | "concurrent" block
          | "concurrent" "for" binding_pattern "in" expression { loop_clause } block
          | "proof" block
          | "assert" expression [ "by" ( "bit_vector" | "evaluation" ) ] ;

binding_pattern = pattern [ ":" type ] | tuple_pattern ;
assignment_operator = "=" | "+=" | "-=" | "*=" | "/=" | "%="
                    | "&=" | "|=" | "^=" | "<<=" | ">>=" ;
loop_clause = ( "invariant" expression | "decreases" expression { "," expression }
              | "cost" cost ) [ "when" condition ] ;
```

```truss
fn summarize(scores: List[Int64]) -> Result[Summary, SummaryError] {
  let count = scores.length()
  var best = 0
  for score in scores {
    if score > best { best = score }
  }
  let average = compute_average(scores)?
  Ok(Summary(count, best, average))
}
```

- `let` binds immutable names and `var` mutable ones.
- A block's value is its last expression. Blocks, `if`, and `match` are
  expressions.
- The left side of an assignment is a place.
- **Every value is used.** A statement whose value is not `Unit` is an error;
  `let _ = expression` discards a value.
- **A comparison of a place with itself is an error** outside specifications
  (as in `x != x` or `items[i] < items[i]`).
- `return`, `break`, `continue`, and `unreachable` have type `Never`. `break`
  and `continue` appear only in loops.
- `assert` appears only in tests, theorems, and proofs. In a proof it is
  proven, and in a test it is checked when the test runs.
- `assert condition by bit_vector` is proven standalone with exact bitwise
  semantics for all values of the integer and boolean variables it names.
  Any context fact needed from the surrounding proof must be stated as an
  implication: `assert used < 64 ==> (word >> used) == 0 by bit_vector`.
- `assert condition by evaluation` is proven by evaluating `condition` as a
  constant expression ([Constants](#constants)) at compile time, with no
  type parameters from the enclosing scope (it is never evaluated at run
  time). Even inside a theorem, `condition` is checked as runnable pure code
  and must satisfy every callee's `requires`. Evaluating to `false` or
  hitting a `todo` is an error.

### Patterns

```ebnf
pattern         = pattern_primary { "|" pattern_primary } ;
pattern_primary = "_"
                | LOWER_NAME
                | range_end [ ( ".." | "..=" ) range_end ]
                | UPPER_NAME [ pattern_fields ]
                | pattern_fields ;
range_end       = literal_pattern | constant ;
literal_pattern = [ "-" ] INTEGER | "true" | "false" | plain_string
                | [ module_path "." ] TAGGED_STRING ;
constant        = module_path "." LOWER_NAME
                | [ module_path "." ] UPPER_NAME "." LOWER_NAME ;
pattern_fields  = "(" list(pattern_field) ")" ;
pattern_field   = LOWER_NAME ":" pattern | pattern | ".." ;
tuple_pattern   = pattern "," pattern { "," pattern } ;
```

```truss
match shape {
  Circle(radius, ..) => todo
  Rectangle(corner, opposite_corner) => todo
  Empty => todo
}

match status_code {
  http.ok => todo
  301 | 302 | 307 => todo
  500..=599 => todo
  code if code >= 400 => todo
  _ => todo
}
```

- A variant pattern names the variant without its type or its module, and
  the variant is looked up in the type of the scrutinee. A record pattern
  has no type name.
- A bare name that matches a field binds that field to a variable of the
  same name. `field: pattern` matches one field. In a record or variant with
  exactly one field, a bare pattern matches that field.
- Fields can be written in any order, and `..`, the remaining fields, comes
  last.
- A bare name always binds in a pattern. Constants must be qualified with
  their module or type (`http.ok` or `Status.teapot`) and must have
  structural equality ([Equality](#equality)). For `match` exhaustiveness,
  only constants without function calls expose their concrete value.
- Range patterns match integers and characters.
- A tuple pattern matches a tuple type, one pattern per field in declaration
  order, without parentheses, and only as the entire pattern of `let`,
  `var`, or `for`.
- In a tuple pattern, a bare name matching a different field of the type is
  an error.
- Every alternative of an or-pattern binds the same names, with the same
  types.
- A pattern in `let`, `var`, `for`, or a lambda's parameters matches every
  value of its type.

### `match`

```ebnf
match = "match" expression { "," expression } "{" lines(arm) "}" ;
arm   = pattern { "," pattern } [ "if" expression ] "=>" statement ;
```

- An arm's body is a statement. When the `match` is used as a value, an arm
  whose body is not an expression has type `Unit`.
- A guard takes the arm only when the patterns match and the guard is true.
- **A `match` covers every case.** An arm with a guard never counts toward
  covering its patterns.
- A `match` on several values has one pattern per value in each arm, with
  exhaustiveness checked across all scrutinees together.

### `is`

```truss
if response is Ok(body) && body.length() > 0 {
  render(body)
}

while mut queue.pop() is Some(task) {
  run(task)
}
```

`value is pattern` is `true` when the value matches. The names the pattern
binds are in scope only where the test holds: in the rest of an `&&` chain, on
the right of `==>`, in the block of the `if` or `while`, and in an arm whose
guard contains the test. Bindings introduced on the left of `==>` do not escape
the implication.

### `let ... else`

```truss
let Some(user) = find_user(id) else {
  return Err(LoginError.UnknownUser(id))
}
greet(user)
```

- The names the pattern binds are in scope in the rest of the enclosing
  block.
- The `else` block has type `Never`.
- The expression before `else` does not end with `}`.

### Updating records

```ebnf
update = [ LOWER_NAME { "." LOWER_NAME } ":" ] expression ;
```

```truss
type Point(x: Float64, y: Float64)

type LogLevel =
  | Information
  | Warning

type Server(host: String, port: Int64)

type Config(server: Server, log_level: LogLevel)

fn moved(origin: Point) -> Point {
  origin with (x: 1.0)
}

fn production(config: own Config) -> Config {
  own config with (server.port: 443, log_level: LogLevel.Warning)
}
```

- `base with (updates)` means copying the base into a new variable,
  assigning its fields, and returning it.
- The base is passed as an `own` argument is: a base that is a place takes
  `own`, unless it copies implicitly.
- The updates follow the rules of a construction's arguments, with a path
  of fields for a label: each names a field of the record once, a bare name
  goes to the field it names, as in `with (own name)`, and each value is
  passed to its field as an `own` argument is.
- `a.b: value` builds `a` anew with `b` updated, so it names `a`, and no
  other update names `a` itself.
- `with` works on records, and updates only fields visible at that point.

### Lambdas

```ebnf
lambda           = "fn" "(" list(lambda_parameter) ")"
                   [ "modifies" lambda_modified { "," lambda_modified } ] block ;
lambda_parameter = pattern [ ":" [ mode ] type ] ;
lambda_modified  = LOWER_NAME | "self" ;
```

```truss
let passing = scores.filter(fn(score) { score >= threshold })
mut scores.update_each(fn(score) { score = score / 2 })
let halve = fn(score: UInt8) { score / 2 }
for_each(scores, fn(score) modifies highest { highest = max(highest, score) })
```

- A lambda's parameter modes and types come from the function type it is
  passed as. An annotation states them as a function's parameter does, so
  `score: UInt8` is read-only and `score: mut UInt8` is `mut`. An
  annotation must state the mode and the type that the function type gives:
  it never converts the argument.
- A lambda that nothing passes as a function type takes its parameter modes
  and types from its annotations: `halve` has the type
  `fn(UInt8) -> UInt8`.
- Types are inferred from the outside in, never from the lambda's body.
  Each parameter's type is decided before the body is checked, by the
  function type or by the annotation, and a parameter whose type neither
  decides is an error.
- A lambda declares no result type. Its result type is the type of its
  body's value, converted to the function type's result.
- A lambda captures local variables by view. A lambda that captures a
  variable is a view; one that captures none can be returned, stored, and
  moved.
- **A lambda views each variable it captures, not only what the variable
  views.** It cannot outlive the scope of a captured variable, even of a
  variable that is itself a view: a lambda that captures a loop variable
  cannot outlive its iteration. The lambda would otherwise read the
  variable after its scope ends, a dangling view.
- **A lambda mutates a captured variable only if its `modifies` lists it.**
  Each listed name is a `var`, a `mut` parameter, a `mut` loop variable,
  `mut self`, a `mut` parameter of an enclosing lambda, a variable that an
  enclosing lambda's `modifies` lists, or a parameter whose type says
  `modifies captures`. A lambda captures every variable it lists.
- **A listed variable's type holds no view and no function,** except for a
  listed parameter whose type says `modifies captures`, which the lambda
  calls or passes on and cannot assign. The lambda could otherwise store in
  the variable a view of a value that is freed before the variable is, a
  dangling view.
- **A lambda with `modifies` is passed only as an argument written in the
  call's parentheses, to a parameter whose function type says
  `modifies captures`** ([Function types](#function-types)). Its listed
  variables are lent `mut` for that call, as `mut` arguments: no other
  argument of the call may use or view them, except another lambda that
  lists them too or a function passed to a parameter whose type says
  `modifies captures`; no other variable that the lambda captures may view
  them; and no other branch of a `parallel` or `concurrent` block may use them
  while the call runs. Such a lambda cannot be bound, stored,
  or returned.
- Inside the lambda, a listed variable is lent `mut` as a `mut` parameter is:
  the lambda may move out of it, and reinitializes it before it returns.
- **In proofs, a lambda with `modifies` starts each call with an unknown value
  of each variable it lists,** one that satisfies its type's invariants, and
  proves that each satisfies them when the call ends. The caller proves that
  each listed variable satisfies its type's invariants when it passes the
  lambda, and after the call knows only that each still does. A `for` loop
  with an `invariant` keeps more facts about a variable it updates.
- A lambda's capabilities are inferred from its body, `RunForever` among
  them: a lambda uses it when its body holds a loop without a measure or
  calls a function that uses it.
- `return` and `?` exit the lambda. `break` and `continue` do not reach a
  loop outside it.
- A lambda is always passed inside the call's parentheses.

### Errors

```truss
fn load_config(file: files.Path) -> Result[Config, ConfigError]
  uses FileRead
{
  let text = FileRead.read_text(file).map_error(ConfigError.Unreadable)?
  let config = toml.parse(text).map_error(ConfigError.Malformed)?
  Ok(own config)
}
```

- `?` after a `Result` returns its error from the enclosing function
  unchanged, so the error type is the function's. `?` after an `Option` works
  in a function that returns an `Option`. `?` never converts.
- A variant with exactly one field can be used as a function.

### Loops

| Loop | Meaning |
|---|---|
| `for score in scores { ... }` | Read each element. |
| `for score in mut scores { ... }` | Mutate elements in place. |
| `for item in own items { ... }` | Move each element out. |
| `for item in make_items() { ... }` | Move each element out of a temporary. |
| `while low < high { ... }` | Loop while a condition holds. |

- **`for` loops dispatch through traits of `standard.core`:**

  | Loop | Required trait | Each iteration |
  |---|---|---|
  | `for item in items` | `core.Iterable` | The view `items.element(position)` returns |
  | `for item in mut items` | `core.IterableMut` | Lent `mut items.element_mut(position)` |
  | `for item in own items` | `core.IntoCursor` | Owns the next value from `items.cursor()` |
  | `for item in make_items()` | `core.IntoCursor`, else `core.Iterable` | Owns the next value from the temporary's `cursor()`, else a view of each element |
  | `for item in cursor` | `core.Cursor` | Owns the next value from `cursor.next()` |

  If an iterable does not implement the loop's trait, it falls back to
  `core.Cursor`; implementing neither is an error.
- **A loop owns a temporary iterable.** A temporary, such as the result of
  a call, is iterated as `own items` is: each element is moved out, and the
  body may keep it. Moving the temporary invalidates no name, so the loop
  takes no keyword, and `own` before a temporary is an error. A temporary
  whose type does not implement `core.IntoCursor`, such as `map.keys()` or
  a view, gives views of its elements. A borrowed iterable gives views of
  its elements: a place, a string literal, a view a call returned, or an
  element of a sequence.
- **Positional `for` loops** evaluate `items.count()` once and bind the view
  that `items.element(position)` returns (or lend
  `mut items.element_mut(position)`) for each `position` in `0..count`
  (`List` and `Array` bind element places `items[position]` directly without
  calling `element` or `element_mut`, and also implement `core.Iterable` and
  `core.IterableMut` for generic code).
  `for item in mut items[1..]` lends mutable range elements; views cannot be
  iterated `mut` ([Views](#views)).
- A `mut` loop mutates elements in place without changing `count` (as
  ensured by `core.IterableMut.element_mut`).
- `core.Iterable` and `core.IterableMut` methods are pure, so positional
  loops use no capabilities and always terminate. Effectful streams use
  `core.Cursor` with its `Uses` capability set.
- **Cursor `for` loops** pull `next()` until `None`, giving each iteration
  ownership of the yielded value. A cursor in a variable advances in place
  and can be resumed after `break`.
- A `for` loop's type annotation specifies the element type without
  converting: `for index: UInt8 in 0..10` and
  `for (index, element): Indexed[UInt8] in data.enumerate()`.
- `while true` with no `break` has type `Never`.
- `invariant` holds on loop entry (before each iteration) and on loop exit.
- **Loop proofs preserve unmodified parts:** the loop modifies only places
  assigned, passed `mut`, lent `mut`, or named by callees' `modifies`. At
  iteration start, modified parts are known only through loop invariants,
  while unmodified fields (such as `reader.lines` when only
  `reader.position` changes) keep their prior facts.
- `decreases` states a non-negative integer measure that strictly decreases
  each iteration (checked even in functions with `RunForever`). A `while`
  loop compares its measure before each condition evaluation, so mutations
  inside the condition count toward the iteration.
- A loop with `decreases ... when C` uses `RunForever unless C`.
- A `for` loop over a `cursor` of type `T` with no written measure defaults
  to `decreases cursor.remaining() when T: core.FiniteCursor` (so
  `ListCursor` terminates automatically, and generic `Items: core.Cursor`
  uses `RunForever unless Items: core.FiniteCursor`).
- In a function without `RunForever`, a `while` loop with no written measure
  whose condition is (or starts an `&&` chain with) a pure `<`, `<=`, `>`,
  or `>=` comparison of two integers or characters (such as
  `while at < text.length() && text.byte(at) == 32`) defaults to the
  distance between them. Float comparisons have no default measure.
- **Any loop without a measure uses `RunForever`**
  ([Termination](#termination)). Range and positional collection loops
  always terminate.
- In clauses on a range loop, the loop variable holds the next index
  (`start` on entry, `end` after `start..end`, and `end + 1` after
  `start..=end`).
- In clauses on any `for` loop, `visited` is the `Sequence` of values from
  prior iterations (indices for a range; shadowed by any local named
  `visited`). Clauses on non-range loops cannot name the loop variable.
- In a positional collection loop, `visited[i]` equals `items[i]` (for
  `List`/`Array`) or `items.element(i)`.
- When a cursor's `model()` is a `Sequence[Element]` (such as
  `ListCursor`), `visited` followed by `cursor.model()` equals the cursor's
  initial model, so `visited` equals the full model at loop exit. If a
  loop's clauses mention `visited`, the loop verifies that `next()` pops the
  head of `model()` and returns `None` only when `model()` is empty.
- A loop's `cost` clause bounds the loop's cumulative cost before each
  iteration (before evaluating a `while` condition or calling `next()` on a
  cursor), at loop exit, and at any `break` (where the breaking iteration
  counts as visited). Loop costs cannot be `amortized` and may reference
  in-scope variables, `visited`, and range indices:

  ```truss
  fn sum_all(rows: List[List[Int64]]) -> Int64
    cost time O(rows.length() + rows.model().sum(fn(cells) { cells.length() }))
  {
    var total = 0
    for row in rows
      cost time O(visited.length() + visited.sum(fn(cells) { cells.length() }))
    {
      for cell in row {
        total = total.saturating_add(cell)
      }
    }
    total
  }
  ```

- **A loop's `cost` excludes the final terminating test,** whose cost is
  added after the loop:

  | Loop | Final evaluation excluded from loop `cost` |
  |---|---|
  | `while` | The condition, up to short-circuiting `&&` / `\|\|` |
  | `for` over a cursor | The final `next()` returning `None` |
  | `for` over a range or collection | None (`count()` runs once before the loop) |

  ```truss
  fn count_heads(limit: UInt32) -> UInt32
    uses Random
    cost calls(Random.next) == result + 1
  {
    var heads: UInt32 = 0
    while Random.next() % 2 == 0 && heads < limit
      invariant heads <= limit
      decreases limit - heads
      cost calls(Random.next) == heads
    {
      heads = heads + 1
    }
    heads
  }
  ```

### Ranges

- `start..end` excludes `end`, and `start..=end` includes it. `start..end` is
  empty when `start` is at or past `end`, and `start..=end` when `start` is
  past `end`.
- Two ranges of a `Countable` type, such as an integer type, `Character`, or
  `Date`, are equal when they hold the same values: `0..3 == 0..=2`, and
  every empty range equals every other.
- A range of characters holds the characters between its ends in the order
  of their code points.
- A range with no start or no end is allowed only directly in brackets, as in
  `items[2..]`.

### Collection literals

```ebnf
map_entry = expression ":" expression ;
```

| Literal | Value |
|---|---|
| `[2, 3, 5, 7]` | A `List`, or when expected an `Array`, `Sequence`, `FiniteSet`, or type implementing `list.FromElements` |
| `[]` | Empty collection of the same |
| `["http": 80, "https": 443]` | A `Map`, or when expected a `FiniteMap` or type implementing `map.FromEntries` |
| `[:]` | Empty map of the same |

```truss
impl list.FromElements for Stack[Element] {
  type Element = Element

  fn from_elements(elements: own List[Element]) -> Stack[Element] {
    Stack(items: own elements)
  }
}

let pending: Stack[Int64] = [1, 2, 3]
```

- An `Array` literal has exactly as many elements as its type says.
- A non-empty list literal in a function body counts as one allocation, and
  an empty one as none.
- A type takes a list literal by implementing `list.FromElements`, and a
  map literal by implementing `map.FromEntries`. The literal's elements have the type's `Element`, and a map
  literal's keys and values its `Key` and its `Value`.
- Such a literal is a call of `from_elements` with the `List` of its
  elements, or of `from_entries` with a `List` of one `map.Entry` for each
  key and value, in the order written. It costs that list and that call.
- `from_entries` requires keys that are pairwise distinct by `==`, so a map
  literal's keys are proven distinct.
- A list literal may repeat an element, and `from_elements` decides which of
  two equal elements a collection keeps.

### Indexing

| Indexing | Meaning |
|---|---|
| `items[i]` | Element `i`, which is proven in bounds |
| `items[1..4]` | The range of elements 1 to 3, a `List`, whose bounds are proven |
| `items.model()[1..4]` | In a specification, the `Sequence` of positions 1 to 3 of a `Sequence`, whose bounds are proven |
| `ports[name]` | The value for `name`, which is proven present |
| `items[i] = value` | Replaces element `i` |
| `ports[own name] = 8080` | Inserts or replaces the value for `name` |

- **An element or range of a `List` or `Array` is a place,** like a record
  field, and calls no method. `items[i]` names element `i` and `items[1..4]`
  names the slice of indices 1 to 3 (type `List[Element]`). `let first = names[0]`
  views the element, `names[0].count += 1` mutates it in place, and
  `mut names[1..]` passes the range `mut` ([Views](#views)). Strings are
  sliced with `part` and `substring`, not `[]`.
- A `Sequence` slice in a specification is a value, not a place, with
  `Integer` bounds. `items[start..stop]` is `items.range(start, stop)`,
  whose contract in `standard.specification` states the slice's length and
  elements.
- Indices and slice bounds evaluate before accessing the target (so
  `items[grow(mut items)]` checks against the post-`grow` length) and are
  checked even if the result is discarded (`let _ = items[2]`).
- Other types support `[]` via the traits `core.Index` (a returned view),
  `core.IndexMut` (`mut` lend for in-place mutation such as
  `entries[key] += 1`), and `core.IndexAssign` (`collection[key] = value`
  calling `assign`, subject to `accepts_key`). `List` and `Array`
  implement `core.Index` and `core.IndexMut` for generic code. If a type
  implements `core.IndexMut` without `core.IndexAssign`, assignment
  replaces the `mut`-lent element directly.
- All methods of `core.Index`, `core.IndexMut`, and `core.IndexAssign`
  terminate (none may use `RunForever`).
- Strings cannot be indexed.

## Expressions

```ebnf
expression = "echo" expression
           | "return" [ expression ]
           | implication
           | bitwise ;

implication = [ logical "==>" ] ( logical | quantified ) ;
quantified  = quantifier
            | comparison { "&&" comparison } "&&" quantifier
            | comparison { "||" comparison } "||" quantifier ;
quantifier  = ( "forall" | "exists" ) binder "=>" expression ;
binder      = pattern "in" expression | LOWER_NAME ":" type ;

logical     = comparison { "&&" comparison }
            | comparison "||" comparison { "||" comparison } ;

comparison  = range [ comparison_operator range ]
            | range "is" pattern ;
comparison_operator = "==" | "!=" | "<" | "<=" | ">" | ">=" ;

range          = additive [ ( ".." | "..=" ) additive ] ;
additive       = multiplicative { ( "+" | "-" ) multiplicative } ;
multiplicative = prefix { ( "*" | "/" | "%" ) prefix } ;

bitwise    = prefix "&" prefix { "&" prefix }
           | prefix "|" prefix { "|" prefix }
           | prefix "^" prefix { "^" prefix }
           | prefix ( "<<" | ">>" ) prefix { ( "<<" | ">>" ) prefix } ;

prefix     = ( "-" | "!" | "~" ) prefix
           | ( "mut" | "own" ) postfix
           | postfix ;

postfix    = primary { "." LOWER_NAME
                     | "." UPPER_NAME
                     | "." TAGGED_STRING
                     | "[" brackets "]"
                     | "(" list(argument) ")"
                     | "?"
                     | "with" "(" list(update) ")" } ;
brackets   = bracket_item { "," bracket_item } [ "," ]
           | [ additive ] ".." [ additive ]
           | [ additive ] "..=" additive ;
bracket_item = expression | UPPER_NAME "=" type | "view" type ;

primary    = INTEGER | FLOAT | STRING | TAGGED_STRING
           | "true" | "false" | "todo" | "unreachable" | "break" | "continue"
           | "self" | "Self"
           | LOWER_NAME
           | UPPER_NAME
           | "(" expression ")"
           | "[" list(expression) "]"
           | "[" ":" "]"
           | "[" map_entry { "," map_entry } [ "," ] "]"
           | lambda
           | if
           | match
           | provide
           | block ;

if         = "if" expression block [ "else" ( if | block ) ] ;
```

- The grammar is the precedence: precedence is a partial order. Bitwise
  operators combine only with themselves, `&&` and `||` do not mix,
  comparisons, `is`, ranges, and `==>` do not chain, and `!` cannot be the
  left operand of `is`. Each of those needs parentheses.
- `return` and `echo` take everything after them. A `{` right after
  `return`, on the same line, starts the returned value.
- The brackets after a name in an expression hold expressions, which cover
  type names and their arguments but not function types.

### Operators

`==` and `!=` call the `Equal` trait, and `<`, `<=`, `>`, and `>=` call
`Ordered`. Both sides have the same type, or one side is a view that the
other converts to (see [Views](#views)). Functions cannot be compared. `!`
works on `Bool`, `~` on integers, and negation on signed integers and
floats.

The arithmetic operators call traits of `standard.core` with a type
parameter for the right side and an associated type for the result:

| Operator | Trait | Defined where |
|---|---|---|
| `a + b` | `core.Add[Right]` | `add_is_defined(right)` |
| `a - b` | `core.Subtract[Right]` | `subtract_is_defined(right)` |
| `a * b` | `core.Multiply[Right]` | `multiply_is_defined(right)` |
| `a / b` | `core.Divide[Right]` | `divide_is_defined(right)` |
| `a % b` | `core.Remainder[Right]` | `remainder_is_defined(right)` |
| `-a` | `core.Negate` | `negate_is_defined()` |

```truss
public trait Add[Right] {
  type Output

  fn add_is_defined(self, right: Right) -> Bool

  fn add(self, right: Right) -> Self.Output
    uses Panic unless self.add_is_defined(right)
}
```

- Each arithmetic trait method terminates and uses `Panic unless` its
  `_is_defined` predicate holds: functions without `Panic` prove it, and
  functions with `Panic` panic when it fails. For fixed-width integers, an
  operation is defined when its result fits the type (and for `/` and `%`,
  the divisor is nonzero and the operation is not `minimum / -1`). Float
  operations are defined everywhere.
- The built-in number types implement these traits only with themselves on
  both sides. The bitwise operators and shifts work only on the built-in
  integer types.

#### Compound assignment

- `a += b` and the other compound assignments are statements whose left side
  is a place. `a += b` means `a = a + b` with the place evaluated and
  checked once.

#### Evaluation order

- Operands, arguments, and fields are evaluated in the order written.
- `target = value` evaluates `value`, then the index keys of `target`, and
  then stores.
- `target += operand` evaluates `operand`, then the index keys of `target`,
  once, then takes the old value of `target` and stores the result. A `?`
  that returns from `operand` leaves `target` unchanged.
- `&&`, `||`, and `==>` evaluate their right side only when the left does
  not decide the result.

### Integers

- **No integer operation overflows silently.** An operation that could
  overflow is proven not to, panics in code that has `Panic` (see
  [Failure](#failure)), or is the standard library's checked, wrapping, or
  saturating method.
- `/` rounds toward zero, and `%` has the sign of its left operand.
- `>>` on a signed integer copies the sign bit, and on an unsigned integer
  shifts in zeros. A shift amount is any unsigned integer type, proven
  smaller than the bit width of the value.
- The traits `FixedWidthInteger`, `SignedInteger`, and `UnsignedInteger` are
  sealed: only the built-in integer types implement them. A method that every
  integer type has is declared in one of them.

### Floats

- The trait `FloatingPoint` is sealed: only `Float32` and `Float64`
  implement it. A method that both float types have is declared in it.
- Float arithmetic follows IEEE 754. NaN and infinity are values, so no
  float operation fails.
- Float results are the same on every platform. The operations IEEE 754
  defines exactly are never contracted or reordered.
- `==` treats every NaN as equal to every other NaN, and otherwise follows
  IEEE 754, so `-0.0 == 0.0`. In ordering, NaN comes after every number.

## Failure

Only code holding `Panic` may panic (via `Panic.crash`, a panicking callee
such as `expect`, or a failing integer operation). Out-of-memory and stack
overflow are the only untracked exceptions.

No allocation holds more than `core.maximum_length` (`Int64.maximum`)
elements, so `String.length()` and `List.length()` ensure
`result <= core.maximum_length` and adding two lengths cannot overflow
`UInt64`.

Potentially failing operations (integer overflow, division or remainder by
zero, out-of-bounds indexing or slicing, oversize shifts, and `unreachable`)
are compile-time proof obligations in every function and test. Unproven
operations fail to compile unless handled by:

1. Proving the condition locally (such as with an `if`).
2. Requiring it with `requires`.
3. Calling a checked method returning `Option` or `Result` (such as
   `checked_add` or `get`).
4. For integer operations only, declaring `uses Panic`.

**In functions holding `Panic`, failing integer operations panic
automatically** instead of requiring proofs. Indexing, slicing, and
`unreachable` remain proof obligations even with `Panic`.

- Functions with `Panic unless C` still prove integer operations when `C`
  holds.
- A lambda has `Panic` if its expected function type includes `Panic`, or if
  its capabilities are inferred inside a scope holding `Panic` (for integer
  operations).
- `unreachable` can be satisfied only by proving it unreachable.
- `Panic` is a built-in capability that cannot be provided, so panics cannot
  be caught. `Panic.crash(message)` prints its message and source location
  to standard error and exits the process with a nonzero status without
  running further Truss code. Failing integer operations panic similarly.

## Capabilities

```ebnf
capability = "capability" UPPER_NAME "{" lines(signature) "}" ;
provide    = "provide" expression { "," expression } block ;
```

```truss
capability Random {
  fn next() -> UInt64
}

fn roll_die() -> UInt64
  uses Random
{
  Random.next() % 6 + 1
}

type LoadedDie(face: UInt64)

impl Random for LoadedDie {
  fn next(self) -> UInt64 { self.face }
}

let rolled = provide LoadedDie(face: 5) {
  roll_die()
}
```

- Code calls a capability's methods through its name, as in `Random.next()`,
  and never calls an implementation directly.
- An implementation is a type with an `impl`. Its methods take `self`, or
  `mut self` where they mutate its state, and then the capability's
  parameters without their defaults: a call fills a default in from the
  capability's method, so an implementation receives every argument.
- `provide implementation, ... { body }` runs the body with the given
  implementations, passed as arguments are: a place is written with `mut`
  when its methods mutate it, and it holds the mutations afterward, on
  every path out of the body, a `return` or a `break` among them.
- Providing a type provides every capability it implements.
- An `impl` with a `uses` clause can use those capabilities, and providing
  it requires them. Otherwise an `impl`'s methods use only the capabilities
  their trait or capability declares.
- **Inside an implementation, a call of the capability it implements goes to
  the next provider out.** So an implementation can check each call and pass
  it on, which narrows the capability.
- **A capability method returns to its caller once,** unless its result
  type is `Never`, as for `Panic.crash`.
- A capability's method keeps no view it is given, and returns no view of its
  implementation's state.

### Standard capabilities

These capabilities are in the prelude:

| Capability | Allows |
|---|---|
| `Console` | Reading standard input, writing standard output and standard error |
| `FileRead` | Opening files to read, reading files, and listing directories |
| `FileWrite` | Creating, writing, renaming, and deleting files |
| `NetworkClient` | Opening outgoing connections and looking up names |
| `NetworkServer` | Listening for incoming connections |
| `Handles` | Using open handles: files, connections, listeners, and running programs |
| `Clock` | The current time, a monotonic clock, and sleeping |
| `Random` | Random numbers from the operating system |
| `Environment` | Environment variables, the current directory, and the platform |
| `Processes` | Running other programs |
| `Signals` | Waiting for a signal sent to the program |
| `Tasks` | Running `concurrent` code |
| `Log` | Writing to the program's log |
| `Panic` | Ending the program |
| `RunForever` | Running a loop or a recursion that no measure bounds (see [Termination](#termination)) |

`Panic`, `RunForever`, and `System` are *built-in* capabilities: the
compiler gives each its meaning, and no `impl` implements any of them. The
runtime holds a *real implementation* of every other standard capability.
A capability that a package declares has no real implementation. An
intrinsic that reaches the operating system uses `System`, which no
package but the standard library can name. The runtime grants `System`
only to the real implementations.

### Handles

A handle is a value that stands for something the operating system holds,
such as an open file. It is released when its owner is done with it, on
every path, and releasing it runs no Truss code and never fails.

### main

A program starts at the `main` of its package's root module, the files in the
directory of its manifest:

```truss
fn main(arguments: List[String]) -> ExitCode
  uses Console, FileRead
{
  match Config.parse(arguments) {
    Ok(config) => run(config)
    Err(error) => {
      Console.print_error("${error}")
      ExitCode.failure
    }
  }
}
```

`main` has this signature. Its `uses` clause names only capabilities with
a real implementation, and the runtime provides those real implementations
and nothing else. The program ends when `main` returns or panics.

## Parallelism

```truss
fn total_score(players: List[Player]) -> Int64
  cost time O(players.length())
{
  let halves = players.split_at(players.length() / 2)
  parallel {
    let left = sum_scores(halves.first)
    let right = sum_scores(halves.second)
  }
  left.saturating_add(right)
}
```

- A `parallel` block runs each statement directly inside it, a *branch*, at
  the same time, and ends when all have ended. A `let` in a branch is in
  scope after the block.
- **Branches cannot race.** Any branch may read any place, and a place that
  one branch mutates is used by no other branch. A call that passes a lambda
  with `modifies` mutates the variables that it lists, and two branches
  cannot both call or pass on one function that may modify its captures
  ([Function types](#function-types)).
- A branch uses no capability except `Panic` and `RunForever`, and only when
  the enclosing function has it, so a function containing `parallel` stays
  pure.
- A branch cannot exit the block with `return`, `break`, `continue`, or `?`.
- A `parallel` block has the result of running its branches in order, and
  its `time` is the sum of theirs.
- `parallel for` runs a loop's iterations at the same time, by the same
  rules. Its body mutates only its own element and its own variables, and
  may use `continue`.

## Concurrency

```truss
fn profile(id: UserId) -> Result[Profile, DatabaseError]
  uses Tasks, Database
{
  concurrent {
    let user = Database.user(id)?
    let orders = Database.orders(id)?
  }
  Ok(Profile(user: own user, orders: own orders))
}
```

- A `concurrent` block runs each branch as a task, and ends when every task
  has ended. A `concurrent for` runs each iteration as a task. The enclosing
  function declares `uses Tasks`.
- Branches follow the rules of `parallel` branches, except that they may use
  the capabilities of the code around them and may exit the block.
- **A branch that exits the block with `?`, `return`, or `break` cancels the
  other branches,** waits for them to end, and then exits. A branch that has
  not started does not start, and the first branch to exit decides where
  control goes. So after an early exit, a place that another branch or
  iteration mutates holds a value of its type, and which of its writes
  happened is not known.
- The code after the block does not run when a branch exits early, so a
  branch that moves a value out of a place reinitializes it before it ends.
- **In a cancelled task, blocking standard-capability calls return
  immediately:** `Err(SystemError.Cancelled)` for `Result`-returning calls,
  `None` for `Option`-returning calls, or early for `Unit`-returning calls.
  `Tasks.cancelled()` checks cancellation status. A task waiting to enter a
  `mut` provider still waits for exclusive access.
- A function waiting on another task (including any `concurrent` block or
  `concurrent for`) cannot state a `cost time` clause.

Iterations of `parallel for` and `concurrent for` execute concurrently, and
a `concurrent for` iteration may continue running after the loop advances.

- Read-only element iteration views elements for the entire loop on any
  collection.
- **Only `List` and `Array` support `mut` element iteration in `parallel for`
  and `concurrent for`.**
- **`concurrent for` over a cursor requires non-view (`Storable`) elements.**

### Shared state

When code inside a `provide mut` block can use `Tasks` (directly or via a
capability parameter), calls to that provider execute mutually exclusively.
Such a provider cannot declare a method taking a function parameter that
uses any capability other than `Panic` or `RunForever`. Providers without
`mut` execute concurrently without synchronization.

## Strings

- A string literal is an unnamed `String` constant. Reading, viewing, or
  binding it with `let` allocates nothing; using it where an owned `String`
  is required (`var`, `own` argument, or return value) copies it (1
  allocation if non-empty). The literal text of a
  [tagged template](#tagged-templates) follows the same rule.
- A string literal without `${...}` converts to a `view String` whose
  lifetime outlives every function.
- Every `String` and `view String` holds well-formed UTF-8 (shortest
  encodings of Unicode scalar values, no surrogates, no values above
  U+10FFFF).
- Offsets into text count bytes, and string views must start and end on
  UTF-8 character boundaries.
- There is no concatenation operator (`+` on strings is an error), and
  adjacent literals do not join.
- Every value in `${...}` must implement `Display`.

### Tagged templates

```truss
let query = SqlQuery"select name from users where id = ${user_id}"
let pattern = Regex"[a-z]+@${domain}"
```

- The tag is a type name without type arguments (optionally module-qualified,
  as in `sql.SqlQuery"select 1"`) and determines the result type.
- A tag implements `text.FromTemplate`, whose associated type
  `Interpolation` is the type each interpolated expression converts to, and
  whose `from_template` receives `text.Template[Interpolation]` (holding
  compiler-constructed `text.Literal` chunks and converted interpolations).
- Interpolated expressions not already of type `Interpolation` convert via
  `Interpolation`'s `From` `impl`. A place of a header type without `own`
  converts from its view when `Interpolation` implements `From` for that
  view (as `Regex"^${name}"` converts from `view String`), reading rather
  than moving the place.
- `is_valid_template` validates the literal chunks and is required by
  `from_template`.
- A tagged template desugars to `assert Tag.is_valid_template(literals) by
  evaluation` on an unnamed `List[text.Literal]` constant followed by
  `Tag.from_template(...)` ([Statements and blocks](#statements-and-blocks)).
  Malformed literals such as `Regex"[a-z"`, or a check reaching `todo`, are
  compile errors. If the tag references an enclosing type parameter,
  evaluation is skipped and `from_template`'s `requires` is proven normally.

```truss
impl text.FromTemplate for Regex {
  type Interpolation = RegexInterpolation

  fn is_valid_template(literals: List[text.Literal]) -> Bool {
    todo
  }

  fn from_template(template: text.Template[RegexInterpolation]) -> Regex {
    todo
  }
}
```

`Character"é"` holds one Unicode scalar value and `UInt8"\n"` holds one
ASCII byte, checked at compile time with no interpolation.

## Traits and laws

```ebnf
trait        = "trait" UPPER_NAME [ generics ] [ ":" bound ]
               "{" lines(trait_member) "}" ;
trait_member = signature [ body ]
             | "type" UPPER_NAME [ ":" bound ]
             | "capability" UPPER_NAME
             | "law" LOWER_NAME parameters { "requires" expression } block ;
signature    = "fn" LOWER_NAME [ generics ] parameters [ result ] { clause } ;

impl            = "impl" path_type "for" type_head [ "uses" capability_list ]
                  "{" lines(impl_member) "}" ;
impl_member     = function_member
                | "type" UPPER_NAME "=" type
                | "capability" UPPER_NAME "=" capability_use { "," capability_use } ;
function_member = signature body ;
```

```truss
trait Ordered: Equal {
  fn compare(self, other: Self) -> Ordering

  fn max(own self, other: own Self) -> Self {
    if self.compare(other) == Ordering.Less { other } else { self }
  }

  law transitive(first: Self, second: Self, third: Self)
    requires first <= second
    requires second <= third
  {
    first <= third
  }
}
```

- A `law` holds for every `impl` and every combination of arguments
  satisfying its `requires`.
- Each associated type, associated capability set, and law is declared once
  per trait and defined once per `impl`.
- A trait's contracts bind every `impl` and are proven for each.
- **An `impl` method repeats its trait method's signature** (generic
  parameters and bounds; parameter names, modes, and types without defaults;
  and return type), substituting `Self`, trait type arguments, and
  associated types. Generic parameter names, bound order, and function-type
  `cost` clause order may differ; capability parameter names must match
  ([Capability parameters](#capability-parameters)). Its `uses` must stay
  within the trait's.
- **An `impl` method may strengthen its trait's contract** by adding
  `ensures` and `cost` clauses, and any `unless` condition on a capability
  must be implied by the trait's. Direct calls use the `impl`'s contract;
  generic calls through a bound use the trait's.
- **An `impl` method keeps its trait's exact precondition.** It may restate
  `requires` in its own terms (as `List.at` writes `key < self.length()` for
  `core.Index`'s `self.contains_key(key)`), provided each implies the
  other.
- An `impl` method without a `cost time` clause inherits its trait's.
- **Supertraits:** A type must implement all required supertraits before
  implementing a subtrait, and bounds include supertraits. Supertrait
  dependencies cannot form a cycle.
- **Restating a supertrait method:** A subtrait may restate a supertrait's
  method (same signature, no body) to add `ensures` and `cost` clauses
  (such as `core.FiniteCursor` restating `core.Cursor.next`,
  [Cursors](#cursors)). The
  added clauses attach to the type's supertrait `impl` method and are proven
  by that method's body (conditionally under the subtrait `impl`'s bounds,
  if any). Callers through either the subtrait bound or the concrete type
  receive the added clauses.
- **A restating subtrait can be implemented only in the package that owns
  the type's supertrait `impl`,** and cannot restate a derived or
  compiler-provided `impl`.
- **Provided methods:** A trait method with a body is inherited by every
  `impl` unless overridden by a method keeping the trait's contract.
- **Defaults on trait methods:** Only a provided trait method may declare
  parameter defaults, and no `impl` may override or subtrait restate a
  method that has defaults.

### Implementations

- A type has at most one `impl` per trait and trait type arguments
  (regardless of the type's own generic parameters), and every `impl` is
  written for a concrete type (no blanket `impl`s).
- A generic `impl` places bounds on the implementing type's parameters, as
  in `impl Display for List[Element: Display]`.
- An `impl` must live in the package of the trait, the implementing type, or
  the outermost type of one of the trait's type arguments.
- Trait arguments in an `impl` or law proof cannot contain function types,
  associated types (such as `Items.Element` or `Self.Output`), or
  associated-type constraints (`Element = Int64`).
- An `impl` is in scope wherever its trait and referenced types are visible.
- For parameterized traits, `impl` selection uses inferred argument types
  alone, never the expected return type.
- Trait type arguments are inferred from call arguments or from a single
  matching bound on a type parameter, never by searching a concrete type's
  `impl`s: if `Pair` implements only `Bag[Int64]`, `pair.count()` is an
  error and must be written `Bag[Int64].count(pair)`.

### Associated types

```truss
trait Index {
  type Key
  type Output
  fn contains_key(self, key: Self.Key) -> Bool
  fn at(self, key: Self.Key) -> view Self.Output
    requires self.contains_key(key)
}
```

```truss
trait IntoCursor {
  type Cursor: Cursor
  fn cursor(own self) -> Self.Cursor
}
```

- Each `impl` binds associated types with `type Name = ...`.
- **Order of associated definitions:** An associated type (or capability
  set) in an `impl` may reference ones defined earlier in the same `impl`
  (such as `type Items = List[Self.Item]`) or in supertraits, but never
  itself or ones defined later.
- **Associated-type bounds hold for every `impl`:** given
  `type Cursor: Cursor` in `core.IntoCursor`, every `impl`'s chosen
  `Cursor` implements `core.Cursor`, so code bounded by
  `Source: core.IntoCursor` can call `core.Cursor` methods on
  `Source.Cursor`.
- **Disambiguation:** `Value.Part` or `Self.Part` must identify a unique
  trait (and trait arguments) among the bounds and supertraits, unless every
  matching trait fixes `Part` to the same type (as `FixedWidthInteger` fixes
  every operator's `Output` to `Self`). Ambiguities are resolved via a
  constrained type parameter such as
  `[Part, Value: First[Part = Part] + Second]`. The same rule applies to
  associated capability sets.

### Associated capability sets

```truss
impl core.Cursor for Chain[First: core.Cursor, Second: core.Cursor[Element = First.Element]] {
  type Element = First.Element
  capability Uses = First.Uses, Second.Uses
  fn next(mut self) -> Option[First.Element]
    uses Self.Uses
  { todo }
}

fn count[Source: core.Cursor](source: own Source) -> UInt64
  uses Source.Uses
```

- `capability Uses` in a trait declares a capability set that each `impl`
  defines from capabilities and its parameters' capability sets (defaulting
  to empty if omitted).
- `Self.Uses` and `Source.Uses` refer to the set in `uses` clauses, and
  callers require the set resolved for their concrete type arguments.
- Entries in a capability set accept `unless` conditions just like `uses`,
  as in
  `capability Uses = Source.Uses, RunForever unless Source: core.FiniteCursor`.
- Bounds cannot constrain capability sets, and `calls(...)` cannot count
  them.

### Equality

A type's equality is *structural* when `==` compares contents: two values are
equal exactly when they are the same variant and their fields are equal. The
built-in integers, `Bool`, `Character`, `Unit`, and `String`, whose `==`
compares text, have it, and so does a type that derives `Equal` when all its
fields do. A hand-written `Equal`, float equality, and an opaque type's
equality where its fields are hidden are not structural.

A type's equality is *identity* when equal values are `identical`, so
`a == b` implies `f(a) == f(b)` for every function `f`. The built-in
integers, `Bool`, `Character`, `Unit`, and the types of specifications have
it, and so does a type that derives `Equal` when the equality of all its
fields is identity. `String`'s equality is structural but not identity: two
equal strings can differ in `capacity()`.

### Deriving

```truss
type Priority =
  | Low
  | Normal
  | Urgent(deadline: Instant)
  derives Equal, Ordered
```

| Trait | Derived implementation |
|---|---|
| `Equal` | Equal variants with equal fields |
| `Hash` | `hash` hashes the discriminant of a variant, then each field in declaration order. `tiebreak` orders variants in declaration order, then fields in declaration order, each by its own `tiebreak`. Deriving `Hash` derives `Encode` too: `encoding` is the discriminant's encoding of a variant, followed by the concatenated encodings of the fields in declaration order |
| `Ordered` | Variants in declaration order, then fields in declaration order |
| `Default` | For a record, each field's written default, or its type's `default()` for a field without one. The value must meet the type's invariant |
| `serialization.Serialize` | A record as its fields by name, in declaration order. A variant with no fields as its name, and a variant with fields as a record of them under its name |
| `serialization.Deserialize` | The same form, read back. A missing field takes its default if it has one, and a missing field of type `Option` is `None`. Cannot be derived for a type with an `invariant` clause |
| `Copyable`, `Plain` | Nothing: a `public opaque` type declares that it copies (see [Copying](#copying)) |

- Every field has the trait, and a derived trait's required traits are
  derived too: `Ordered` and `Hash` need a derived `Equal`.
- A type derives each trait once.
- A generic type has a derived trait only where its parameters do.
- A derived implementation satisfies the trait's laws and is verified by
  the prover like a hand-written one.
- A derived `Equal`, `Ordered`, `Hash`, or `Default` whose body has a
  static cost bound exposes that cost to callers.
- `serialization.Deserialize` cannot be derived for a type with an
  `invariant` clause: write the `impl`, which checks the invariant before
  constructing the value.
- Every type has debug output, which needs no derive.

### Method lookup

- Dot-call lookup searches the receiver's inherent methods plus trait
  methods implemented for the type from the standard library, the calling
  package, and its direct manifest dependencies. Traits need not be
  imported.
- Lookup considers only methods and traits visible in the calling module
  ([Visibility](#visibility)), skipping inaccessible candidates.
- A view inherits its viewed type's read-only methods. An `Array` inherits
  `List`'s `self` and `mut self` methods for any name not defined by `Array`
  itself or its traits, passing the full range `values[..]` as receiver (so
  `values.contains(1)` is `List.contains(values[..], item: 1)`). In the
  conflict rules below, these `List` methods count as `Array`'s inherent
  methods.
- Qualified calls (`String.trim(name)`) pass `self` as the first unlabeled
  argument.
- Ambiguous dot-calls across unrelated traits are an error, resolved via
  qualified syntax (`Ordered.compare(first, second)`). A subtrait and its
  supertrait do not conflict.
- No module may see both an inherent method and a trait method on the same
  type with the same name.

## Tests

```ebnf
test = "test" plain_string [ "uses" capability_list ] block ;
```

```truss
test "config loads with defaults" uses RunForever {
  var disk = files.MemoryFiles.new().with_text(files.Path.new("app.toml"), contents: "")
  let config = provide mut disk, log.DiscardLog() {
    load_config(files.Path.new("app.toml"))
  }
  assert config == Ok(Config.default())
}
```

- `plain_string` is a `STRING` with no interpolation.
- A test declares the capabilities its code uses with `uses`, as a
  function does, or provides them. A test whose `uses` names a capability
  other than `Panic` or `RunForever` is *external*: it gets the real
  implementations of exactly those capabilities. Any other test is
  deterministic.
- A test's `uses` names only capabilities with a [real
  implementation](#standard-capabilities).
- A failed `assert` fails the test; otherwise subsequent statements may assume
  the asserted condition.
- Tests execute only when all proofs in their packages pass (`todo` proof
  holes do not fail).
- A panic fails only its test. A test that reaches a `todo` is incomplete.

## Proofs

```ebnf
theorem   = "theorem" LOWER_NAME [ generics ] parameters { clause } block ;
law_proof = "proof" path_type "." LOWER_NAME "for" type_head block ;
```

Every promise is proven before a program is built: contracts, invariants,
laws, loop invariants, and every operation that could fail.

```truss
theorem reverse_twice[Element](items: Sequence[Element])
  ensures identical(items.reversed().reversed(), items)
{
  assert forall i in 0..items.length() =>
    identical(items.reversed().reversed()[i], items[i])
}

proof Ordered.transitive for Box[Item: Ordered] {
  box_order_is_transitive(first, second: second, third: third)
}
```

```truss
theorem sorted_between(items: List[Int64], first: UInt64, second: UInt64)
  requires items.is_sorted()
  requires first <= second
  requires second < items.length()
  ensures items[first] <= items[second]
  decreases second - first
{
  if first < second {
    sorted_between(items, first: first, second: second - 1)
  }
}

theorem sorted_up_to(items: List[Int64], last: UInt64)
  requires items.is_sorted()
  requires last < items.length()
  ensures forall i in 0..last + 1 => items[i] <= items[last]
{
  assert forall i in 0..last + 1 => {
    sorted_between(items, first: i, second: last)
    items[i] <= items[last]
  }
}
```

- A theorem's `requires` are its assumptions, its `ensures` its conclusions,
  and its body the proof, using calls, `let`, `match`, `if`, and `assert`. An
  empty body asks the prover to prove it alone.
- Calling a theorem makes its `ensures` available. A theorem that calls
  itself on smaller input is a proof by induction, as `sorted_between` is.
- **A call in a quantifier's body is made for each value of the binder.**
  The prover proves its `requires` for every value, and its `ensures` holds
  for that value within the body. So a quantifier's body that calls a theorem
  and then states a fact proves the fact for every value. This is universal
  introduction, as in `sorted_up_to`.
- **A theorem is called only in specifications and proofs, and is not a
  value.** Its body is a proof and never runs.
- A `proof { }` block in a function body holds the statements that a
  theorem's body holds, and does not run.
- A law proof's body is checked as the law's body is: it names the law's
  read-only parameters, `Self` is its type, and the law's `requires` hold. A
  proof for a generic `impl` names the type as the `impl` does, and is
  proven once for every type.
- A law proof's generic parameters must have the exact bounds declared on
  its `impl`.

### Bodies and contracts in proofs

- Callers always reason about callees through their contracts alone, never
  their bodies (for functions, type methods, trait methods, and `impl`
  methods).
- An `impl`'s laws and restated subtrait clauses are proven from the
  contracts of its type's methods.
- A derived `Ordered` exposes its comparison definition in its `ensures`.
- A clause applies only where every name it mentions is visible.
- A function with `requires` is defined only when its preconditions hold.

### Circular proofs

A proof assumes the contracts of functions it calls, the invariants of types
it uses, and the laws of `impl`s whose methods it calls.

- **Proof dependency edges:** A definition's proof transitively depends on:

  | Construct in definition | Proof depends on |
  |---|---|
  | Call or constant read (body or contract) | The callee or constant, plus code passed via higher-order arguments |
  | Trait contract on an `impl` method | Functions called by the trait's contract (resolved for the `impl`) |
  | Local-package type value (parameter, result, local, or field) | That type |
  | Generic type instantiation | Functions called by its invariant or `potential` at those type arguments, and recursively those of its field types |
  | Type `invariant` or `cost potential` | Functions called and constants read by the clause |
  | Trait method call resolved to an `impl` | That `impl` and its supertrait `impl`s (for their laws) |
  | `impl` laws | Its law proofs and the functions its laws call at its type |

- A proof assumes an `impl`'s laws only if those laws do not depend on it
  (so helper theorems and methods used to prove an `impl`'s laws cannot
  assume those laws). Similarly, a definition that an `impl`'s laws depend
  on cannot call generic code whose bound is satisfied by that `impl`.
- An `impl`'s law proofs may assume supertrait laws, never the laws of the
  `impl` itself.
- **Size-based induction for recursive-type laws:** When a recursive type's
  `impl` laws depend on themselves (such as
  `type Tree(value: Int64, children: List[Tree])` whose `equal` calls
  `List.equal`), proofs on the cycle proceed by induction on value size
  (parts and collection elements are strictly smaller than their containers):

  | Proof on the cycle | Permitted inductive assumptions |
  |---|---|
  | Law of the `impl` | Laws of `impl`s on the cycle (and dependent `impl`s such as `Equal` for `List[Tree]`) for values strictly smaller than the largest argument |
  | Any proof on the cycle | Contracts of definitions on the cycle for arguments no larger than its own largest value |
  | Any proof on the cycle | Contracts of generic code assuming cycle laws when cycle-typed arguments are strictly smaller (and containers holding them are no larger) |

  No assumption is granted for generic code that can fabricate values of a
  cycle type ([Termination](#termination)). On non-recursive types, no
  smaller value exists, so no inductive law assumption applies. Thus
  `Tree`'s laws follow from `List`'s laws on smaller children, whereas
  `[value] == [value]` cannot assume `Equal` laws for `value`.

- **Any dependency cycle not formed solely by calls is an error** (call-only
  cycles are recursions checked under [Termination](#termination)). For
  example, `fn clamp(n: UInt64) -> UInt64 requires clamp(n) >= 0` is an
  error; a recursive function's `ensures` may call itself only on strictly
  smaller measures (`ensures result == f(n) + 1` with `decreases n` is an
  error); and mutually dependent contracts (such as `Set.count` and
  `Set.element`) cannot reference each other directly.

### Writing specifications

A *specification* is any `requires`, `ensures`, `decreases`, `cost`,
`invariant`, `law`, or proof body.

- Calls inside specifications must be pure (terminating, with any
  capability parameters instantiated as empty).
- **Allocating functions in specifications:** Calling a function that may
  allocate inside a specification yields neither its `ensures` nor its
  return type's invariant (scalar return values still stay within their type
  bounds; the same call in runtime code keeps its contract once it returns).
  A call through a trait bound or function value is treated as potentially
  allocating unless the trait method or function type declares
  `cost allocations == 0` (`Equal`, `Ordered`, `Hash`, and `Countable`
  declare this) or mentions a specification-only type, since a value of
  such a type never runs. Specifications needing properties of allocating calls
  reference the call made in code or reason through `core.Model`.
- Proof blocks, loop clauses, theorems, and functions mentioning
  specification-only types never run, so they never allocate and theorems
  always expose their `ensures`.
- Specifications must be well defined (all preconditions, value-conditioned
  capability predicates, and index bounds must hold). `&&`, `||`, `==>`,
  and `if` evaluate left to right.
- `==` invokes `Equal`; `identical(a, b)` checks value identity for any
  type.
- Specifications are logical formulas and cannot contain `return`, `break`,
  `continue`, `?`, `var`, loops, or `unreachable`.

| Form | Meaning |
|---|---|
| `forall index in 0..count => items[index] >= 0` | True for every value in a range or collection |
| `forall value: Int64 => value + 0 == value` | True for every value of a type |
| `exists item in items => item == target` | True for at least one value |
| `a ==> b` | If `a` holds, then `b` holds |
| `old(self.items)` | Value of the expression on function entry |
| `transform.ensures(value, output)` | Callback `transform` may return `output` for `value` |

- Quantifiers over ranges or collections are also runnable expressions that
  short-circuit like loops, with pure bodies that may assume the bound
  variable is in range (iterating `List`/`Array` elements or `element(i)`
  for `0..count()`; non-matching patterns are skipped).
- Type-domain quantifiers (`forall x: T => ...`) appear only in
  specifications and specification-only functions. A quantifier's body
  extends to the end of the enclosing expression.
- **Exact integer arithmetic:** Specifications compute over `Integer` (an
  arbitrary-precision, specification-only prelude type containing all
  built-in integer types), allowing mixed-width comparisons and ranges
  (`middle + 1..items.length()`). `Integer` converts implicitly to any
  built-in integer type when proven in range.
- **Specifications never constrain runtime types.** An undecided integer
  literal or local from runtime code is read as `Integer` in a
  specification (`invariant small <= limit` leaves `limit`'s runtime type
  unconstrained). Using an undecided float literal or open runtime type in
  a specification is an error until annotated (e.g.,
  `let ratio: Float32 = 0.75`).
- Any function or constant whose signature mentions a specification-only
  type is specification-only (never compiled, callable only from
  specifications). Runtime code and type fields cannot hold
  specification-only types (including nested ones such as `List[Integer]`).
- Float arithmetic in specifications follows IEEE 754.

The prelude types `Sequence`, `FiniteSet`, and `FiniteMap` exist
only in specifications, and their equality is identity. A type gives its
value in their terms with the trait `core.Model`, whose `model()` can be
called only in specifications:

```truss
fn List[Element].push(mut self, item: own Element)
  ensures identical(self.model(), old(self.model()).append(item))
  cost amortized time O(1)
{
  todo
}
```

## Unfinished code

```truss
fn render(report: Report) -> String {
  let header = render_header(report.title)
  let body = todo
  "${header}\n${body}"
}

public opaque type Session = todo
```

- `todo` stands for an expression of any type, a body, or a type's
  definition.
- Code with a `todo` is type-checked and proven, and callers are checked
  against the signature of an unfinished function.
- A `todo` in a specification is a hole: on the paths through it, the
  specification is neither proven nor assumed.
- The laws of an `impl` that holds a `todo` are not proven, so the `todo` is
  a hole in each proof that assumes them.
- A release build rejects any program whose `main` can reach a `todo`,
  following runtime calls, proofs, contracts read by those proofs, and
  `impl`s invoked or passed to generic code. At run time, evaluating a
  `todo` terminates the program.
- A constant whose evaluation reaches a `todo` has no value: proofs know it
  only through its call contracts, tests reaching it are incomplete, and
  release builds reject programs reaching it.
- A type defined as `todo` can be named, but its contents cannot be used.

## Debug output

```truss
fn score(player: Player) -> Int64 {
  let base = echo player.wins * 3
  base.saturating_add(echo bonus(player))
}
```

- `echo expr` outputs the value with its location and expression text (to
  standard error outside tests) and returns the value. It requires no
  `uses`, and proofs and cost clauses treat `echo expr` as `expr`.
- `echo` is forbidden in proofs, and release builds reject programs whose
  `main` can reach an `echo`.

## Modules and visibility

```truss
use standard.json

let settings = json.parse(text)?
```

- `use` imports a module, never names. Every name that is not local, not a
  definition of the module, and not from the prelude is written with its
  module.
- A `use` belongs to its file. Each file of a module imports the modules it
  names.
- There are no import aliases. A full path works without a `use`, and
  importing two modules with the same last name is an error.

### Module paths

Each directory of a package that holds a `.truss` file is a module, whose
path is the package's name, then the directory's names. The files of
`forecast/` in the `weather` package, such as `forecast/hourly.truss` and
`forecast/daily.truss`, are the module `weather.forecast`, and the files
beside the package's manifest are its root module, `weather`.

- The files of a module share one namespace: each names the others'
  definitions without a module, private ones included. Two files of a
  module cannot define one name.
- A module's subdirectory is a module of its own: `forecast/hourly/` is
  `weather.forecast.hourly`, which names `weather.forecast` by its full path
  like any other module.
- Every path starts with a package name, including inside the package.
- A path holds no version.
- The modules of a package may use each other in a cycle.

### The prelude

The prelude is in scope in every file, and all its names are
`UpperCamelCase`:

- the built-in types, `String`, `Option`, `Result`, `List`, `Map`, `Set`,
  `Ordering`, and `ExitCode`
- the traits `Equal`, `Ordered`, `Encode`, `Hash`, `Display`, `Default`, `From`,
  `TryFrom`, `Copyable`, `Plain`, `Storable`, `FixedWidthInteger`,
  `SignedInteger`, `UnsignedInteger`, and `FloatingPoint`, and the
  `Hasher` that `Hash` takes
- `Integer`, `Sequence`, `FiniteSet`, and `FiniteMap`
- the standard capabilities, and `Instant`, `Duration`, and `SystemError`

A trait that gives a type syntax is not in the prelude, and a program
names it with its module: `core.Index`, `core.IndexMut`, and
`core.IndexAssign` for `[]`; `core.Iterable`, `core.IterableMut`,
`core.Cursor`, `core.FiniteCursor`, and `core.IntoCursor` for `for`;
`list.FromElements` and `map.FromEntries` for collection literals;
`text.FromTemplate` and its `text.Template` for tagged templates; the
arithmetic traits, such as `core.Add`, for operators; and `core.Model`
for `model()`. `core.Range` and `files.Path` are not in the prelude either.

No definition can have a prelude name, a project cannot change the prelude,
and the prelude changes only with a language version.

### Visibility

| Keyword | Visible to |
|---|---|
| *(none)* | The same module: every file of its directory |
| `internal` | The whole package |
| `public` | Every package |

- An `impl`, a test, and a law proof take no visibility. An `impl` has the
  minimum visibility of its trait and referenced types; a law proof has the
  visibility of its `impl`.
- A method or constant written in a trait, a capability, or an `impl` takes
  no visibility, and is as visible as the definition it is written in.
- A method or member constant defined on its own, such as `fn Shape.area`,
  has its own visibility.
- Member lookup (`Shape.unit`, `shape.area()`, `Shape.area(shape)`, pattern
  constants, and `for`/quantifier trait methods) considers only members
  visible to the caller, skipping inaccessible ones.
- `opaque` appears only on a type definition, after `public` or
  `internal` (`public opaque type`, `internal opaque type`). Outside its
  package, a `public opaque` type's fields cannot be read, constructed,
  updated, or matched on. Outside its module, an `internal opaque` type's
  fields cannot be either, so a module can keep its representation from the
  rest of its package.
- Outside its package, a `public opaque` type's invariant is neither
  assumed nor proven; external callers rely on the contracts of its public
  functions.
- Public signatures cannot mention private or `internal` types; non-opaque
  public types cannot have fields of private or `internal` types.
- `requires` and `cost` clauses on public functions, public trait or
  capability methods, and publicly visible `impl` methods cannot reference
  private or `internal` definitions. `ensures` may reference any definition
  visible to the declaration.
