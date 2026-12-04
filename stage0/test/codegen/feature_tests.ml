let () =
  Codegen_support.test "values echo as Truss writes them" (fun () ->
      Codegen_support.expect_output Fixtures.Feature.value_echoes
        "test 0 passed\n\
         echo 265\n\
         example/main.truss:4:11: Some(true)\n\
         example/main.truss:5:11: Some(1.5)\n\
         example/main.truss:6:11: [1, 2, 3]\n\
         example/main.truss:7:11: \"hi\\n \\${x} \\u{1}\"\n\
         example/main.truss:8:11: Point(x: 0.1, y: 2.0)\n\
         example/main.truss:9:11: -7\n\
         example/main.truss:10:11: Character\"\195\169\"\n\n");
  Codegen_support.test "signed integers narrower than Int64 echo as their values" (fun () ->
      Codegen_support.expect_output Fixtures.Feature.narrow_signed_integer_echoes
        "test 0 passed\n\
         echo 86\n\
         example/main.truss:5:11: -8\n\
         example/main.truss:6:11: -16\n\
         example/main.truss:7:11: -32\n\n")

let () =
  Codegen_support.test
    "a missing field of a variant or a record takes its default when deserialized" (fun () ->
      Codegen_support.expect_output Fixtures.Feature.defaulted_fields_deserialize
        "test 0 passed\ntest 1 passed\ntest 2 passed\ntest 3 passed\ntest 4 passed\n")

let () =
  Codegen_support.test "a list inserts and removes an element of zero size" (fun () ->
      Codegen_support.expect_output Fixtures.Feature.zero_size_elements_inserted_and_removed
        "test 0 passed\ntest 1 passed\n");
  Codegen_support.test "a lambda captures, and a range views, values of zero size" (fun () ->
      Codegen_support.expect_output Fixtures.Feature.zero_size_values_captured_and_viewed
        "test 0 passed\ntest 1 passed\n")

let () =
  Codegen_support.test "is bindings in implication run and drop cleanly on every path" (fun () ->
      Codegen_support.expect_output
        "fn make_text_option(present: Bool, text: String) -> Option[String] {\n\
        \  if present {\n\
        \    Some(text.copy())\n\
        \  } else {\n\
        \    None\n\
        \  }\n\
         }\n\n\
         fn check_short_circuit(option: Option[Int64], ran: mut Int64) -> Bool {\n\
        \  option is Some(x) ==> {\n\
        \    ran += 1\n\
        \    x > 0\n\
        \  }\n\
         }\n\n\
         fn check_diverge(option: Option[Int64]) -> Bool {\n\
        \  option is Some(x) ==> {\n\
        \    if x < 0 {\n\
        \      return false\n\
        \    }\n\
        \    x > 0\n\
        \  }\n\
         }\n\n\
         test \"implication with is bindings evaluates both branches and short-circuits\" {\n\
        \  var ran: Int64 = 0\n\
        \  assert check_short_circuit(Some(5), mut ran)\n\
        \  assert ran == 1\n\
        \  assert !(check_short_circuit(Some(-2), mut ran))\n\
        \  assert ran == 2\n\
        \  assert check_short_circuit(None, mut ran)\n\
        \  assert ran == 2\n\
        \  assert check_diverge(Some(3))\n\
        \  assert !(check_diverge(Some(-1)))\n\
        \  assert check_diverge(None)\n\
         }\n\n\
         test \"chained and nested is bindings over implication\" {\n\
        \  let a: Option[Int64] = Some(2)\n\
        \  let b: Option[Int64] = Some(5)\n\
        \  let empty: Option[Int64] = None\n\
        \  assert a is Some(x) && b is Some(y) ==> x < y\n\
        \  assert !(b is Some(x) && a is Some(y) ==> x < y)\n\
        \  assert a is Some(x) && empty is Some(y) ==> x < y\n\
        \  assert empty is Some(x) && b is Some(y) ==> x < y\n\
        \  let nested_pos: Option[Option[Int64]] = Some(Some(4))\n\
        \  let nested_neg: Option[Option[Int64]] = Some(Some(-4))\n\
        \  let nested_inner_none: Option[Option[Int64]] = Some(None)\n\
        \  let nested_none: Option[Option[Int64]] = None\n\
        \  assert nested_pos is Some(inner) ==> (inner is Some(x) ==> x > 0)\n\
        \  assert !(nested_neg is Some(inner) ==> (inner is Some(x) ==> x > 0))\n\
        \  assert nested_inner_none is Some(inner) ==> (inner is Some(x) ==> x > 0)\n\
        \  assert nested_none is Some(inner) ==> (inner is Some(x) ==> x > 0)\n\
         }\n\n\
         test \"owned, borrowed, and lent non-Plain values in implication\" {\n\
        \  assert make_text_option(true, \"truss\") is Some(text) ==> text.length() == 5\n\
        \  assert !(make_text_option(true, \"\") is Some(text) ==> text.length() > 0)\n\
        \  assert make_text_option(false, \"truss\") is Some(text) ==> text.length() > 0\n\
        \  var entry: Option[String] = Some(\"hello\")\n\
        \  if entry is Some(text) ==> text.length() == 5 {\n\
        \    entry = None\n\
        \  }\n\
        \  assert entry is None\n\
        \  var items: List[Int64] = [3, 4]\n\
        \  if items.get(0) is Some(first) ==> first > 0 {\n\
        \    mut items.push(5)\n\
        \  }\n\
        \  assert items.length() == 3\n\
         }\n"
        "test 0 passed\ntest 1 passed\ntest 2 passed\n");
  Codegen_support.test "extended view temporaries in branches, literals, and calls run cleanly"
    (fun () ->
      Codegen_support.expect_output
        "fn report(message: String) -> UInt64 {\n\
        \  message.length()\n\
         }\n\n\
         fn take_list(items: List[String]) -> UInt64 {\n\
        \  var total: UInt64 = 0\n\
        \  for item in items {\n\
        \    total += item.length()\n\
        \  }\n\
        \  total\n\
         }\n\n\
         fn take_option(value: Option[String]) -> UInt64 {\n\
        \  match value {\n\
        \    Some(text) => text.length()\n\
        \    None => 0\n\
        \  }\n\
         }\n\n\
         fn make_padded(text: String) -> String {\n\
        \  \"  ${text}  \"\n\
         }\n\n\
         fn strip_spaces(text: String) -> view String {\n\
        \  text.trim()\n\
         }\n\n\
         fn make_numbers() -> List[Int64] {\n\
        \  [10, 20, 30]\n\
         }\n\n\
         fn choose_message(ok: Bool, early: Bool, comment: String) -> UInt64 {\n\
        \  let message: view String = if ok { comment } else { \"${comment}!\" }\n\
        \  if early {\n\
        \    return message.length() + 100\n\
        \  }\n\
        \  message.length()\n\
         }\n\n\
         test \"conditional branch-tail temporaries in call arguments and annotated let\" {\n\
        \  let base = \"hello\".copy()\n\
        \  assert report(if true { base } else { \"${base}!\" }) == 5\n\
        \  assert report(if false { base } else { \"${base}!\" }) == 6\n\
        \  assert report(match true {\n\
        \    true => base\n\
        \    false => \"${base}!!\"\n\
        \  }) == 5\n\
        \  assert report(match false {\n\
        \    true => base\n\
        \    false => \"${base}!!\"\n\
        \  }) == 7\n\
        \  assert choose_message(true, false, base) == 5\n\
        \  assert choose_message(false, false, base) == 6\n\
        \  assert choose_message(true, true, base) == 105\n\
        \  assert choose_message(false, true, base) == 106\n\
        \  var sum: UInt64 = 0\n\
        \  for i in 0..4 {\n\
        \    let msg: view String = if i % 2 == 0 { base } else { \"${base}-${i}\" }\n\
        \    sum += msg.length()\n\
        \  }\n\
        \  assert sum == 24\n\
        \  let other = \"world!\".copy()\n\
        \  assert take_list(if true { [base] } else { [other] }) == 5\n\
        \  assert take_list(if false { [base] } else { [other] }) == 6\n\
        \  assert take_option(if true { Some(base) } else { None }) == 5\n\
        \  assert take_option(if false { Some(base) } else { None }) == 0\n\
         }\n\n\
         test \"order-independent list and map literals with temporary views\" {\n\
        \  let name = \"alice\".copy()\n\
        \  let other = \"bob\".copy()\n\
        \  let first = [name, \"${other}!\"]\n\
        \  let second = [\"${other}!\", name]\n\
        \  assert first[0] == \"alice\" && first[1] == \"bob!\"\n\
        \  assert second[0] == \"bob!\" && second[1] == \"alice\"\n\
        \  let m1 = [name: \"${other}!\", \"${name}!\": other]\n\
        \  let m2 = [\"${name}!\": other, name: \"${other}!\"]\n\
        \  assert m1.length() == 2 && m2.length() == 2\n\
         }\n\n\
         test \"let extends temporary receivers and arguments of view-returning calls\" {\n\
        \  let whole = \"12\".copy()\n\
        \  let fraction = \"34\".copy()\n\
        \  let trimmed = make_padded(whole).trim()\n\
        \  let part = make_numbers().split_at(2).first\n\
        \  let stripped = strip_spaces(\"  ${whole}${fraction}  \")\n\
        \  assert trimmed == \"12\"\n\
        \  assert part.length() == 2 && part[0] == 10 && part[1] == 20\n\
        \  assert stripped == \"1234\"\n\
         }\n"
        "test 0 passed\ntest 1 passed\ntest 2 passed\n");
  Codegen_support.test "disjoint field borrows across mut calls with modifies run cleanly"
    (fun () ->
      Codegen_support.expect_output
        "type Scanner(source: String, diagnostics: List[String])\n\n\
         type Inner(left: String, right: String)\n\
         type Outer(inner: Inner)\n\n\
         fn report(scanner: mut Scanner, message: String)\n\
        \  modifies scanner.diagnostics\n\
         {\n\
        \  mut scanner.diagnostics.push(message.copy())\n\
         }\n\n\
         fn Scanner.record(mut self, message: String)\n\
        \  modifies self.diagnostics\n\
         {\n\
        \  mut self.diagnostics.push(message.copy())\n\
         }\n\n\
         fn edit_left(outer: mut Outer)\n\
        \  modifies outer.inner.left\n\
         {\n\
        \  mut outer.inner.left.push_byte(33)\n\
         }\n\n\
         test \"disjoint views across mut calls and sibling read-only arguments\" {\n\
        \  var scanner = Scanner(source: \"abcdef\".copy(), diagnostics: [])\n\
        \  let word = scanner.source.substring(0, to: 3)\n\
        \  report(mut scanner, message: \"first\")\n\
        \  report(mut scanner, message: word)\n\
        \  report(mut scanner, message: scanner.source)\n\
        \  report(mut scanner, message: scanner.source.substring(3, to: 6))\n\
        \  mut scanner.record(word)\n\
        \  assert word == \"abc\"\n\
        \  assert scanner.diagnostics.length() == 5\n\
        \  assert scanner.diagnostics[0] == \"first\"\n\
        \  assert scanner.diagnostics[1] == \"abc\"\n\
        \  assert scanner.diagnostics[2] == \"abcdef\"\n\
        \  assert scanner.diagnostics[3] == \"def\"\n\
        \  assert scanner.diagnostics[4] == \"abc\"\n\
         }\n\n\
         test \"nested disjoint fields alongside modifies\" {\n\
        \  var outer = Outer(inner: Inner(left: \"hi\".copy(), right: \"there\".copy()))\n\
        \  let right = outer.inner.right.substring(0, to: 5)\n\
        \  edit_left(mut outer)\n\
        \  assert outer.inner.left == \"hi!\"\n\
        \  assert right == \"there\"\n\
         }\n"
        "test 0 passed\ntest 1 passed\n")

let () =
  Codegen_support.test "match own with a guard keeps the scrutinee intact on guard failure"
    (fun () ->
      Codegen_support.expect_output
        "type Outcome =\n\
        \  | Known(items: List[Int64])\n\
        \  | Empty\n\n\
         type Tagged =\n\
        \  | First(items: List[Int64])\n\
        \  | Second(items: List[Int64])\n\
        \  | Neither\n\n\
         type Pair(left: Option[List[Int64]], right: Option[List[Int64]])\n\n\
         fn filter_outcome(outcome: own Outcome) -> Outcome {\n\
        \  match own outcome {\n\
        \    Known(items) if items.length() > 3 => Outcome.Empty\n\
        \    other => other\n\
        \  }\n\
         }\n\n\
         fn take_if_long(outcome: own Outcome) -> List[Int64] {\n\
        \  match own outcome {\n\
        \    Known(items) if items.length() > 2 => items\n\
        \    Known(items) => items\n\
        \    Empty => []\n\
        \  }\n\
         }\n\n\
         fn filter_tagged(tagged: own Tagged) -> Tagged {\n\
        \  match own tagged {\n\
        \    First(items) | Second(items) if items.length() > 2 => Tagged.Neither\n\
        \    other => other\n\
        \  }\n\
         }\n\n\
         fn extract_tagged(tagged: own Tagged) -> List[Int64] {\n\
        \  match own tagged {\n\
        \    First(items) | Second(items) if items.length() > 1 => items\n\
        \    _ => []\n\
        \  }\n\
         }\n\n\
         fn filter_pair(pair: own Pair) -> Pair {\n\
        \  match own pair {\n\
        \    (left: Some(a), right: Some(b)) if a.length() > b.length() =>\n\
        \      Pair(left: None, right: None)\n\
        \    other => other\n\
        \  }\n\
         }\n\n\
         test \"failing and passing guards on match own keep heap payloads intact\" {\n\
        \  let kept = filter_outcome(Outcome.Known([10, 20]))\n\
        \  match kept {\n\
        \    Known(items) => {\n\
        \      assert items.length() == 2\n\
        \      assert items[0] == 10\n\
        \      assert items[1] == 20\n\
        \    }\n\
        \    Empty => assert false\n\
        \  }\n\
        \  let dropped = filter_outcome(Outcome.Known([1, 2, 3, 4]))\n\
        \  assert dropped is Empty\n\
        \  let short = take_if_long(Outcome.Known([7, 8]))\n\
        \  assert short.length() == 2\n\
        \  assert short[0] == 7\n\
        \  assert short[1] == 8\n\
        \  let long = take_if_long(Outcome.Known([1, 2, 3]))\n\
        \  assert long.length() == 3\n\
        \  assert long[2] == 3\n\
         }\n\n\
         test \"or-pattern and nested pattern guards on match own\" {\n\
        \  let kept_first = filter_tagged(Tagged.First([4, 5]))\n\
        \  assert kept_first is First(items) && items.length() == 2 && items[1] == 5\n\
        \  let kept_second = filter_tagged(Tagged.Second([6]))\n\
        \  assert kept_second is Second(items) && items.length() == 1 && items[0] == 6\n\
        \  let dropped_first = filter_tagged(Tagged.First([1, 2, 3]))\n\
        \  assert dropped_first is Neither\n\
        \  let dropped_second = filter_tagged(Tagged.Second([1, 2, 3]))\n\
        \  assert dropped_second is Neither\n\
        \  let extracted_first = extract_tagged(Tagged.First([9, 10]))\n\
        \  assert extracted_first.length() == 2 && extracted_first[0] == 9\n\
        \  let extracted_second = extract_tagged(Tagged.Second([11, 12]))\n\
        \  assert extracted_second.length() == 2 && extracted_second[1] == 12\n\
        \  let kept_pair = filter_pair(Pair(left: Some([1]), right: Some([2, 3])))\n\
        \  assert kept_pair.left is Some(a) && a.length() == 1 && a[0] == 1\n\
        \  assert kept_pair.right is Some(b) && b.length() == 2 && b[1] == 3\n\
        \  let cleared_pair = filter_pair(Pair(left: Some([1, 2, 3]), right: Some([4])))\n\
        \  assert cleared_pair.left is None && cleared_pair.right is None\n\
         }\n"
        "test 0 passed\ntest 1 passed\n")

let () =
  Codegen_support.test "a function named like a string literal's constant builds beside it"
    (fun () ->
      Codegen_support.expect_output
        "fn greet() -> String {\n\
        \  \"hello\"\n\
         }\n\n\
         fn greet_bytes_0() -> Int64 {\n\
        \  7\n\
         }\n\n\
         test \"both run\" {\n\
        \  assert greet() == \"hello\"\n\
        \  assert greet_bytes_0() == 7\n\
         }\n"
        "test 0 passed\n");
  Codegen_support.test "functions of one name in modules `a.b`, `a__b`, and `my-dir` build apart"
    (fun () ->
      let modules = [ [ "a"; "b" ]; [ "a__b" ]; [ "my-dir" ] ] in
      let files =
        List.mapi
          (fun index modules ->
            ( ({ module_ = { Codegen_support.example with modules }; name = "value" } : Path.file),
              Printf.sprintf
                "fn value() -> Int64 {\n  %d\n}\n\ntest \"value %d\" {\n  assert value() == %d\n}\n"
                index index index ))
          modules
      in
      let database, backend = Codegen_support.load_files ~standard:[] files in
      let tests =
        List.concat_map
          (fun modules ->
            Codegen_support.list_tests_in database { Codegen_support.example with modules })
          modules
      in
      match Backend.run_tests backend ~time_limit_ms:2000 tests with
      | Ok records ->
          Codegen_support.expect_string ~expected:"test 0 passed\ntest 1 passed\ntest 2 passed\n"
            (Codegen_support.render_records records)
      | Error failure -> Codegen_support.fail "%s" (Codegen_support.describe_failure failure))

let () =
  Codegen_support.test "a value of a sum type of zero size echoes as its variant" (fun () ->
      Codegen_support.expect_output
        "type One = | Only\n\ntest \"echoes\" {\n  let _ = echo One.Only\n}\n"
        "test 0 passed\necho 30\nexample/main.truss:4:11: Only\n\n")

let () =
  let list_dataless count =
    String.concat "" (List.init count (fun index -> Printf.sprintf "  | D%d\n" index))
  in
  Codegen_support.test "a dataful variant is told apart from niche values up to the largest value"
    (fun () ->
      Codegen_support.expect_output
        ("type Dataless =\n" ^ list_dataless 255 ^ "\ntype Flagged =\n  | Flag(on: Bool)\n"
       ^ list_dataless 254 ^ "\ntype Tagged =\n  | Count(value: Int64)\n" ^ list_dataless 254
       ^ "\n\
          test \"Option of a sum with 255 dataless variants\" {\n\
         \  let missing: Option[Dataless] = None\n\
         \  let present: Option[Dataless] = Some(Dataless.D254)\n\
         \  assert missing is None\n\
         \  assert present is Some(D254)\n\
          }\n\n\
          test \"a Bool niche filled by 254 dataless variants\" {\n\
         \  let flag = Flagged.Flag(on: true)\n\
         \  let last = Flagged.D253\n\
         \  assert flag is Flag(on: true)\n\
         \  assert !(last is Flag(..))\n\
          }\n\n\
          test \"Option of a sum with 255 tagged variants\" {\n\
         \  let missing: Option[Tagged] = None\n\
         \  let present: Option[Tagged] = Some(Tagged.D253)\n\
         \  assert missing is None\n\
         \  assert present is Some(D253)\n\
          }\n")
        "test 0 passed\ntest 1 passed\ntest 2 passed\n")

let () =
  Codegen_support.test "an indirect variant whose type argument is a view is built" (fun () ->
      Codegen_support.expect_output
        "type Chain[T] = | End | indirect Link(value: T, next: Chain[T])\n\n\
         fn count[T](chain: Chain[T]) -> Int64 {\n\
        \  match chain {\n\
        \    End => 0\n\
        \    Link(next, ..) => count(next).wrapping_add(1)\n\
        \  }\n\
         }\n\n\
         test \"a chain of views\" {\n\
        \  let words: List[String] = [\"a\", \"bcd\"]\n\
        \  for word in words {\n\
        \    let chain = Chain.Link(value: word, next: Chain.Link(value: word, next: Chain.End))\n\
        \    assert count(chain) == 2\n\
        \  }\n\
         }\n"
        "test 0 passed\n")

let () =
  Codegen_support.test "a let of a field of a view that a call returns views the field" (fun () ->
      Codegen_support.expect_output
        "type Item(rest: List[Int64])\n\n\
         type Holder(items: List[Item])\n\n\
         fn Holder.first(self) -> view Item {\n\
        \  self.items[0]\n\
         }\n\n\
         fn count(holder: Holder) -> UInt64 {\n\
        \  let rest = holder.first().rest\n\
        \  var total: UInt64 = 0\n\
        \  for _ in holder.first().rest {\n\
        \    total += 1\n\
        \  }\n\
        \  rest.length() + total\n\
         }\n\n\
         test \"the fields of a returned view are counted twice\" {\n\
        \  let holder = Holder(items: [Item(rest: [1, 2])])\n\
        \  assert count(holder) == 4\n\
         }\n"
        "test 0 passed\n")

let () =
  Codegen_support.test
    "a lambda that reads an element passed as a view of a wrapper reads the viewed fields"
    (fun () ->
      Codegen_support.expect_output
        "type Value = Number(value: Int64) | Text(value: String)\n\n\
         fn are_numbers(table: Map[String, Value]) -> Bool {\n\
        \  table.all(fn(entry) { entry.value is Number(..) && entry.key.length() == 1 })\n\
         }\n\n\
         test \"every entry is a number\" {\n\
        \  var table: Map[String, Value] = Map.with_capacity(2)\n\
        \  mut table.insert(\"a\", Value.Number(value: 1))\n\
        \  mut table.insert(\"b\", Value.Number(value: 2))\n\
        \  assert are_numbers(table)\n\
         }\n\n\
         test \"a text entry is not a number\" {\n\
        \  var table: Map[String, Value] = Map.with_capacity(2)\n\
        \  mut table.insert(\"a\", Value.Number(value: 1))\n\
        \  mut table.insert(\"b\", Value.Text(value: \"x\"))\n\
        \  assert !are_numbers(table)\n\
         }\n"
        "test 0 passed\ntest 1 passed\n")

let () =
  Codegen_support.test "a generic call finds the impl at view T for a plain T" (fun () ->
      Codegen_support.expect_output Fixtures.Feature.generic_call_through_an_impl_at_a_view_argument
        "test 0 passed\n");
  Codegen_support.test "a nested alternative of a later alternative binds its field" (fun () ->
      Codegen_support.expect_output Fixtures.Feature.nested_alternatives_binding_a_variant_field
        "test 0 passed\n");
  Codegen_support.test "a literal joined with an unreached todo keeps its integer type" (fun () ->
      Codegen_support.expect_output Fixtures.Feature.literal_joined_with_an_unreached_todo
        "test 0 passed\n");
  Codegen_support.test "a tuple type's derived Default gives each field its written default"
    (fun () ->
      Codegen_support.expect_output Fixtures.Feature.tuple_type_default_from_written_defaults
        "test 0 passed\n")
