let check packages =
  Database.For_testing.list_diagnostics
    [ Resolve; Interface; Infer; Usage; Ownership ]
    (Support.make_database packages)

let expect_one_diagnostic = Support.expect_one_diagnostic ~check
let expect_fine text = Support.expect_no_diagnostics ~check [ ("app.main", text) ]
let keep = Fixtures.Ownership.keep

let expect_rejected_after prefix ?says name body code =
  Harness.test name (fun () -> expect_one_diagnostic ?says (prefix ^ body) code)

let expect_accepted_after prefix name body =
  Harness.test name (fun () -> expect_fine (prefix ^ body))

let () =
  Harness.test "a value of a type that contains itself in place is passed to a call" (fun () ->
      expect_fine
        "public type Tree =\n\
        \  | Leaf\n\
        \  | Node(left: Tree)\n\n\
         public fn is_leaf(tree: Tree) -> Bool {\n\
        \  tree is Leaf\n\
         }\n\n\
         public fn is_empty(tree: Tree) -> Bool {\n\
        \  is_leaf(tree)\n\
         }\n");
  Harness.test "a body changes only the parts that its modifies clause names" (fun () ->
      let scanner =
        "public type Region(first: UInt64, stop: UInt64)\n\
         public type Scanner(position: UInt64, count: UInt64, region: Region, items: List[UInt64])\n\
         public fn advance(scanner: mut Scanner)\n\
        \  modifies scanner.position\n\
         {\n\
        \  scanner.position = 0\n\
         }\n"
      in
      expect_fine
        (scanner
       ^ "public fn step(scanner: mut Scanner)\n\
         \  modifies scanner.position, scanner.region.stop, scanner.items\n\
          {\n\
         \  advance(mut scanner)\n\
         \  scanner.region.stop = 1\n\
         \  mut scanner.items.push(1)\n\
         \  for item in mut scanner.items {\n\
         \    item = 2\n\
         \  }\n\
          }\n");
      let step body =
        scanner
        ^ "public fn step(scanner: mut Scanner)\n\
          \  modifies scanner.region.stop\n\
           {\n\
          \  scanner.region.stop = 1\n" ^ body ^ "\n}\n"
      in
      expect_one_diagnostic (step "  scanner.count = 1") "ownership.undeclared_change"
        ~says:"`scanner.count` changes here, and the `modifies` clause of `step` does not name it.";
      expect_one_diagnostic (step "  advance(mut scanner)") "ownership.undeclared_change"
        ~says:"`scanner.position` changes here";
      expect_one_diagnostic
        (step "  scanner.region = Region(first: 0, stop: 0)")
        "ownership.undeclared_change" ~says:"`scanner.region` changes here";
      expect_one_diagnostic
        (scanner
       ^ "public fn replace(scanner: mut Scanner, other: own Scanner)\n\
         \  modifies scanner.position\n\
          {\n\
         \  scanner = own other\n\
          }\n")
        "ownership.undeclared_change" ~says:"All of `scanner` changes here");
  Harness.test "a modifies entry that the body never changes is a warning" (fun () ->
      let scanner = "public type Scanner(position: UInt64, count: UInt64)\n" in
      let changing ~parts ~body =
        scanner ^ "public fn f(scanner: mut Scanner)\n  modifies " ^ parts ^ "\n{\n" ^ body
        ^ "\n}\n"
      in
      expect_one_diagnostic
        (changing ~parts:"scanner.position, scanner.count" ~body:"  scanner.position = 0")
        "usage.unmodified_part"
        ~says:"`f` never changes `scanner.count`, so the proofs of its callers do not learn";
      expect_one_diagnostic
        (changing ~parts:"scanner.count" ~body:"  let _ = scanner.position")
        "usage.unmodified_part" ~says:"`scanner` need not be `mut`";
      expect_fine (changing ~parts:"scanner.count" ~body:"  todo");
      expect_one_diagnostic
        (scanner
       ^ "public fn Scanner.step(mut self)\n\
         \  modifies self.position, self.count\n\
          {\n\
         \  self.position = 0\n\
          }\n")
        "usage.unmodified_part" ~says:"never changes `self.count`");
  Harness.test "an impl's method without a modifies clause changes only its trait's parts"
    (fun () ->
      expect_one_diagnostic
        "public type Journal(entries: List[UInt64], total: UInt64)\n\
         public type Quiet()\n\
         public trait Recorder {\n\
        \  fn record(self, log: mut Journal)\n\
        \    modifies log.entries\n\
         }\n\
         impl Recorder for Quiet {\n\
        \  fn record(self, log: mut Journal) {\n\
        \    log.total = 1\n\
        \  }\n\
         }\n"
        "ownership.undeclared_change" ~says:"`log.total` changes here");
  Harness.test
    "an impl of a capability's method without a modifies clause changes only the capability's parts"
    (fun () ->
      expect_one_diagnostic
        "public type Journal(entries: List[UInt64], total: UInt64)\n\
         public type Quiet()\n\
         public capability Recorder {\n\
        \  fn record(log: mut Journal)\n\
        \    modifies log.entries\n\
         }\n\
         impl capability Recorder for Quiet {\n\
        \  fn record(self, log: mut Journal) {\n\
        \    log.total = 1\n\
        \  }\n\
         }\n"
        "ownership.undeclared_change" ~says:"`log.total` changes here");
  Harness.test "an impl's method keeps its trait's parts of a type opaque to its package" (fun () ->
      expect_one_diagnostic
        ~setup:(Support.setup ~dependencies:[ ("app", "lib") ])
        ~others:
          [
            ( "lib.journal",
              "public opaque type Journal(entries: List[UInt64], total: UInt64)\n\
               public fn Journal.reset(mut self) {\n\
              \  self.total = 0\n\
               }\n\
               public trait Recorder {\n\
              \  fn record(self, log: mut Journal)\n\
              \    modifies log.entries\n\
               }\n" );
          ]
        "use lib.journal\n\
         public type Quiet()\n\
         impl journal.Recorder for Quiet {\n\
        \  fn record(self, log: mut journal.Journal) {\n\
        \    mut log.reset()\n\
        \  }\n\
         }\n"
        "ownership.undeclared_change" ~says:"All of `log` changes here");
  Harness.test "ranges of a `var` and of a `mut` parameter can be written through" (fun () ->
      expect_fine Fixtures.Ownership.writes_through_ranges_of_a_var_and_a_mut_parameter);
  Harness.test
    "a `mut` parameter can be written through ranges of its ranges, their elements, and `mut` \
     loops over them" (fun () ->
      expect_fine Fixtures.Ownership.writes_through_ranges_and_loops_of_a_mut_list);
  Harness.test "a read-only `List` parameter cannot be written through" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.read_only_range_written "types.not_assignable")

let () =
  let functions = Fixtures.Ownership.functions in
  let expect_rejected name body code =
    Harness.test name (fun () ->
        expect_one_diagnostic (functions ^ "fn f(items: mut List[Int64]) {\n" ^ body ^ "}\n") code)
  in
  expect_rejected "a view cannot be passed after the place that it views is passed `mut`"
    "  var part: view List[Int64] = items\n  take(mut items, viewed: part)\n"
    "ownership.conflicting_loan";
  expect_rejected "a view cannot be passed before the place that it views is passed `mut`"
    "  var part: view List[Int64] = items\n  give(part, items: mut items)\n"
    "ownership.conflicting_loan";
  Harness.test "a range of a place cannot be passed beside the place passed `mut`" (fun () ->
      expect_one_diagnostic
        (functions ^ "fn f(items: mut List[Int64]) {\n  take(mut items, viewed: items[..1])\n}\n")
        "ownership.conflicting_loan"
        ~says:"`items` is passed `mut` to this call, so the call cannot also use `items[...]`.");
  Harness.test
    "a view of another place, and a value copied out of the place, can be passed beside the place \
     passed `mut`" (fun () ->
      expect_fine (functions ^ Fixtures.Ownership.take_and_measure_of_a_mut_list));
  expect_rejected
    "a later argument cannot mutate a place that lends an element to an earlier argument"
    "  show(items[0], count: grow(mut items))\n" "ownership.mutated_while_viewed";
  expect_rejected
    "a later argument cannot mutate a place that lends an element `mut` to an earlier argument"
    "  change(mut items[0], count: grow(mut items))\n" "ownership.mutated_while_viewed";
  expect_rejected "a later argument cannot mutate the place that an earlier argument views"
    "  count_of(items[..1], count: grow(mut items))\n" "ownership.mutated_while_viewed";
  expect_rejected "a later argument cannot mutate the place that an earlier view argument views"
    "  var part: view List[Int64] = items\n  count_of(part, count: grow(mut items))\n"
    "ownership.mutated_while_viewed";
  Harness.test "an index and a range bound can mutate their list, since both run before the access"
    (fun () ->
      expect_fine
        (functions
       ^ "fn f(items: mut List[Int64]) {\n\
         \  let _ = items[grow(mut items)]\n\
         \  let _ = items[..grow(mut items)]\n\
          }\n"));
  Harness.test "a later field cannot mutate the place that an earlier field views" (fun () ->
      expect_one_diagnostic
        (functions ^ Fixtures.Ownership.counted_built_with_view_first)
        "ownership.mutated_while_viewed");
  Harness.test "the fields of a constructor are evaluated in the order written" (fun () ->
      expect_fine (functions ^ Fixtures.Ownership.counted_built_with_count_first));
  Harness.test "an operand that is a copy does not view its place" (fun () ->
      expect_fine (functions ^ Fixtures.Ownership.copied_operand_beside_a_bump))

let () =
  let shelf = Fixtures.Ownership.shelf in
  let make_method_source name signature body =
    shelf ^ "fn Shelf." ^ name ^ signature ^ " {\n" ^ body ^ "}\n"
  in
  Harness.test "a method returns a wrapper of views of its places" (fun () ->
      expect_fine
        (make_method_source "get" "(self, index: UInt64) -> Option[view String]"
           "  if index < self.books.length() {\n\
           \    Some(self.books[index])\n\
           \  } else {\n\
           \    None\n\
           \  }\n"
        ^ Fixtures.Ownership.shelf_title_matched));
  Harness.test "a method returns a record that holds a view of its place beside a value it made"
    (fun () ->
      expect_fine
        (make_method_source "first" "(self) -> Option[First]"
           "  Some(First(title: \"first\".copy(), rest: self.books[1..]))\n"));
  Harness.test "a method cannot return a view of a part of a local it owns" (fun () ->
      expect_one_diagnostic ~says:"a view of `sorted`"
        (make_method_source "first_sorted" "(self) -> view String"
           "  var sorted = self.books.copy()\n  mut sorted.sort()\n  sorted[0]\n")
        "ownership.view_escapes");
  Harness.test "a view of a header cannot be built from an owned value, which nothing would drop"
    (fun () ->
      expect_one_diagnostic ~says:"of a temporary"
        "type Rope(pieces: List[String], length: UInt64)\n\
        \  derives ViewByValue\n\n\
         fn Rope.copied(self) -> view Rope {\n\
        \  Rope(pieces: self.pieces.copy(), length: 0)\n\
         }\n"
        "ownership.view_escapes");
  Harness.test
    "a constructor whose expected type is a view of no header takes owned fields, so it builds a \
     temporary" (fun () ->
      Support.expect_codes ~check
        "type Plank(pieces: List[String], length: UInt64)\n\n\
         fn Plank.first_two(self) -> view Plank {\n\
        \  Plank(pieces: self.pieces[..2], length: 2)\n\
         }\n"
        [ "ownership.not_owned"; "ownership.view_escapes" ]);
  Harness.test "a method cannot return a view of a part of a temporary" (fun () ->
      expect_one_diagnostic ~says:"of a temporary"
        (make_method_source "first_copied" "(self) -> view String" "  self.books.copy()[0]\n")
        "ownership.view_escapes");
  Harness.test "a method returns a view of an element of a parameter that is not its first"
    (fun () ->
      expect_fine
        (make_method_source "first_of" "(self, other: List[String]) -> view String" "  other[0]\n"));
  Harness.test "a view of a `Plain` element is a copy, so it outlives the list it was read from"
    (fun () ->
      expect_fine
        (make_method_source "longest" "(self) -> view UInt64"
           "  var lengths: List[UInt64] = []\n\
           \  for book in self.books {\n\
           \    mut lengths.push(book.length())\n\
           \  }\n\
           \  mut lengths.sort()\n\
           \  lengths[0]\n"));
  Harness.test "a lending method lends a place of its first parameter" (fun () ->
      expect_fine
        (make_method_source "book" "(mut self, index: UInt64) lends mut String"
           "  mut self.books[index]\n"));
  Harness.test "a view of a borrowed parameter stored in a `mut` parameter escapes" (fun () ->
      let keep parameter =
        "type Held(viewed: view List[Int64])\nfn keep(held: mut Held, " ^ parameter
        ^ ") {\n  held.viewed = items\n}\n"
      in
      expect_one_diagnostic (keep "items: List[Int64]") "ownership.view_escapes"
        ~says:
          "Declare `items` as a view, as in `items: view List[Int64]`, so that each caller keeps \
           its argument borrowed.");
  Harness.test "a view of a part of a borrowed record stored in a `mut` parameter escapes"
    (fun () ->
      expect_one_diagnostic
        "type Bag(items: List[Int64])\n\
         type Held(viewed: view List[Int64])\n\
         fn keep(held: mut Held, bag: Bag) {\n\
        \  held.viewed = bag.items\n\
         }\n"
        "ownership.view_escapes"
        ~says:
          "Declare `bag` as a view, as in `bag: view Bag`, so that each caller keeps its argument \
           borrowed.");
  Harness.test "a view of a `mut` parameter stored in another `mut` parameter escapes, with no fix"
    (fun () ->
      expect_one_diagnostic
        "type Held(viewed: view List[Int64])\n\
         fn keep(held: mut Held, items: mut List[Int64]) {\n\
        \  held.viewed = items\n\
         }\n"
        "ownership.view_escapes"
        ~says:
          "Take the stored part of `items` as a view parameter of its own, so that each caller \
           keeps its argument borrowed.");
  (let catalog = "type Catalog(titles: Map[String, String])\n\n" in
   let make_method_source name signature body =
     catalog ^ "fn Catalog." ^ name ^ signature ^ " {\n" ^ body ^ "}\n"
   in
   Harness.test "a method returns a view that a parameter's key selects" (fun () ->
       expect_fine
         (make_method_source "title" "(self, key: String) -> view String"
            "  if self.titles.contains(key) {\n    self.titles[key]\n  } else {\n    \"\"\n  }\n"));
   Harness.test "a returned view keeps every read-only argument borrowed, so a key it owns dangles"
     (fun () ->
       expect_one_diagnostic ~says:"`key`"
         (make_method_source "find" "(self, prefix: String) -> Option[view String]"
            "  let key = prefix.copy()\n  self.titles.get(key)\n")
         "ownership.view_escapes");
   Harness.test "a method cannot return a view of a part of a map it owns" (fun () ->
       expect_one_diagnostic ~says:"a view of `copied`"
         (make_method_source "find" "(self, key: String) -> Option[view String]"
            "  let copied = self.titles.copy()\n  copied.get(key)\n")
         "ownership.view_escapes"));
  let shelves = "type Shelves(titles: Map[String, List[String]])\n\n" in
  let make_method_source name signature body =
    shelves ^ "fn Shelves." ^ name ^ signature ^ " {\n" ^ body ^ "}\n"
  in
  Harness.test "a view of an element of a list that a returned view holds is bound with `let`"
    (fun () ->
      expect_fine
        (make_method_source "first_length" "(self, shelf: String) -> UInt64"
           "  match self.titles.get(shelf) {\n\
           \    Some(books) => {\n\
           \      let first = books.get(0)\n\
           \      match first {\n\
           \        Some(book) => book.length()\n\
           \        None => 0\n\
           \      }\n\
           \    }\n\
           \    None => 0\n\
           \  }\n"));
  let pantry =
    "type Entry(name: String, note: Option[String])\n\n\
     type Pantry(label: String, first: Option[String], entries: List[Entry], counts: \
     Option[UInt64])\n\n"
  in
  let make_method_source ?(parameters = "") ?(viewed = "String") ?(clauses = "") body =
    pantry ^ "fn Pantry.part(self" ^ parameters ^ ") -> view " ^ viewed ^ clauses ^ " {\n" ^ body
    ^ "}\n"
  in
  let routes owner =
    [
      ( "a `match`",
        "",
        "  match " ^ owner ^ ".first {\n    Some(text) => text\n    None => self.label\n  }\n" );
      ( "a nested pattern",
        "",
        "  match " ^ owner
        ^ ".entries.get(0) {\n    Some((note: Some(note), ..)) => note\n    _ => self.label\n  }\n"
      );
      ( "a view a call returned",
        "",
        "  match " ^ owner
        ^ ".entries.get(0) {\n    Some(entry) => entry.name\n    None => self.label\n  }\n" );
      ( "an element",
        "",
        "  match " ^ owner
        ^ ".entries[0] {\n    (note: Some(note), ..) => note\n    _ => self.label\n  }\n" );
      ( "an `if ... is`",
        "",
        "  if " ^ owner ^ ".first is Some(text) {\n    text\n  } else {\n    self.label\n  }\n" );
      ( "a `let ... else`",
        "",
        "  let Some(text) = " ^ owner ^ ".first else {\n    return self.label\n  }\n  text\n" );
      ( "a `while ... is`",
        "\n  uses RunForever\n",
        "  while " ^ owner ^ ".first is Some(text) {\n    return text\n  }\n  self.label\n" );
    ]
  in
  List.iter
    (fun (route, clauses, body) ->
      Harness.test
        ("a method returns a view of a part of its receiver that " ^ route ^ " binds")
        (fun () -> expect_fine (make_method_source ~clauses body)))
    (routes "self");
  List.iter
    (fun (route, clauses, body) ->
      Harness.test
        ("a method cannot return a view of a part of a local it owns that " ^ route ^ " binds")
        (fun () ->
          expect_one_diagnostic ~says:"`local`"
            (make_method_source ~clauses ("  let local = self.copy()\n" ^ body))
            "ownership.view_escapes"))
    (routes "local");
  Harness.test "a method returns a view of a part of another parameter that a `match` binds"
    (fun () ->
      expect_fine
        (make_method_source ~parameters:", other: Pantry"
           "  match other.first {\n    Some(text) => text\n    None => self.label\n  }\n"));
  Harness.test "a method cannot return a view of a part that a `match` moves out of a call's result"
    (fun () ->
      expect_one_diagnostic
        (make_method_source ~parameters:", pick: fn(Option[String]) -> Option[String]"
           "  match pick(self.first.copy()) {\n\
           \    Some(text) => text\n\
           \    None => self.label\n\
           \  }\n")
        "ownership.view_escapes");
  Harness.test "a view of a `Plain` part of a local it owns that a `match` binds is a copy"
    (fun () ->
      expect_fine
        (make_method_source ~viewed:"UInt64"
           "  let local = self.copy()\n\
           \  match local.counts {\n\
           \    Some(count) => count\n\
           \    None => 0\n\
           \  }\n"))

let () =
  let helpers = Fixtures.Ownership.handlers_and_lambda_callees in
  let expect_rejected = expect_rejected_after helpers in
  let expect_accepted = expect_accepted_after helpers in
  expect_rejected "a lambda that captures a parameter cannot be returned"
    Fixtures.Ownership.lambda_capturing_a_parameter_returned "ownership.view_escapes";
  expect_rejected "a lambda that captures a local cannot be returned"
    Fixtures.Ownership.lambda_capturing_a_local_returned "ownership.view_escapes";
  expect_rejected "a capturing lambda cannot be returned through a local"
    Fixtures.Ownership.capturing_lambda_returned "ownership.view_escapes";
  expect_rejected "a record that stores a capturing lambda cannot be returned"
    Fixtures.Ownership.handlers_of_a_capturing_lambda_returned "ownership.view_escapes";
  expect_rejected "a capturing lambda cannot be stored in a `mut` parameter"
    Fixtures.Ownership.capturing_lambda_assigned_to_a_mut_field "ownership.view_escapes";
  expect_rejected "a capturing lambda cannot be passed with a `mut` parameter that holds a function"
    Fixtures.Ownership.capturing_lambda_stored_into_mut_handlers "ownership.view_escapes";
  expect_accepted
    "a lambda that captures a loop variable can be passed with a `mut` parameter whose functions \
     take another number of inputs"
    Fixtures.Ownership.lambda_capturing_a_loop_variable_passed_beside_mut_handlers_of_another_arity;

  expect_accepted "a capturing lambda can be passed with a `mut` list parameter"
    Fixtures.Ownership.capturing_lambda_passed_beside_a_mut_list;
  expect_rejected "a capturing lambda cannot be passed with a `mut` list of functions"
    Fixtures.Ownership.capturing_lambda_filled_into_a_mut_list "ownership.view_escapes";
  expect_rejected
    "a lambda that returns a view of its capture cannot be passed with a `mut` list of views"
    Fixtures.Ownership.lambda_returning_a_view_of_its_capture "ownership.view_escapes";
  expect_rejected "a capturing lambda cannot be passed to an `own` function-typed parameter"
    Fixtures.Ownership.capturing_lambda_passed_own "ownership.view_escapes";
  expect_rejected
    "a function value that is not owned cannot be passed to an `own` function-typed parameter"
    Fixtures.Ownership.read_only_handler_passed_own "ownership.view_escapes";

  expect_accepted
    "a capturing lambda can be stored in a local list and passed to a generic `own` parameter"
    Fixtures.Ownership.capturing_lambda_in_a_local_list;
  expect_rejected "a list that stores a capturing lambda cannot be returned"
    Fixtures.Ownership.list_of_a_capturing_lambda_returned "ownership.view_escapes";
  expect_rejected "a capturing lambda returned through a generic `own` parameter cannot be returned"
    Fixtures.Ownership.capturing_lambda_returned_through_a_generic_own "ownership.view_escapes";
  expect_accepted "a function that captures nothing can be returned, stored, and moved"
    Fixtures.Ownership.functions_capturing_nothing_returned;
  expect_accepted "an owned local that a lambda captures can be moved once the lambda is dead"
    (keep ^ Fixtures.Ownership.captured_local_moved_after_the_call);
  expect_accepted "a capturing lambda can be passed to a call and stored in a local record"
    Fixtures.Ownership.capturing_lambda_passed_and_stored_in_a_local;
  expect_rejected "a lambda that captures a loop variable cannot outlive the iteration"
    ~says:"`name` goes out of scope"
    Fixtures.Ownership.lambda_capturing_a_loop_variable_stored_outside_the_loop
    "ownership.view_escapes";
  expect_rejected "a lambda that captures a range bound in a block cannot outlive the block"
    ~says:"`part` goes out of scope"
    Fixtures.Ownership.lambda_capturing_a_range_stored_outside_its_block "ownership.view_escapes";
  expect_accepted "lambdas that capture a view can be stored while the view is in scope"
    Fixtures.Ownership.lambdas_capturing_a_variable_stored_in_its_scope

let () =
  Harness.test
    "a view that a call returns outlives the statement when the call took a view as its owning type"
    (fun () -> expect_fine Fixtures.Ownership.view_of_a_call_given_a_string_view_as_its_owner);
  Harness.test
    "a string cannot be mutated while the result of a call that took a view of it is live"
    (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.string_cleared_while_a_call_given_its_range_as_an_owner_is_viewed
        "ownership.mutated_while_viewed")

let () =
  let types = Fixtures.Ownership.types in
  let expect_rejected = expect_rejected_after types in
  let expect_accepted = expect_accepted_after types in
  expect_rejected "a `let` of a value that owns data and stores a view views the value"
    Fixtures.Ownership.labeled_reassigned_while_viewed "ownership.mutated_while_viewed";
  expect_rejected "a range of a part of a value that owns data and stores a view views the value"
    Fixtures.Ownership.labeled_reassigned_while_its_name_is_viewed "ownership.mutated_while_viewed";
  expect_rejected "a range of an `own` parameter cannot be returned"
    Fixtures.Ownership.range_of_an_own_parameter_returned "ownership.view_escapes";
  expect_accepted "a view copied out of an `own` parameter can be returned"
    Fixtures.Ownership.view_field_of_an_own_parameter_returned;
  expect_rejected "a capturing lambda cannot be returned as a wider function type"
    Fixtures.Ownership.capturing_lambda_returned_as_a_wider_type "ownership.view_escapes";
  expect_rejected "the value of an `if` has the views of its branches' tail expressions"
    Fixtures.Ownership.if_whose_branches_view_a_list "ownership.mutated_while_viewed";
  expect_rejected "the value of a `match` has the views of its arms' tail expressions"
    Fixtures.Ownership.match_whose_arms_view_a_list "ownership.mutated_while_viewed";
  expect_rejected "the value of a block has the views of its tail expression"
    Fixtures.Ownership.block_whose_tail_views_a_list "ownership.mutated_while_viewed";
  expect_rejected "a view of a local cannot be returned through an `if` and a local"
    Fixtures.Ownership.if_viewing_a_local_returned "ownership.view_escapes";
  expect_rejected "a copy of a view has the same views"
    Fixtures.Ownership.copy_of_a_view_then_a_push "ownership.mutated_while_viewed";
  expect_rejected "a record built by `with` has the views of its new fields"
    Fixtures.Ownership.sized_with_a_new_view "ownership.mutated_while_viewed";
  expect_rejected
    "a view copied out of a loop variable views the collection that the loop iterates over"
    Fixtures.Ownership.view_copied_out_of_a_loop_variable "ownership.mutated_while_viewed";
  expect_accepted
    "a `Plain` loop variable is a copy, so the collection can be mutated after the loop"
    Fixtures.Ownership.plain_loop_variable_copied;
  expect_rejected "a place cannot be mutated while a `match` binding of it is live"
    Fixtures.Ownership.slot_assigned_while_its_binding_lives "ownership.mutated_while_viewed";
  expect_accepted "a place can be mutated in an arm once the `match` bindings are dead"
    Fixtures.Ownership.slot_assigned_after_its_binding_ends

let () =
  let reader = "type Reader(buffer: List[Int64])\n\n" in
  let expect_rejected = expect_rejected_after reader in
  let expect_accepted = expect_accepted_after reader in
  expect_rejected "a lending method cannot lend a view of its local"
    Fixtures.Ownership.reader_lending_a_view_of_a_local "ownership.view_escapes";
  expect_accepted "a method returns a view of a part of `self`"
    Fixtures.Ownership.reader_lending_a_view_of_self;
  (let chunks = Fixtures.Ownership.chunks in

   expect_rejected "a view of an element lent `mut` cannot be used in the next iteration"
     (chunks ^ Fixtures.Ownership.view_of_a_mut_chunk_read_in_the_next_iteration)
     "ownership.mutated_while_viewed";
   expect_accepted "a view of the last element lent `mut` can be used after the loop"
     (chunks ^ Fixtures.Ownership.view_of_a_mut_chunk_read_after_the_loop);
   expect_accepted "a view of an element lent `mut` to an iteration can be used in that iteration"
     (chunks ^ Fixtures.Ownership.view_of_a_mut_chunk_read_in_its_iteration);
   expect_accepted "a view from a loop over a read-only collection can be used after the loop"
     (chunks ^ Fixtures.Ownership.view_of_a_chunk_kept_after_the_loop));
  expect_accepted
    "a view is not in use between its last read and a new value, so its original can change"
    Fixtures.Ownership.view_reassigned_after_a_push

let () =
  let counter = Fixtures.Ownership.counter in
  Harness.test "the body of a `provide` cannot use a place that the block provides `mut`" (fun () ->
      expect_one_diagnostic
        (counter ^ Fixtures.Ownership.provide_body_reading_its_mut_provided_place)
        "ownership.conflicting_loan");
  Harness.test "the body of a `provide` cannot mutate a place that the block provides" (fun () ->
      expect_one_diagnostic
        (counter ^ Fixtures.Ownership.provide_body_assigning_its_provided_place)
        "ownership.mutated_while_viewed");
  Harness.test "the body of a `provide` can read a place that the block provides read-only"
    (fun () -> expect_fine (counter ^ Fixtures.Ownership.provide_body_reading_its_provided_place));
  Harness.test "a place that a `provide` block provides is usable again after the block" (fun () ->
      expect_fine (counter ^ Fixtures.Ownership.tally_read_after_its_provide))

let () =
  Harness.test
    "one branch of a `concurrent` block cannot mutate the place that another branch's view views"
    (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.concurrent_branch_mutating_a_place_another_branch_views
        "ownership.data_race");
  Harness.test "two branches of a `concurrent` block can read through views of one place" (fun () ->
      expect_fine Fixtures.Ownership.concurrent_branches_reading_one_view)

let () =
  let make = Fixtures.Ownership.make in
  Harness.test "a record built by `with` cannot store a view of a temporary" (fun () ->
      expect_one_diagnostic
        (make ^ Fixtures.Ownership.sized_with_a_view_of_a_temporary)
        "ownership.views_temporary")

let () =
  Harness.test "an executable quantifier reads the collection that it iterates over" (fun () ->
      expect_fine Fixtures.Ownership.quantifiers_over_a_list)

let () =
  let reader = Fixtures.Ownership.reader in
  Harness.test
    "a `mut` view argument does not store a view of a read-only argument that is not a view"
    (fun () -> expect_fine (reader ^ Fixtures.Ownership.reader_reading_into_a_list))

let () =
  Harness.test "the `Cursor` trait's own methods are called on a cursor" (fun () ->
      expect_fine Fixtures.Ownership.find_and_fold_on_cursors);
  Harness.test "a cursor over `Plain` elements can be passed to generic code" (fun () ->
      expect_fine Fixtures.Ownership.collect_of_a_list_cursor)

let () =
  let journal = Fixtures.Ownership.journal in
  let expect_rejected = expect_rejected_after journal in
  expect_rejected "a capability's implementation cannot store a view argument"
    Fixtures.Ownership.journal_keeping_a_view "ownership.view_crosses_capability";
  expect_rejected "a capability's method cannot return a view of the implementation's state"
    Fixtures.Ownership.journal_returning_a_view_of_its_lines "ownership.view_crosses_capability";
  Harness.test "an implementation can store a copy and return a view that it was constructed with"
    (fun () ->
      expect_fine (journal ^ Fixtures.Ownership.journal_storing_a_copy_and_lending_its_label));
  Harness.test
    "a method outside a capability's `impl` can store a view argument and return a view of `self`"
    (fun () -> expect_fine Fixtures.Ownership.keeper_storing_a_view)

let () =
  let url = "type Url(scheme: String, user: Option[String])\n\n" in
  let expect_accepted = expect_accepted_after url in
  expect_accepted "a view of a `match` binding of a parameter can be returned"
    Fixtures.Ownership.url_user_through_a_match;
  expect_accepted "a view of an `is` binding of a parameter can be returned"
    Fixtures.Ownership.url_user_through_an_is;
  expect_accepted "a view of a `let` alias of a part of a parameter can be returned"
    Fixtures.Ownership.url_scheme_through_a_let;
  expect_accepted "a view of a loop variable over a parameter can be returned"
    Fixtures.Ownership.first_name_returned_from_a_loop;
  Harness.test "a view of a `match` binding of a local cannot be returned" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.view_of_a_match_binding_of_a_local_returned
        "ownership.view_escapes");
  Harness.test "a place cannot be mutated while a view of its `match` binding is live" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.user_assigned_while_a_view_of_its_binding_lives
        "ownership.mutated_while_viewed")

let () =
  let helpers = Fixtures.Ownership.holder_and_wait in
  let expect_rejected = expect_rejected_after helpers in
  let expect_accepted = expect_accepted_after helpers in
  expect_rejected
    "one branch of a `concurrent` block cannot mutate a place that another branch uses"
    ~says:"`concurrent` block" Fixtures.Ownership.concurrent_branch_mutating_a_viewed_list
    "ownership.data_race";
  expect_rejected "an iteration of a `concurrent for` can mutate only its own element and locals"
    ~says:"`concurrent for`" Fixtures.Ownership.concurrent_for_mutating_a_total
    "ownership.data_race";
  expect_rejected "a `concurrent` branch must reinitialize a place lent `mut` that it moves out of"
    Fixtures.Ownership.concurrent_branch_leaving_a_holder_moved "ownership.not_reinitialized";
  expect_accepted
    "a `concurrent` branch can move a value out of a place lent `mut` and reinitialize it"
    Fixtures.Ownership.concurrent_branch_moving_out_of_a_mut_holder;
  expect_rejected
    "a place moved out before a `concurrent` block must be reinitialized where a branch returns"
    Fixtures.Ownership.holder_items_moved_before_a_concurrent_block "ownership.not_reinitialized";
  let pair = Fixtures.Ownership.pair in

  Harness.test
    "a `concurrent for` cannot change the elements of a collection that is not a `List` or an \
     `Array`" (fun () ->
      expect_one_diagnostic ~says:"Only a `List` or an `Array`"
        (pair ^ Fixtures.Ownership.concurrent_for_changing_elements_of_a_pair)
        "ownership.data_race");
  Harness.test "a `concurrent for` can mutate the elements of a `List`" (fun () ->
      expect_fine (pair ^ Fixtures.Ownership.concurrent_for_mutating_rows));
  Harness.test "a `concurrent for` can read the elements of any collection" (fun () ->
      expect_fine (pair ^ Fixtures.Ownership.concurrent_for_reading_every_collection));
  Harness.test "a `concurrent for` cannot iterate over a cursor of views" (fun () ->
      expect_one_diagnostic ~says:"`view List[Int64]` is a view"
        (pair ^ Fixtures.Ownership.concurrent_for_over_a_cursor_of_views)
        "ownership.task_outlives_view");
  Harness.test "a `concurrent for` can iterate over a cursor of owned values or of `Plain` copies"
    (fun () -> expect_fine (pair ^ Fixtures.Ownership.concurrent_for_over_owned_and_plain_cursors))

let () =
  let bump = Fixtures.Ownership.bump_returning_false in
  Harness.test "a guard cannot mutate the scrutinee" (fun () ->
      expect_one_diagnostic
        (bump ^ Fixtures.Ownership.guard_mutating_the_scrutinee)
        "ownership.mutated_while_viewed");
  Harness.test "a guard can mutate another place, and an arm's body can mutate the scrutinee"
    (fun () -> expect_fine (bump ^ Fixtures.Ownership.guard_mutating_another_place));
  Harness.test "a guard cannot move a pattern binding of `match own`" (fun () ->
      expect_one_diagnostic
        "fn consume(items: own List[Int64]) -> Bool {\n\
        \  items.length() > 0\n\
         }\n\n\
         fn check(opt: own Option[List[Int64]]) -> Option[List[Int64]] {\n\
        \  match own opt {\n\
        \    Some(items) if consume(own items) => None\n\
        \    other => other\n\
        \  }\n\
         }\n"
        "ownership.not_owned")

let () =
  let names = "let names: List[Int64] = [1, 2]\n\n" in
  let config = Fixtures.Ownership.config in
  List.iter
    (fun (construct, text) ->
      Harness.test (construct ^ " is an error") (fun () ->
          expect_one_diagnostic text "ownership.not_owned"))
    [
      ("moving a constant with `own`", keep ^ names ^ Fixtures.Ownership.moving_a_constant_with_own);
      ( "moving a field of a constant with `own`",
        keep ^ config ^ Fixtures.Ownership.moving_a_field_of_a_constant_with_own );
      ( "passing a constant to an `own` parameter",
        keep ^ names ^ Fixtures.Ownership.passing_a_constant_to_an_own_parameter );
      ( "passing a type's constant to an `own` parameter",
        keep ^ config ^ Fixtures.Ownership.passing_a_types_constant_to_an_own_parameter );
      ("binding a constant with `var`", names ^ Fixtures.Ownership.binding_a_constant_with_var);
      ( "binding a type's constant with `var`",
        config ^ Fixtures.Ownership.binding_a_types_constant_with_var );
    ];
  Harness.test "an owned value from a constant must be copied" (fun () ->
      expect_one_diagnostic
        (names ^ Fixtures.Ownership.constant_list_returned)
        "ownership.needs_owned");
  Harness.test "a constant can be read, viewed, copied, and returned as a view" (fun () ->
      expect_fine (keep ^ names ^ Fixtures.Ownership.constant_read_viewed_copied_and_returned));
  List.iter
    (fun (construct, text, code) ->
      Harness.test (construct ^ " is moved with `own` on the scrutinee") (fun () ->
          expect_one_diagnostic text code ~says:"Move `pair` with `own` where `items` is bound"))
    [
      ( "a view that a match binds from an owned scrutinee",
        keep ^ Fixtures.Ownership.view_bound_from_an_owned_scrutinee_moved,
        "ownership.not_owned" );
      ( "a view that `is` binds from an owned scrutinee",
        keep ^ Fixtures.Ownership.view_bound_by_is_from_an_owned_scrutinee_moved,
        "ownership.not_owned" );
      ( "a returned view that a match binds from an owned scrutinee",
        Fixtures.Ownership.view_bound_from_an_owned_scrutinee_returned,
        "ownership.needs_owned" );
    ];
  Harness.test "a view bound from a field of an owned scrutinee is copied, not moved" (fun () ->
      expect_one_diagnostic
        (keep ^ Fixtures.Ownership.view_bound_from_a_field_of_an_owned_scrutinee_moved)
        "ownership.not_owned" ~says:"Copy it instead");
  let bag = Fixtures.Ownership.bag in
  Harness.test "a compound assignment's operand may mutate the target, because it runs first"
    (fun () ->
      expect_fine (bag ^ Fixtures.Ownership.compound_assignment_whose_operand_grows_its_target));
  Harness.test "a compound assignment's lent operand cannot be mutated by the target's index keys"
    (fun () ->
      expect_one_diagnostic
        (bag ^ Fixtures.Ownership.compound_assignment_whose_index_spoils_its_operand)
        "ownership.mutated_while_viewed");
  Harness.test "a message quotes the operand that a compound assignment holds" (fun () ->
      expect_one_diagnostic ~says:"through `others[0]`, which views it"
        (bag ^ Fixtures.Ownership.compound_assignment_whose_index_spoils_its_operand)
        "ownership.mutated_while_viewed")

let () =
  Harness.test "the default of a parameter of a view type views a value that lasts for the call"
    (fun () -> expect_fine Fixtures.Ownership.view_parameters_with_owned_defaults);
  Harness.test "a moved place cannot be used" (fun () ->
      expect_one_diagnostic
        (keep ^ Fixtures.Ownership.list_moved_then_read)
        "ownership.use_after_move");
  Harness.test "a moved place whose type is not `Copyable` cannot be used" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.token_moved_then_read "ownership.use_after_move");
  Harness.test "a `let` that reads a moved place is reported at the place" (fun () ->
      expect_one_diagnostic
        (keep ^ Fixtures.Ownership.list_moved_then_bound)
        "ownership.use_after_move" ~at:("items\n  look", 1));
  Harness.test "a tagged string moves its interpolations, and a plain string reads them" (fun () ->
      let shout = Fixtures.Ownership.shout in
      expect_one_diagnostic (shout ^ Fixtures.Ownership.shout_of_a_name) "ownership.not_owned";
      expect_fine (shout ^ Fixtures.Ownership.shout_of_a_copied_name);
      expect_fine (shout ^ Fixtures.Ownership.shout_of_an_own_name);
      expect_fine Fixtures.Ownership.plain_string_of_a_name);
  Harness.test "a value of an associated type that `Plain` bounds is copied, not moved" (fun () ->
      expect_fine
        "trait Get {\n\
        \  type Value: Plain\n\
         }\n\n\
         fn twice[Source: Get](value: Source.Value) -> List[Source.Value] {\n\
        \  [value, value]\n\
         }\n");
  Harness.test "a `Plain` place is copied, not moved" (fun () ->
      expect_fine Fixtures.Ownership.plain_place_passed_own);
  Harness.test "a place moved by an argument cannot be read by a later argument of the same call"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.call_moving_then_reading_a_list
        "ownership.use_after_move");
  Harness.test "labeled arguments move and read places in the order written" (fun () ->
      expect_fine Fixtures.Ownership.list_read_by_a_label_before_another_moves_it;
      expect_one_diagnostic Fixtures.Ownership.list_moved_by_a_label_before_another_reads_it
        "ownership.use_after_move");
  Harness.test "a place moved on one path cannot be used after the paths join" (fun () ->
      expect_one_diagnostic
        (keep ^ Fixtures.Ownership.list_moved_on_one_path)
        "ownership.use_after_move");
  Harness.test "a place moved in a loop is moved in the loop's next iteration" (fun () ->
      expect_one_diagnostic
        (keep ^ Fixtures.Ownership.list_moved_in_a_loop)
        "ownership.use_after_move");
  Harness.test "a place is usable again once it is assigned" (fun () ->
      expect_fine (keep ^ Fixtures.Ownership.moved_var_reassigned));
  Harness.test
    "a field of a place moved out whole cannot be assigned, which prevents a double free of its \
     other fields" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.field_assigned_after_its_pair_moved
        "ownership.use_after_move");
  Harness.test "a field can be moved out by itself" (fun () ->
      expect_fine Fixtures.Ownership.field_of_a_config_moved_out);
  Harness.test "a read-only parameter cannot be moved" (fun () ->
      expect_one_diagnostic (keep ^ Fixtures.Ownership.read_only_pile_moved) "ownership.not_owned");
  Harness.test "a field moved out of a `mut` parameter must be reinitialized" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.field_moved_out_of_a_mut_config
        "ownership.not_reinitialized");
  Harness.test "a local that a value is moved into has no view of the moved place" (fun () ->
      expect_fine Fixtures.Ownership.local_moved_into_then_reassigned);
  (let holder = "type Holder(items: List[Int64], count: UInt64)\n\n" in
   let expect_accepted = expect_accepted_after holder in
   let expect_rejected = expect_rejected_after holder in
   expect_accepted "a field of a place lent `mut` can be moved out and reinitialized"
     Fixtures.Ownership.field_of_mut_self_moved_out_and_reinitialized;
   expect_rejected "a field moved out of `mut self` must be reinitialized"
     Fixtures.Ownership.field_moved_out_of_mut_self "ownership.not_reinitialized";
   expect_accepted "a place lent `mut` can be moved out whole and reinitialized"
     Fixtures.Ownership.mut_slot_moved_out_and_reset;
   Harness.test
     "a place lent `mut` that is moved out whole must be reinitialized by the body's last \
      expression" (fun () ->
       expect_one_diagnostic
         (holder ^ Fixtures.Ownership.mut_holder_moved_out_whole)
         "ownership.not_reinitialized" ~at:("moved", 2));
   expect_rejected "a place lent `mut` must be reinitialized on every path"
     Fixtures.Ownership.mut_holder_reinitialized_on_one_path "ownership.not_reinitialized";
   Harness.test "a place lent `mut` cannot be used while it is moved out" (fun () ->
       expect_one_diagnostic
         (holder ^ Fixtures.Ownership.mut_holder_read_while_moved_out)
         "ownership.use_after_move");
   expect_accepted "a `mut` loop variable can be moved out and reinitialized in the iteration"
     Fixtures.Ownership.mut_loop_variable_moved_out_and_reinitialized;
   expect_rejected "a `mut` loop variable that is moved out must be reinitialized in the iteration"
     Fixtures.Ownership.mut_loop_variable_moved_out "ownership.not_reinitialized";
   expect_rejected "a `mut` binding of a `match` that is moved out must be reinitialized in the arm"
     Fixtures.Ownership.mut_match_binding_moved_out "ownership.not_reinitialized";
   expect_rejected "a lending method must reinitialize a place of its caller that it moved out"
     Fixtures.Ownership.holder_lending_its_moved_items "ownership.not_reinitialized");
  Harness.test "one place cannot be passed `mut` twice to one call" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.swap_of_one_place "ownership.conflicting_loan");
  Harness.test "a place cannot be mutated while a view of it is live" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.push_while_a_view_lives
        "ownership.mutated_while_viewed");
  Harness.test "a place can be mutated once the view of it is dead" (fun () ->
      expect_fine Fixtures.Ownership.push_after_a_view_is_dead);
  Harness.test "a function cannot return a view of its own local" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.view_of_a_local_returned "ownership.view_escapes");
  Harness.test "a function cannot return a view of its local nested in a type nested in itself"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.nested_holder_of_a_local_view_returned
        "ownership.view_escapes");
  Harness.test "a function cannot return a view of its local stored as an associated type"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.associated_part_of_a_local_returned
        "ownership.view_escapes");
  Harness.test "a function can return a view of its parameter" (fun () ->
      expect_fine Fixtures.Ownership.view_of_a_parameter_returned);
  Harness.test "a view-typed local that views nothing can be returned" (fun () ->
      expect_fine Fixtures.Ownership.view_local_of_a_string_literal_returned);
  List.iter
    (fun (position, text) ->
      Harness.test (position ^ " that is a place needs `own`") (fun () ->
          expect_one_diagnostic text "ownership.needs_owned"))
    [
      ("a `var`'s value", Fixtures.Ownership.var_initialized_from_an_own_parameter);
      ("an assigned value", Fixtures.Ownership.assignment_of_an_own_parameter_to_a_var);
      ("an argument to an `own` parameter", Fixtures.Ownership.own_list_passed_without_own);
      ("the base of a record update", Fixtures.Ownership.record_update_of_an_own_parameter);
      ( "the receiver of a method that takes `own self`",
        Fixtures.Ownership.own_receiver_moved_without_own );
    ];
  Harness.test
    "a receiver that owns data, passed to a trait's `own self` method written in full, needs `own`"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.consumed_written_in_full_on_a_place_that_owns_data
        "ownership.needs_owned");
  Harness.test "the base of a record update that copies implicitly takes no `own`" (fun () ->
      expect_fine Fixtures.Ownership.record_update_of_a_copied_point);
  Harness.test "a map literal's keys and values must be owned" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.map_literal_of_an_own_name "ownership.needs_owned");
  Harness.test "a constant's value and a default may hold a constant without a copy" (fun () ->
      expect_fine Fixtures.Ownership.constants_and_defaults_holding_a_constant);
  Harness.test "a constant's value cannot be a view of a temporary" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.constant_viewing_a_temporary "ownership.view_escapes"
        ~says:"A constant is a view only of another constant.");
  Harness.test "a constant's value may be a view of a constant, or of a view that a call returns"
    (fun () -> expect_fine Fixtures.Ownership.constants_viewing_constants);
  Harness.test "a constant's value cannot pass a constant to an `own` parameter" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.constant_passing_a_constant_to_an_own_parameter
        "ownership.not_owned");
  Harness.test "the condition of an assertion by evaluation cannot move a constant" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.assertion_by_evaluation_moving_a_constant
        "ownership.not_owned");
  List.iter
    (fun (place, text) ->
      Harness.test
        ("an owned value from " ^ place ^ " must be copied")
        (fun () -> expect_one_diagnostic text "ownership.not_owned"))
    [
      ("a read-only parameter in a list literal", Fixtures.Ownership.list_of_a_name_parameter);
      ( "a read-only parameter passed to an `own` parameter",
        keep ^ Fixtures.Ownership.read_only_pile_passed_without_own );
      ( "a read-only parameter used as a map key",
        Fixtures.Ownership.map_assignment_with_a_viewed_host );
      ( "a read-only receiver of a method that takes `own self`",
        Fixtures.Ownership.read_only_receiver_moved );
      ( "a `let` bound to a string literal",
        Fixtures.Ownership.var_initialized_from_a_string_literal_let );
      ("an element of an `own` list", Fixtures.Ownership.var_initialized_from_an_element);
      ("a lambda's capture", Fixtures.Ownership.list_of_a_capture);
    ];
  List.iter
    (fun (place, text, code) ->
      Harness.test ("moving " ^ place ^ " is rejected") (fun () -> expect_one_diagnostic text code))
    [
      ( "a read-only parameter passed `own`",
        keep ^ Fixtures.Ownership.read_only_pile_moved,
        "ownership.not_owned" );
      ( "a `let` bound to a string literal and moved into a `var`",
        Fixtures.Ownership.string_literal_let_moved_into_a_var,
        "ownership.not_owned" );
      ( "an element moved into a `var`",
        Fixtures.Ownership.element_moved_into_a_var,
        "ownership.not_owned" );
      ( "a read-only parameter moved into a list literal",
        Fixtures.Ownership.list_of_a_moved_name_parameter,
        "ownership.not_owned" );
      ( "a place moved into a `var` and used afterward",
        Fixtures.Ownership.list_moved_into_a_var_then_read,
        "ownership.use_after_move" );
      ( "a receiver moved with `own` and used afterward",
        Fixtures.Ownership.bag_moved_by_its_receiver_then_read,
        "ownership.use_after_move" );
    ];
  Harness.test "a field of an element is part of an element, which cannot be moved" (fun () ->
      expect_one_diagnostic ~says:"`rows[...].label` is part of an element"
        Fixtures.Ownership.field_of_an_element_moved_into_a_var "ownership.not_owned");
  Harness.test "an associated type that grows a type reaches the recursion limit" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.associated_type_that_grows_its_type
        "types.recursion_limit" ~says:"needs more than 64 nested types");
  Harness.test "a lending method can lend from a `return` inside a loop" (fun () ->
      expect_fine Fixtures.Ownership.bag_lending_from_a_loop)

let () =
  let bag = "type Bag(items: List[Int64])\n\n" in
  Harness.test "an impl method's read-only parameter may be returned as a view" (fun () ->
      expect_fine (bag ^ Fixtures.Ownership.impl_method_returning_a_view_of_its_parameter));
  Harness.test "an impl method cannot move a read-only parameter" (fun () ->
      expect_one_diagnostic
        (keep ^ bag ^ Fixtures.Ownership.impl_method_moving_a_read_only_parameter)
        "ownership.not_owned");
  Harness.test "an impl method may move a field of an owned self" (fun () ->
      expect_fine (bag ^ Fixtures.Ownership.impl_method_moving_a_field_of_own_self));
  Harness.test "a trait's method with a body is checked too" (fun () ->
      expect_one_diagnostic
        (keep ^ Fixtures.Ownership.trait_method_body_moving_a_read_only_parameter)
        "ownership.not_owned")

let () =
  Harness.test
    "a loop body cannot mutate the collection that the loop iterates over, even inside a branch"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.loop_mutating_its_list_in_a_branch
        "ownership.mutated_while_viewed");
  Harness.test "a loop body cannot pass `mut` the collection that the loop iterates over" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.loop_pushing_onto_its_list
        "ownership.mutated_while_viewed");
  Harness.test "a `concurrent for` cannot pass `mut` a place from outside the loop" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.concurrent_for_pushing_onto_an_outer_list
        "ownership.data_race");
  Harness.test
    "a `concurrent for` cannot assign a place from outside the loop, even inside a branch"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.concurrent_for_assigning_an_outer_var
        "ownership.data_race");
  Harness.test "a `concurrent for` can mutate its own element and locals" (fun () ->
      expect_fine Fixtures.Ownership.concurrent_for_mutating_its_element_and_locals);
  Harness.test "a call cannot take a view of a place that another argument moves" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.call_viewing_and_moving_one_list
        "ownership.mutated_while_viewed");
  Harness.test "a Plain place passed own is copied, so the call may use it twice" (fun () ->
      expect_fine Fixtures.Ownership.plain_place_passed_twice)

let () =
  Harness.test "a call's result does not view a `Plain` argument" (fun () ->
      expect_fine Fixtures.Ownership.window_of_a_plain_start);
  Harness.test "a diverging path of a lending method need not lend" (fun () ->
      expect_fine Fixtures.Ownership.grid_cell_that_may_diverge)

let () =
  Harness.test "a list is not mutated while a variant built from its element is live" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.list_mutated_while_a_variant_views_its_element
        "ownership.mutated_while_viewed");
  Harness.test "an element given where the binding declares an owner is not moved" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.element_given_where_an_owner_is_declared
        "ownership.not_owned");
  Harness.test "an element given to a type parameter that no view meets is not moved" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.element_given_to_a_parameter_that_is_stored
        "ownership.not_owned");
  Harness.test "an element given after an owned argument decided the type is not moved" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.element_given_after_an_owned_argument
        "ownership.not_owned");
  Harness.test "a temporary given after a place decided the type is kept by `let`" (fun () ->
      expect_fine Fixtures.Ownership.temporary_given_after_a_borrowed_argument);
  Harness.test "a temporary given after a place decided the type is dropped for `var`" (fun () ->
      expect_one_diagnostic
        "fn pick[Value](first: own Value, second: own Value) -> Value {\n\
        \  second\n\
         }\n\n\
         fn length_of_the_second(names: List[String]) -> UInt64 {\n\
        \  var chosen = pick(names[0], second: \"fig\".copy())\n\
        \  chosen.length()\n\
         }\n"
        "ownership.views_temporary")

let () =
  Harness.test "a cursor cannot view a temporary that the statement drops" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.cursor_over_a_temporary_string
        "ownership.views_temporary");
  Harness.test "a cursor cannot view a block's value that the statement drops" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.cursor_over_a_block_value "ownership.views_temporary");
  Harness.test "a cursor cannot view a record update that the statement drops" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.cursor_over_a_record_update
        "ownership.views_temporary");
  Harness.test "a cursor may view a named value" (fun () ->
      expect_fine Fixtures.Ownership.cursor_over_a_named_string);
  Harness.test "a cursor may view a string literal, which has static storage" (fun () ->
      expect_fine Fixtures.Ownership.cursor_over_a_string_literal);
  Harness.test "a value computed from a temporary's view is fine" (fun () ->
      expect_fine Fixtures.Ownership.length_of_a_range_of_a_temporary);
  Harness.test "a view of a temporary cannot be returned" (fun () ->
      expect_one_diagnostic
        (Fixtures.Ownership.make ^ Fixtures.Ownership.range_of_a_temporary_returned)
        "ownership.view_escapes")

let () =
  let make = Fixtures.Ownership.make in
  Harness.test
    "a borrowed string in a tagged template is taken as a view where the interpolation type \
     converts from one" (fun () ->
      expect_fine Fixtures.Ownership.template_interpolation_taken_as_a_view);
  Harness.test
    "a borrowed string in a tagged template is moved where the interpolation type converts only \
     from an owned string" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.template_interpolation_that_needs_an_owned_string
        "ownership.not_owned");
  Harness.test "a `let` can bind a range of a temporary list" (fun () ->
      expect_fine Fixtures.Ownership.let_of_a_range_of_a_temporary);
  Harness.test "a `let` can bind an element of a temporary list" (fun () ->
      expect_fine Fixtures.Ownership.let_of_an_element_of_a_temporary);
  Harness.test "a `var` cannot bind a range of a list, which stays in the list" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.var_of_a_range "ownership.not_owned"
        ~says:"keep a view of it in a place of type `view List[Int64]`");
  Harness.test "a range of a name bound to a parameter views the parameter" (fun () ->
      expect_fine Fixtures.Ownership.range_of_a_name_bound_to_a_parameter_returned);
  Harness.test "a `let` keeps a temporary that a record field it constructs views" (fun () ->
      expect_fine (make ^ Fixtures.Ownership.let_of_a_record_viewing_a_temporary));
  Harness.test "a `let` keeps a temporary that is a method's receiver" (fun () ->
      expect_fine (make ^ Fixtures.Ownership.let_of_a_view_of_a_temporary_receiver));
  Harness.test "a range of a temporary cannot outlive the `let` that keeps the temporary" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.range_of_a_kept_temporary_outliving_its_block
        "ownership.views_temporary");
  Harness.test "a view of a name bound to a string literal outlives the function" (fun () ->
      expect_fine Fixtures.Ownership.name_of_a_string_literal_returned);
  Harness.test "a match of string literals where a `view String` is expected is one" (fun () ->
      expect_fine Fixtures.Ownership.match_of_string_literals);
  Harness.test "a `let` bound to a string literal is a view" (fun () ->
      expect_fine Fixtures.Ownership.string_literal_let_read_twice);
  Harness.test "a returned `let` bound to a string literal is reported as a view of the literal"
    (fun () ->
      expect_one_diagnostic ~says:"`text` views a string literal. Return a copy."
        Fixtures.Ownership.string_literal_let_returned "ownership.needs_owned");
  Harness.test "a moved `let` bound to a string literal is reported as a view of the literal"
    (fun () ->
      expect_one_diagnostic ~says:"`text` views a string literal, so it cannot be moved"
        Fixtures.Ownership.string_literal_let_moved_into_a_var "ownership.not_owned");
  Harness.test "a moved `let` bound to a place is reported as a view" (fun () ->
      expect_one_diagnostic ~says:"`other` is a view, so it cannot be moved"
        Fixtures.Ownership.let_of_a_place_moved_into_a_var "ownership.not_owned")

let () =
  Harness.test "a view of a local cannot outlive the local's block" (fun () ->
      expect_one_diagnostic
        (Fixtures.Ownership.make ^ Fixtures.Ownership.view_of_a_block_local_kept)
        "ownership.view_escapes");
  Harness.test "a view of a part that a loop owns cannot outlive the iteration" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.view_of_an_owned_loop_variable_kept
        "ownership.view_escapes");
  Harness.test "a view of a part that a loop lends can outlive the iteration" (fun () ->
      expect_fine Fixtures.Ownership.view_of_a_lent_loop_variable_kept)

let () =
  Harness.test "assigning a `var` a new view ends its view of a local" (fun () ->
      expect_fine (Fixtures.Ownership.make ^ Fixtures.Ownership.var_reassigned_from_a_local_view));
  Harness.test "assigning a `var` a new view ends its view of the old place" (fun () ->
      expect_fine Fixtures.Ownership.var_reassigned_from_one_view_to_another);
  Harness.test "assigning a field a new view keeps the record's other views" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.field_assigned_a_new_view
        "ownership.mutated_while_viewed")

let () =
  Harness.test "a loop over a list of `String` elements is lent each element" (fun () ->
      expect_fine Fixtures.Ownership.loop_over_a_list_of_strings);
  Harness.test "a loop over a call's result owns each element" (fun () ->
      expect_fine Fixtures.Ownership.element_moved_out_of_a_loop_over_a_called_list);
  Harness.test "a loop over a call's view, such as `keys()`, views each element" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.element_of_a_loop_over_called_keys_passed_owned
        "types.mismatch" ~says:"holds a view where an owned value is expected")

let () =
  Harness.test "is on a temporary binds its parts as owned, as match does" (fun () ->
      expect_fine Fixtures.Ownership.is_on_a_temporary_kept);
  Harness.test "a let of the result of a call with a mode keyword binds it owned" (fun () ->
      expect_fine Fixtures.Ownership.let_of_a_mut_pop_kept);
  Harness.test "is on a place binds views of its parts" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.is_on_a_parameter_kept "ownership.not_owned")

let () =
  Harness.test "a part moved out of a match on an owned parameter is reported" (fun () ->
      expect_one_diagnostic ~says:"`name` views part of `entry`, so it cannot be moved"
        Fixtures.Ownership.match_on_an_own_parameter_moved_out "ownership.not_owned");
  Harness.test "a part moved out of an is on an owned parameter is reported" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.is_on_an_own_parameter_moved_out
        "ownership.not_owned");
  Harness.test "a part returned from a match on an owned parameter is reported" (fun () ->
      expect_one_diagnostic ~says:"`text` views part of `present`"
        Fixtures.Ownership.match_binding_of_an_own_parameter_returned "ownership.needs_owned");
  Harness.test "a `let` of an owned parameter that is moved on is reported" (fun () ->
      expect_one_diagnostic ~says:"`other` views `name`, so it cannot be moved"
        Fixtures.Ownership.let_of_an_own_parameter_moved_out "ownership.not_owned");
  Harness.test "a part moved out of a match on a read-only parameter is reported" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.is_on_a_parameter_kept "ownership.not_owned");
  Harness.test "a part of a scrutinee that a lambda captures is reported" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.match_on_a_captured_own_parameter_returned
        "ownership.needs_owned")

let () =
  Harness.test "a match arm cannot move a part of a view into an owned `let`" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.part_of_a_view_yielded_by_a_match_arm
        "ownership.not_owned" ~at:("code.graph", 1)
        ~says:
          "`code.graph` is part of a view, so it cannot be moved: its new owner would free it \
           while the viewed value's owner still holds it.");
  Harness.test "a part of a view that a call returns cannot be moved" (fun () ->
      expect_one_diagnostic
        (keep ^ Fixtures.Ownership.part_of_a_returned_view_moved)
        "ownership.not_owned" ~at:("first(codes).items", 1));
  Harness.test "a part of a view that a field of an owned record holds cannot be moved" (fun () ->
      expect_one_diagnostic
        (keep ^ Fixtures.Ownership.part_of_a_view_field_moved)
        "ownership.not_owned" ~at:("entry.code.items", 1));
  Harness.test "a part of an owned view cannot be returned" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.part_of_an_owned_view_returned
        "ownership.needs_owned" ~at:("code.items", 1) ~says:"`code.items` is not owned here");
  Harness.test "a part of a view bound from an owned scrutinee is reported as part of a view"
    (fun () ->
      expect_one_diagnostic
        (keep ^ Fixtures.Ownership.part_of_a_view_bound_from_an_owned_scrutinee_moved)
        "ownership.not_owned" ~at:("code.items", 1) ~says:"`code.items` is part of a view");
  Harness.test "an owned field of a record that holds a view can be moved" (fun () ->
      expect_fine (keep ^ Fixtures.Ownership.owned_field_of_a_record_holding_a_view_moved))

let () =
  Harness.test "a `String` cannot be mutated while a view that its view's method returned is live"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.string_mutated_while_its_trimmed_view_is_live
        "ownership.mutated_while_viewed");
  Harness.test "a `List` lends a part through a lending method" (fun () ->
      expect_fine Fixtures.Ownership.then_block_reading_a_part_that_a_list_lends);
  Harness.test "a `List` cannot be mutated while a name aliases a part that a method of `List` lent"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.then_block_mutating_the_list_that_lends
        "ownership.mutated_while_viewed");
  Harness.test "a `List` cannot be passed `mut` to a method while a range of it is live" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.list_sorted_while_a_range_of_it_is_live
        "ownership.mutated_while_viewed");
  Harness.test
    "an `Array` cannot be assigned while a name aliases a part that a method of `List` lent"
    (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.array_of_strings_assigned_while_a_part_it_lent_is_aliased
        "ownership.mutated_while_viewed");
  Harness.test "an `Array` cannot be passed `mut` to a method of `List` while a range of it is live"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.array_sorted_while_a_range_of_it_is_live
        "ownership.mutated_while_viewed")

let () =
  List.iter
    (fun (lender, fixture) ->
      Harness.test
        (Printf.sprintf "%s cannot be assigned while a view that a call returned of it is live"
           lender) (fun () -> expect_one_diagnostic fixture "ownership.mutated_while_viewed"))
    [
      ("a `Plain` array", Fixtures.Ownership.plain_array_assigned_while_a_view_of_it_is_live);
      ( "a `Plain` array passed to a function",
        Fixtures.Ownership.plain_array_assigned_while_a_view_a_call_returned_is_live );
      ( "a `Plain` record that holds an array",
        Fixtures.Ownership.record_holding_an_array_assigned_while_a_view_of_it_is_live );
    ];
  Harness.test "a view of a temporary `Plain` array cannot outlive the temporary" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.view_of_a_temporary_plain_array_kept
        "ownership.views_temporary");
  Harness.test "a `Plain` array can be assigned after the last use of a view of it" (fun () ->
      expect_fine Fixtures.Ownership.plain_array_assigned_after_the_last_use_of_a_view_of_it);
  Harness.test "a `Plain` record that holds no array lends nothing to a view that a call returns"
    (fun () ->
      expect_fine Fixtures.Ownership.plain_record_assigned_while_a_view_a_call_returned_is_live)

let () =
  let make = Fixtures.Ownership.make_an_option_of_a_string in
  Harness.test "a binding inside a loop is a new one each time, so it may be moved" (fun () ->
      expect_fine (make ^ Fixtures.Ownership.binding_moved_inside_a_loop));
  Harness.test "an `is` binding of a `while` condition may be moved in every iteration" (fun () ->
      expect_fine (make ^ Fixtures.Ownership.is_binding_moved_in_a_while_condition));
  Harness.test "an is binding in an if inside a loop may be moved" (fun () ->
      expect_fine (make ^ Fixtures.Ownership.is_binding_moved_in_an_if_in_a_loop));
  Harness.test "a let-else binding inside a loop may be moved" (fun () ->
      expect_fine (make ^ Fixtures.Ownership.let_else_binding_moved_in_a_loop));

  Harness.test "an `is` binding after `&&` in a `while` condition may be moved in every iteration"
    (fun () ->
      expect_fine (make ^ Fixtures.Ownership.is_binding_after_and_moved_in_a_while_condition))

let () =
  Harness.test "a `Plain` name that an `if` condition binds is a copy, which views nothing"
    (fun () -> expect_fine Fixtures.Ownership.plain_copy_bound_by_an_if);
  Harness.test "the then-block may mutate the lender when the condition binds only copies"
    (fun () -> expect_fine Fixtures.Ownership.word_counts);
  Harness.test "a name bound before a test after `&&` fails ends with the part it aliases"
    (fun () -> expect_fine Fixtures.Ownership.is_binding_before_a_failing_and);
  Harness.test "the else-block may mutate the lender" (fun () ->
      expect_fine Fixtures.Ownership.else_block_mutating_the_lender);
  Harness.test "a lambda's parameter in the condition views nothing" (fun () ->
      expect_fine Fixtures.Ownership.then_block_mutating_the_lender_after_a_lambda_in_the_condition);
  Harness.test "the then-block cannot mutate a list while a name the condition binds views it"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.then_block_mutating_the_lender
        "ownership.mutated_while_viewed"
        ~says:"`names` cannot be passed `mut` while `name`, which views it, is still live.");
  Harness.test "a `while` body cannot mutate a list while a name the condition binds views it"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.while_body_mutating_the_lender
        "ownership.mutated_while_viewed"
        ~says:"`names` cannot be passed `mut` while `name`, which views it, is still live.");
  Harness.test
    "a name an `if` condition binds may view a parameter when the `if` is the function's result"
    (fun () -> expect_fine Fixtures.Ownership.if_as_the_result_aliasing_the_lent_part);
  Harness.test
    "a name an `if` condition binds may view a parameter when the `if` is a lambda's result"
    (fun () -> expect_fine Fixtures.Ownership.if_as_a_lambda_result_aliasing_the_lent_part);
  Harness.test
    "the then-block of the function's result cannot mutate a list while a name the condition binds \
     views it" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.then_block_of_the_result_mutating_the_lender
        "ownership.mutated_while_viewed")

let () =
  Harness.test "a `match` arm may mutate the scrutinee's list when it binds only copies" (fun () ->
      expect_fine Fixtures.Ownership.arm_mutating_the_lender_when_it_binds_only_copies);
  Harness.test "a `match` arm that binds no name may mutate the scrutinee's list" (fun () ->
      expect_fine Fixtures.Ownership.arm_binding_nothing_mutating_the_lender);
  Harness.test "a `match` arm cannot mutate a list while a name it binds views it" (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.arm_mutating_the_lender_while_a_name_aliases_the_lent_part
        "ownership.mutated_while_viewed"
        ~says:"`names` cannot be passed `mut` while `name`, which views it, is still live.");
  Harness.test "an arm may mutate a list when its guard binds only copies" (fun () ->
      expect_fine Fixtures.Ownership.arm_mutating_the_lender_when_its_guard_binds_only_copies);
  Harness.test "the arm after a failed guard may mutate the list that the guard viewed" (fun () ->
      expect_fine Fixtures.Ownership.arm_after_a_failed_guard_mutating_the_guards_lender);
  Harness.test "a name that a guard binds may view a list until the arm ends" (fun () ->
      expect_fine Fixtures.Ownership.guard_binding_a_name_that_aliases_the_lent_part);
  Harness.test "an arm cannot mutate a list while a name its guard binds views it" (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership
        .arm_mutating_the_lender_while_a_name_its_guard_binds_aliases_the_lent_part
        "ownership.mutated_while_viewed"
        ~says:"`names` cannot be passed `mut` while `name`, which views it, is still live.")

let () =
  List.iter
    (fun (lender, fixture) ->
      Harness.test
        (Printf.sprintf "a list cannot be mutated while a name aliases a part lent by %s" lender)
        (fun () -> expect_one_diagnostic fixture "ownership.mutated_while_viewed"))
    [
      ("a range of it", Fixtures.Ownership.then_block_mutating_the_list_a_range_lends);
      ( "a part that a method of it lends",
        Fixtures.Ownership.then_block_mutating_the_list_a_method_lends );
      ("a range of it in a `match`", Fixtures.Ownership.match_arm_mutating_the_list_a_range_lends);
      ( "a range of it in a `while` condition",
        Fixtures.Ownership.while_body_mutating_the_list_a_range_lends );
      ( "a range of a range of it",
        Fixtures.Ownership.then_block_mutating_the_list_a_range_of_a_range_lends );
      ( "a view of it that a call returned",
        Fixtures.Ownership.then_block_mutating_the_list_a_returned_view_lends );
      ( "a field of a temporary that views it",
        Fixtures.Ownership.then_block_mutating_the_list_a_field_of_a_temporary_lends );
      ( "a range of a view of it",
        Fixtures.Ownership.then_block_mutating_the_list_a_view_of_a_view_lends );
    ];
  Harness.test "a list cannot be mutated while a name aliases an element of a range of it"
    (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.then_block_mutating_the_list_an_element_of_a_range_aliases
        "ownership.mutated_while_viewed");
  Harness.test "a list may be read while a name aliases a part that a range of it lent" (fun () ->
      expect_fine Fixtures.Ownership.then_block_reading_the_list_a_range_lends);
  Harness.test "a list may be mutated after a range of it lent a part that was copied" (fun () ->
      expect_fine Fixtures.Ownership.then_block_mutating_the_list_after_a_range_lent_a_copy);
  Harness.test "a list may be mutated in the statement after one in which a range of it lent a part"
    (fun () -> expect_fine Fixtures.Ownership.statement_after_a_range_lent_mutating_the_list);
  Harness.test "a temporary that owns its value lends a part without lending another list"
    (fun () -> expect_fine Fixtures.Ownership.then_block_mutating_a_temporary_list_that_lends)

let count_disjoint_obligations text =
  let packages = Support.setup [ ("app.main", text) ] in
  let file = Support.parse_file "app.main" in
  let database = Support.make_database packages in
  List.fold_left
    (fun total (declaration : Names.declaration) ->
      match Database.For_testing.read_ownership database declaration.key with
      | Value must_be_disjoint -> total + List.length must_be_disjoint
      | Failed | Blocked -> total)
    0
    ((Support.make_names packages).list_declarations_in file)

let () =
  Harness.test "two ranges of one list passed to one call produce one `Disjoint` obligation"
    (fun () ->
      let actual = count_disjoint_obligations Fixtures.Ownership.two_mut_ranges_of_one_list in
      if actual <> 1 then Harness.fail "%d obligations" actual);
  Harness.test "`concurrent` branches that mutate two elements produce one `Disjoint` obligation"
    (fun () ->
      let actual =
        count_disjoint_obligations Fixtures.Ownership.concurrent_branches_assigning_two_elements
      in
      if actual <> 1 then Harness.fail "%d obligations" actual);
  Harness.test
    "a `mut` range argument that may alias a view argument produces one `Disjoint` obligation"
    (fun () ->
      let actual =
        count_disjoint_obligations Fixtures.Ownership.mut_range_beside_a_view_of_the_same_list
      in
      if actual <> 1 then Harness.fail "%d obligations" actual);
  Harness.test
    "a `mut` element argument that may alias a view argument produces one `Disjoint` obligation"
    (fun () ->
      let actual =
        count_disjoint_obligations Fixtures.Ownership.mut_element_beside_a_view_of_the_same_list
      in
      if actual <> 1 then Harness.fail "%d obligations" actual);
  Harness.test
    "elements of two ranges of one list passed `mut` to one call produce one `Disjoint` obligation"
    (fun () ->
      let actual =
        count_disjoint_obligations Fixtures.Ownership.two_mut_elements_of_two_ranges_of_one_list
      in
      if actual <> 1 then Harness.fail "%d obligations" actual);
  Harness.test "elements of two ranges of ranges of one list can be passed `mut` to one call"
    (fun () -> expect_fine Fixtures.Ownership.two_mut_elements_of_two_ranges_of_ranges_of_one_list);
  Harness.test
    "elements of two ranges of ranges of one list passed `mut` to one call produce one `Disjoint` \
     obligation" (fun () ->
      let actual =
        count_disjoint_obligations
          Fixtures.Ownership.two_mut_elements_of_two_ranges_of_ranges_of_one_list
      in
      if actual <> 1 then Harness.fail "%d obligations" actual)

let grid = Fixtures.Ownership.grid
let counter = Fixtures.Ownership.counter_lending_its_count
let tally = Fixtures.Ownership.tally

let () =
  Harness.test
    "a part lent `mut` is mutated through its `mut self` method, with no mode keyword of its own"
    (fun () -> expect_fine (grid ^ Fixtures.Ownership.grid_cell_visited_through_mut));
  Harness.test "a part lent `mut` is assigned to" (fun () ->
      expect_fine (grid ^ Fixtures.Ownership.grid_cell_name_assigned_through_mut));
  Harness.test "a field of a view that a call returns is not assigned to" (fun () ->
      expect_one_diagnostic
        (grid ^ Fixtures.Ownership.grid_cell_name_assigned)
        "types.not_assignable");
  Harness.test "a view that a call returns is not passed `mut`" (fun () ->
      expect_one_diagnostic
        (grid ^ Fixtures.Ownership.grid_cell_passed_as_mut)
        "types.wrong_mode" ~says:"a view is read-only");
  Harness.test "a view that a call returns is not passed `own`" (fun () ->
      expect_one_diagnostic
        (grid ^ Fixtures.Ownership.grid_cell_moved)
        "types.mismatch" ~says:"copy it with `copy()`");
  Harness.test "a view that a call returns is not the receiver of a method that takes `own self`"
    (fun () ->
      expect_one_diagnostic (grid ^ Fixtures.Ownership.lent_receiver_moved) "types.wrong_receiver");
  Harness.test "a view that a call returns is not returned as an owned value" (fun () ->
      expect_one_diagnostic (grid ^ Fixtures.Ownership.grid_cell_returned) "types.mismatch");
  Harness.test "a `let` cannot bind a lent part" (fun () ->
      expect_one_diagnostic
        (grid ^ Fixtures.Ownership.let_of_a_grid_cell)
        "ownership.lent_part_escapes" ~at:("held", 1));
  Harness.test "a `let` cannot bind a field of a lent part" (fun () ->
      expect_one_diagnostic
        (grid ^ Fixtures.Ownership.let_of_a_grid_cell_name)
        "ownership.lent_part_escapes" ~at:("name = mut", 1));
  Harness.test "a `let` pattern cannot bind a part of a lent part" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.let_else_of_a_lent_option
        "ownership.lent_part_escapes" ~at:("title) =", 1));
  Harness.test "a `let` copies a `Plain` lent part" (fun () ->
      expect_fine (counter ^ Fixtures.Ownership.let_of_a_lent_count));
  Harness.test "a `match` on a lent part binds views of it, which cannot be moved" (fun () ->
      expect_one_diagnostic (grid ^ Fixtures.Ownership.match_on_a_grid_cell) "ownership.not_owned");
  Harness.test
    "a lending call keeps its whole receiver lent, so two parts cannot be lent `mut` in one \
     statement" (fun () ->
      expect_one_diagnostic
        (grid ^ Fixtures.Ownership.two_grid_cells_lent_mut_in_one_call)
        "ownership.conflicting_loan");
  Harness.test "a place and a part that it lends `mut` cannot be passed to one call" (fun () ->
      expect_one_diagnostic
        (grid ^ Fixtures.Ownership.grid_and_its_cell_passed_together)
        "ownership.mutated_while_viewed");
  Harness.test "a `Plain` element read by index is a copy, so the receiver is mutated beside it"
    (fun () -> expect_fine (tally ^ Fixtures.Ownership.tally_element_assigned_from_another));
  Harness.test "two indexes of a user-defined collection are viewed in one statement" (fun () ->
      expect_fine (tally ^ Fixtures.Ownership.sum_of_two_tally_indexes));
  Harness.test "a lending call's loan ends with its statement" (fun () ->
      expect_fine (grid ^ Fixtures.Ownership.grid_cell_visited_then_counted));
  Harness.test "a loan started in a `while` condition ends before the loop body" (fun () ->
      expect_fine (counter ^ Fixtures.Ownership.while_condition_reading_a_lent_count));
  Harness.test "two indexes of a user-defined collection cannot be lent `mut` in one statement"
    (fun () ->
      expect_one_diagnostic
        (tally ^ Fixtures.Ownership.two_tally_indexes_lent_mut)
        "ownership.conflicting_loan");
  Harness.test "two `mut` indexes of a list in one call produce a `Disjoint` obligation" (fun () ->
      expect_fine Fixtures.Ownership.two_mut_list_indexes_in_one_call)

let window = "type Window(viewed: view List[Int64])\n\n"

let () =
  Harness.test "a `mut` list argument stores the call's view arguments" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.views_pushed_onto_a_mut_list
        "ownership.mutated_while_viewed");
  Harness.test "the views stored in a `mut` list argument end when the list is dead" (fun () ->
      expect_fine Fixtures.Ownership.data_pushed_after_its_views_die);
  Harness.test "a `mut` argument of a function stores the function's view arguments" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.mut_list_keeping_a_view_argument
        "ownership.mutated_while_viewed");
  Harness.test "a `mut` range argument stores the call's view arguments in its list" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.mut_range_keeping_a_view_argument
        "ownership.mutated_while_viewed");
  Harness.test "a view stored in a place inside a branch is still stored after the branch"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.view_pushed_in_a_branch
        "ownership.mutated_while_viewed");
  Harness.test "a record whose field is assigned a view has the value's views" (fun () ->
      expect_one_diagnostic
        (window ^ Fixtures.Ownership.window_assigned_a_view_of_data)
        "ownership.mutated_while_viewed");
  Harness.test "a `mut` argument cannot store a view of a temporary" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.mut_argument_storing_a_view_of_a_temporary
        "ownership.views_temporary");
  Harness.test "a view of a local cannot be stored in a `mut` parameter" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.view_of_a_local_pushed_onto_a_mut_list
        "ownership.view_escapes");
  Harness.test "a view argument can be stored in a `mut` parameter" (fun () ->
      expect_fine Fixtures.Ownership.view_parameter_pushed_onto_a_mut_list);
  Harness.test "a view of a read-only list parameter cannot be stored in a `mut` parameter"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.list_parameter_pushed_onto_a_mut_list
        "ownership.view_escapes" ~says:"as in `source: view List[Int64]`");
  Harness.test
    "a view of a read-only parameter that is not a view cannot be stored in a `mut` parameter"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.view_of_a_list_parameter_pushed_onto_a_mut_list
        "ownership.view_escapes");
  Harness.test "a `mut self` method cannot store a view of a local in `self`" (fun () ->
      expect_one_diagnostic
        (window ^ Fixtures.Ownership.window_narrowed_to_a_local)
        "ownership.view_escapes");
  Harness.test "a `mut self` method can store a view argument in `self`" (fun () ->
      expect_fine (window ^ Fixtures.Ownership.window_widened_with_a_view));
  Harness.test
    "a `mut self` method cannot store in `self` a view of a read-only parameter that is not a view"
    (fun () ->
      expect_one_diagnostic
        (window ^ Fixtures.Ownership.window_widened_with_a_view_of_a_list)
        "ownership.view_escapes");
  Harness.test "a `mut self` method cannot make `self` self-referential" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.cached_viewing_its_own_items
        "ownership.self_referential");
  Harness.test "the receiver of a `mut self` method stores the method's view arguments" (fun () ->
      expect_one_diagnostic
        (window ^ Fixtures.Ownership.window_widened_then_its_data_pushed)
        "ownership.mutated_while_viewed");
  Harness.test "a call's result views its `mut` arguments" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.first_of_a_mut_list_kept
        "ownership.mutated_while_viewed");
  Harness.test "a function cannot return a view of an `own` parameter" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.view_of_an_own_parameter_returned
        "ownership.view_escapes");
  Harness.test "a function can return a view that it received as an `own` argument" (fun () ->
      expect_fine Fixtures.Ownership.own_view_returned);
  Harness.test "a function can return a local that views its parameter" (fun () ->
      expect_fine Fixtures.Ownership.local_view_of_a_parameter_returned);
  Harness.test "a function can return a record that views its parameter" (fun () ->
      expect_fine (window ^ Fixtures.Ownership.window_of_a_parameter_returned));
  Harness.test "a function cannot return a local that views its local" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.local_view_of_a_local_returned
        "ownership.view_escapes")

let () =
  let take = Fixtures.Ownership.take in
  let expect_moved_twice operator condition =
    let program condition =
      take
      ^ Printf.sprintf
          "fn f(flag: Bool, box: own Box) -> Bool {\n\
          \  let first = %s\n\
          \  first && take(own box)\n\
           }\n"
          condition
    in
    Harness.test (operator ^ " may have evaluated its right operand") (fun () ->
        let moving = Printf.sprintf condition "own box" in
        expect_one_diagnostic (program moving) "ownership.use_after_move")
  in
  expect_moved_twice "`&&`" "flag && take(%s)";
  expect_moved_twice "`||`" "flag || take(%s)";
  expect_moved_twice "`==>`" "flag ==> take(%s)";
  expect_moved_twice "a negated `&&`" "!(flag && take(%s))";
  Harness.test "an operand that is evaluated last sees the moves of the operands before it"
    (fun () ->
      expect_one_diagnostic
        (take ^ Fixtures.Ownership.two_moves_in_an_and)
        "ownership.use_after_move";
      expect_one_diagnostic
        (take ^ Fixtures.Ownership.moves_in_an_or_and_an_and)
        "ownership.use_after_move");
  Harness.test "a move in the right operand is the only move of the place" (fun () ->
      expect_fine (take ^ Fixtures.Ownership.move_in_the_right_operand_of_and);
      expect_fine (take ^ Fixtures.Ownership.move_in_the_right_operand_of_or))

let () =
  Harness.test "the shorthand of with in a lambda captures its name" (fun () ->
      expect_fine Fixtures.Ownership.record_update_shorthand_captured_by_a_lambda);
  Harness.test "a value of with that is not Plain is passed own, as to a construction" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.record_update_moving_a_value_without_own
        "ownership.needs_owned";
      expect_fine Fixtures.Ownership.record_update_shorthand_passed_own);
  Harness.test "a lending call on the left of ==> ends its loan after the implication" (fun () ->
      expect_fine
        "fn f(items: mut List[Int64]) -> Bool {\n\
        \  let holds = items.get(0) is Some(first) ==> first > 0\n\
        \  mut items.push(1)\n\
        \  holds\n\
         }\n";
      expect_fine
        "fn f(items: mut List[Int64]) {\n\
        \  if items.get(0) is Some(first) ==> first > 0 {\n\
        \    mut items.push(1)\n\
        \  }\n\
         }\n";
      expect_fine
        "fn f(items: mut List[Int64]) -> Bool {\n\
        \  (items.get(0) is Some(first) ==> first > 0) && (items.get(0) is Some(second) ==> second \
         < 10)\n\
         }\n";
      expect_fine
        "fn f(flag: Option[Int64], items: mut List[Int64]) -> Bool {\n\
        \  let holds = flag is Some(limit) ==> items.get(0) is Some(first) && first < limit\n\
        \  mut items.push(1)\n\
        \  holds\n\
         }\n");
  Harness.test "a lending call on the left of ==> keeps its loan during the right operand"
    (fun () ->
      expect_one_diagnostic
        "fn f(items: mut List[String]) -> Bool {\n\
        \  items.get(0) is Some(first) ==> {\n\
        \    mut items.push(\"\")\n\
        \    first.length() > 0\n\
        \  }\n\
         }\n"
        "ownership.mutated_while_viewed");
  Harness.test "a viewed local on the left of ==> cannot change while live on the right" (fun () ->
      expect_one_diagnostic
        "fn f(entry: mut Option[String]) -> Bool {\n\
        \  entry is Some(text) ==> {\n\
        \    entry = None\n\
        \    text.length() > 0\n\
        \  }\n\
         }\n"
        "ownership.mutated_while_viewed";
      expect_fine
        "fn f(entry: mut Option[String]) {\n\
        \  if entry is Some(text) ==> text.length() > 0 {\n\
        \    entry = None\n\
        \  }\n\
         }\n")

let () =
  Harness.test "read-only arguments with view parts inside if, match, and blocks pass ownership"
    (fun () ->
      expect_fine
        "fn take_option(value: Option[String]) -> UInt64 {\n\
        \  match value {\n\
        \    Some(text) => text.length()\n\
        \    None => 0\n\
        \  }\n\
         }\n\n\
         fn take_list(items: List[String]) -> UInt64 {\n\
        \  items.length()\n\
         }\n\n\
         fn f(cond: Bool, a: String, b: String, item: Option[String]) -> UInt64 {\n\
        \  let first = take_option(if cond { Some(a) } else { None })\n\
        \  let second = take_option(match item {\n\
        \    Some(text) => Some(text)\n\
        \    None => None\n\
        \  })\n\
        \  let third = take_option({\n\
        \    let alias = a\n\
        \    Some(alias)\n\
        \  })\n\
        \  let fourth = take_list(if cond { [a] } else { [b] })\n\
        \  first + second + third + fourth\n\
         }\n");
  Harness.test "branch-tail temporaries converted to views stay alive for calls and annotated let"
    (fun () ->
      expect_fine
        "fn report(message: String) -> UInt64 {\n\
        \  message.length()\n\
         }\n\n\
         fn f(ok: Bool, comment: String, items: List[Int64]) -> UInt64 {\n\
        \  let a = report(if ok { comment } else { \"${comment}!\" })\n\
        \  let b = report(match ok {\n\
        \    true => comment\n\
        \    false => \"${comment}!\"\n\
        \  })\n\
        \  let c = report({\n\
        \    let n = 1\n\
        \    \"${comment}${n}\"\n\
        \  })\n\
        \  let message: view String = if ok { comment } else { \"${comment}!\" }\n\
        \  let matched: view String = match ok {\n\
        \    true => comment\n\
        \    false => \"${comment}!\"\n\
        \  }\n\
        \  let list_view: view List[Int64] = if ok { items } else { [1, 2, 3] }\n\
        \  a + b + c + message.length() + matched.length() + list_view.length()\n\
         }\n");
  Harness.test "a local declared inside a branch still cannot be viewed outside the branch"
    (fun () ->
      expect_one_diagnostic
        "fn f(ok: Bool, comment: String) -> UInt64 {\n\
        \  let message: view String = if ok {\n\
        \    comment\n\
        \  } else {\n\
        \    let local = \"${comment}!\"\n\
        \    local.trim()\n\
        \  }\n\
        \  message.length()\n\
         }\n"
        "ownership.view_escapes";
      expect_one_diagnostic
        "fn report(message: String) -> UInt64 {\n\
        \  message.length()\n\
         }\n\n\
         fn f(ok: Bool, comment: String) -> UInt64 {\n\
        \  report(if ok {\n\
        \    comment\n\
        \  } else {\n\
        \    let local = \"${comment}!\"\n\
        \    local\n\
        \  })\n\
         }\n"
        "ownership.view_escapes";
      expect_one_diagnostic
        "fn report(message: String) -> UInt64 {\n\
        \  message.length()\n\
         }\n\n\
         fn f(ok: Bool, comment: String) -> UInt64 {\n\
        \  report(if ok {\n\
        \    comment\n\
        \  } else {\n\
        \    let inner = \"${comment}!\".trim()\n\
        \    inner\n\
        \  })\n\
         }\n"
        "ownership.views_temporary";
      expect_one_diagnostic
        "fn f(ok: Bool, comment: view String) -> view String {\n\
        \  if ok { comment } else { \"${comment}!\" }\n\
         }\n"
        "ownership.view_escapes";
      expect_one_diagnostic
        "fn f(ok: Bool, comment: String) -> UInt64 {\n\
        \  var message: view String = if ok { comment } else { \"${comment}!\" }\n\
        \  message.length()\n\
         }\n"
        "ownership.views_temporary");
  Harness.test "list and map literals extend temporary elements in either order for let" (fun () ->
      expect_fine
        "fn f(name: String, other: String) -> UInt64 {\n\
        \  let first = [name, \"${other}!\"]\n\
        \  let second = [\"${other}!\", name]\n\
        \  let first_map = [name: \"${other}!\", \"${name}!\": other]\n\
        \  let second_map = [\"${name}!\": other, name: \"${other}!\"]\n\
        \  first.length() + second.length() + first_map.length() + second_map.length()\n\
         }\n";
      expect_one_diagnostic
        "fn f(name: String, other: String) -> UInt64 {\n\
        \  var held: view String = name\n\
        \  {\n\
        \    let xs = [\"${other}!\", name]\n\
        \    held = xs[0]\n\
        \  }\n\
        \  held.length()\n\
         }\n"
        "ownership.views_temporary");
  Harness.test "let extends temporary receivers and arguments of view-returning calls" (fun () ->
      expect_fine
        "fn make_text(text: String) -> String {\n\
        \  \"  ${text}  \"\n\
         }\n\n\
         fn strip_leading_zeros(text: String) -> view String {\n\
        \  text.trim()\n\
         }\n\n\
         fn make_list() -> List[Int64] {\n\
        \  [1, 2, 3]\n\
         }\n\n\
         fn head(values: List[Int64]) -> view List[Int64] {\n\
        \  values[..2]\n\
         }\n\n\
         fn make_array() -> Array[Int64, 4] {\n\
        \  [1, 2, 3, 4]\n\
         }\n\n\
         fn f(whole: String, fraction: String) -> UInt64 {\n\
        \  let trimmed = make_text(whole).trim()\n\
        \  let part = make_list().split_at(1).first\n\
        \  let stripped = strip_leading_zeros(\"${whole}${fraction}\")\n\
        \  let viewed = head(make_array())\n\
        \  trimmed.length() + part.length() + stripped.length() + viewed.length()\n\
         }\n";
      expect_one_diagnostic
        "fn make_text() -> String {\n\
        \  \"  hi  \".copy()\n\
         }\n\n\
         fn f() -> view String {\n\
        \  let trimmed = make_text().trim()\n\
        \  trimmed\n\
         }\n"
        "ownership.view_escapes";
      expect_one_diagnostic
        "fn make_text() -> String {\n\
        \  \"  hi  \".copy()\n\
         }\n\n\
         fn f() -> UInt64 {\n\
        \  var trimmed = make_text().trim()\n\
        \  trimmed.length()\n\
         }\n"
        "ownership.views_temporary";
      expect_one_diagnostic
        "fn make_text() -> String {\n\
        \  \"  hi  \".copy()\n\
         }\n\n\
         fn f(other: String) -> UInt64 {\n\
        \  var held: view String = other\n\
        \  {\n\
        \    let trimmed = make_text().trim()\n\
        \    held = trimmed\n\
        \  }\n\
        \  held.length()\n\
         }\n"
        "ownership.views_temporary")

let () =
  let scanner =
    "type Scanner(source: String, diagnostics: List[String], position: UInt64)\n\n\
     fn report(scanner: mut Scanner, message: String)\n\
    \  modifies scanner.diagnostics\n\
     {\n\
    \  mut scanner.diagnostics.push(message.copy())\n\
     }\n\n\
     fn report_after(message: String, scanner: mut Scanner)\n\
    \  modifies scanner.diagnostics\n\
     {\n\
    \  mut scanner.diagnostics.push(message.copy())\n\
     }\n\n\
     fn Scanner.record(mut self, message: String)\n\
    \  modifies self.diagnostics\n\
     {\n\
    \  mut self.diagnostics.push(message.copy())\n\
     }\n\n\
     fn Scanner.diagnostics_mut(mut self) lends mut List[String]\n\
    \  modifies self.diagnostics\n\
     {\n\
    \  mut self.diagnostics\n\
     }\n\n\
     fn bump(scanner: mut Scanner)\n\
    \  modifies scanner.position\n\
     {\n\
    \  scanner.position += 1\n\
     }\n\n\
     fn mutate_unframed(scanner: mut Scanner, message: String) {\n\
    \  mut scanner.diagnostics.push(message.copy())\n\
     }\n\n\
     fn read_whole(scanner: Scanner) -> UInt64 {\n\
    \  scanner.source.length() + scanner.diagnostics.length()\n\
     }\n\n\
     fn read_text(text: String) -> UInt64 {\n\
    \  text.length()\n\
     }\n"
  in
  let nested =
    "type Inner(left: String, right: String)\n\
     type Outer(inner: Inner, label: String)\n\n\
     fn edit_left(outer: mut Outer)\n\
    \  modifies outer.inner.left\n\
     {\n\
    \  mut outer.inner.left.push_byte(33)\n\
     }\n\n\
     fn edit_inner(outer: mut Outer)\n\
    \  modifies outer.inner\n\
     {\n\
    \  mut outer.inner.left.push_byte(33)\n\
     }\n\n\
     fn view_inner(inner: Inner) -> view String {\n\
    \  inner.left\n\
     }\n\n\
     fn view_outer(outer: Outer) -> view String {\n\
    \  outer.label\n\
     }\n"
  in
  let triple =
    "type Triple(first: String, second: String, third: String)\n\n\
     fn edit_two(triple: mut Triple)\n\
    \  modifies triple.first, triple.second\n\
     {\n\
    \  mut triple.first.push_byte(33)\n\
    \  mut triple.second.push_byte(33)\n\
     }\n\n\
     fn view_triple(triple: Triple) -> view String {\n\
    \  triple.first\n\
     }\n"
  in
  Harness.test "a view of an unmodified field stays live across a mut call with modifies" (fun () ->
      expect_fine
        (scanner
       ^ "fn check(scanner: mut Scanner) -> UInt64 {\n\
         \  let word = scanner.source.substring(0, to: 3)\n\
         \  report(mut scanner, message: \"bad\")\n\
         \  mut scanner.record(\"worse\")\n\
         \  word.length()\n\
          }\n"));
  Harness.test "an unmodified field or view of it can be passed beside mut with modifies" (fun () ->
      expect_fine
        (scanner
       ^ "fn check(scanner: mut Scanner) -> UInt64 {\n\
         \  let word = scanner.source.substring(0, to: 3)\n\
         \  report(mut scanner, message: scanner.source)\n\
         \  report(mut scanner, message: scanner.source.substring(0, to: 3))\n\
         \  report(mut scanner, message: word)\n\
         \  report_after(scanner.source, mut scanner)\n\
         \  mut scanner.record(scanner.source)\n\
         \  word.length()\n\
          }\n"));
  Harness.test "nested and multiple disjoint fields work across mut calls with modifies" (fun () ->
      expect_fine
        (nested
       ^ "fn check(outer: mut Outer) -> UInt64 {\n\
         \  let right = outer.inner.right.substring(0, to: 2)\n\
         \  edit_left(mut outer)\n\
         \  right.length()\n\
          }\n");
      expect_fine
        (triple
       ^ "fn check(triple: mut Triple) -> UInt64 {\n\
         \  let third = triple.third.substring(0, to: 2)\n\
         \  edit_two(mut triple)\n\
         \  third.length()\n\
          }\n"));
  Harness.test "modifies on elements of a field leaves sibling fields viewable" (fun () ->
      expect_fine
        "type Holder(items: List[Int64], label: String)\n\n\
         fn zero_first(holder: mut Holder)\n\
        \  modifies holder.items[..]\n\
         {\n\
        \  if holder.items.length() > 0 {\n\
        \    holder.items[0] = 0\n\
        \  }\n\
         }\n\n\
         fn check(holder: mut Holder) -> UInt64 {\n\
        \  let label = holder.label.substring(0, to: 1)\n\
        \  zero_first(mut holder)\n\
        \  label.length()\n\
         }\n";
      expect_one_diagnostic
        "type Holder(items: List[Int64], label: String)\n\n\
         fn zero_first(holder: mut Holder)\n\
        \  modifies holder.items[..]\n\
         {\n\
        \  if holder.items.length() > 0 {\n\
        \    holder.items[0] = 0\n\
        \  }\n\
         }\n\n\
         fn check(holder: mut Holder) -> UInt64 {\n\
        \  let part = holder.items[0..1]\n\
        \  zero_first(mut holder)\n\
        \  part.length()\n\
         }\n"
        "ownership.mutated_while_viewed";
      expect_one_diagnostic
        "fn zero_first(items: mut List[Int64])\n\
        \  modifies items[..]\n\
         {\n\
        \  if items.length() > 0 {\n\
        \    items[0] = 0\n\
        \  }\n\
         }\n\n\
         fn check(items: mut List[Int64]) -> UInt64 {\n\
        \  let part = items[0..1]\n\
        \  zero_first(mut items)\n\
        \  part.length()\n\
         }\n"
        "ownership.mutated_while_viewed");
  Harness.test "a view of a modified field conflicts with a mut call" (fun () ->
      expect_one_diagnostic
        (scanner
       ^ "fn check(scanner: mut Scanner) -> UInt64 {\n\
         \  let part = scanner.diagnostics[0..1]\n\
         \  report(mut scanner, message: \"bad\")\n\
         \  part.length()\n\
          }\n")
        "ownership.mutated_while_viewed";
      expect_one_diagnostic
        (scanner
       ^ "fn check(scanner: mut Scanner) {\n\
         \  report(mut scanner, message: scanner.diagnostics[0])\n\
          }\n")
        "ownership.conflicting_loan";
      expect_one_diagnostic
        (nested
       ^ "fn check(outer: mut Outer) -> UInt64 {\n\
         \  let left = outer.inner.left.substring(0, to: 1)\n\
         \  edit_inner(mut outer)\n\
         \  left.length()\n\
          }\n")
        "ownership.mutated_while_viewed";
      expect_one_diagnostic
        (nested
       ^ "fn check(outer: mut Outer) -> UInt64 {\n\
         \  let viewed = view_inner(outer.inner)\n\
         \  edit_left(mut outer)\n\
         \  viewed.length()\n\
          }\n")
        "ownership.mutated_while_viewed";
      expect_one_diagnostic
        (nested
       ^ "fn check(outer: mut Outer) -> UInt64 {\n\
         \  let viewed = view_outer(outer)\n\
         \  edit_left(mut outer)\n\
         \  viewed.length()\n\
          }\n")
        "ownership.mutated_while_viewed";
      expect_one_diagnostic
        (triple
       ^ "fn check(triple: mut Triple) -> UInt64 {\n\
         \  let viewed = view_triple(triple)\n\
         \  edit_two(mut triple)\n\
         \  viewed.length()\n\
          }\n")
        "ownership.mutated_while_viewed");
  Harness.test "a mut call without modifies still conflicts with sibling field views" (fun () ->
      expect_one_diagnostic
        (scanner
       ^ "fn check(scanner: mut Scanner) -> UInt64 {\n\
         \  let word = scanner.source.substring(0, to: 3)\n\
         \  mutate_unframed(mut scanner, message: \"bad\")\n\
         \  word.length()\n\
          }\n")
        "ownership.mutated_while_viewed");
  Harness.test "moving out of an unmodified field still prevents passing mut with modifies"
    (fun () ->
      expect_one_diagnostic
        (scanner
       ^ "fn check(scanner: mut Scanner) {\n\
         \  let saved = own scanner.source\n\
         \  report(mut scanner, message: \"bad\")\n\
         \  scanner.source = own saved\n\
          }\n")
        "ownership.use_after_move");
  Harness.test "sibling mut arguments still conflict when a callee may read the whole parameter"
    (fun () ->
      expect_one_diagnostic
        (scanner
       ^ "fn clash_field(scanner: mut Scanner, text: mut String)\n\
         \  modifies scanner.diagnostics\n\
          {\n\
         \  mut scanner.diagnostics.push(\"bad\".copy())\n\
         \  mut text.push_byte(33)\n\
          }\n\n\
          fn check(scanner: mut Scanner) {\n\
         \  clash_field(mut scanner, text: mut scanner.source)\n\
          }\n")
        "ownership.conflicting_loan";
      expect_one_diagnostic
        (scanner
       ^ "fn clash_both(first: mut Scanner, second: mut Scanner)\n\
         \  modifies first.diagnostics, second.source\n\
          {\n\
         \  mut first.diagnostics.push(\"bad\".copy())\n\
         \  mut second.source.push_byte(33)\n\
          }\n\n\
          fn check(scanner: mut Scanner) {\n\
         \  clash_both(mut scanner, second: mut scanner)\n\
          }\n")
        "ownership.conflicting_loan");
  Harness.test
    "concurrent branches allow reading unmodified fields alongside modifies and reject races"
    (fun () ->
      expect_fine
        (scanner
       ^ "fn check(scanner: mut Scanner) -> UInt64\n\
         \  uses Tasks\n\
          {\n\
         \  let word = scanner.source.substring(0, to: 3)\n\
         \  concurrent {\n\
         \    report(mut scanner, message: \"bad\")\n\
         \    let a = read_text(scanner.source)\n\
         \    let b = word.length()\n\
         \  }\n\
         \  a + b\n\
          }\n");
      expect_one_diagnostic
        (scanner
       ^ "fn check(scanner: mut Scanner)\n\
         \  uses Tasks\n\
          {\n\
         \  concurrent {\n\
         \    report(mut scanner, message: \"bad\")\n\
         \    mut scanner.source.push_byte(33)\n\
         \  }\n\
          }\n")
        "ownership.data_race";
      Support.expect_codes ~check
        (scanner
       ^ "fn check(scanner: mut Scanner)\n\
         \  uses Tasks\n\
          {\n\
         \  concurrent {\n\
         \    report(mut scanner, message: \"bad\")\n\
         \    bump(mut scanner)\n\
         \  }\n\
          }\n")
        [ "ownership.data_race"; "ownership.data_race" ];
      expect_one_diagnostic
        (scanner
       ^ "fn check(scanner: mut Scanner) -> UInt64\n\
         \  uses Tasks\n\
          {\n\
         \  concurrent {\n\
         \    report(mut scanner, message: \"bad\")\n\
         \    let n = scanner.diagnostics.length()\n\
         \  }\n\
         \  n\n\
          }\n")
        "ownership.data_race";
      expect_one_diagnostic
        (scanner
       ^ "fn check(scanner: mut Scanner) -> UInt64\n\
         \  uses Tasks\n\
          {\n\
         \  concurrent {\n\
         \    report(mut scanner, message: \"bad\")\n\
         \    let n = read_whole(scanner)\n\
         \  }\n\
         \  n\n\
          }\n")
        "ownership.data_race");
  Harness.test "lends mut with modifies allows reading unmodified fields and blocks conflicts"
    (fun () ->
      expect_fine
        (scanner
       ^ "fn check(scanner: mut Scanner) -> UInt64 {\n\
         \  let word = scanner.source.substring(0, to: 3)\n\
         \  mut scanner.diagnostics_mut().push(scanner.source.copy())\n\
         \  word.length()\n\
          }\n");
      expect_one_diagnostic
        (scanner
       ^ "fn check(scanner: mut Scanner) {\n\
         \  mut scanner.diagnostics_mut().push(scanner.diagnostics[0].copy())\n\
          }\n")
        "ownership.conflicting_loan";
      expect_one_diagnostic
        (scanner
       ^ "fn check(scanner: mut Scanner) -> UInt64 {\n\
         \  let part = scanner.diagnostics[0..1]\n\
         \  mut scanner.diagnostics_mut().push(\"bad\".copy())\n\
         \  part.length()\n\
          }\n")
        "ownership.mutated_while_viewed";
      expect_one_diagnostic
        (scanner
       ^ "fn mutate_source(text: mut String) -> String {\n\
         \  mut text.push_byte(33)\n\
         \  text.copy()\n\
          }\n\n\
          fn check(scanner: mut Scanner) {\n\
         \  mut scanner.diagnostics_mut().push(mutate_source(mut scanner.source))\n\
          }\n")
        "ownership.mutated_while_viewed");
  Harness.test "a view returned by a mut call with modifies still borrows the whole argument"
    (fun () ->
      expect_one_diagnostic
        (scanner
       ^ "fn peek_and_log(scanner: mut Scanner) -> view String\n\
         \  modifies scanner.diagnostics\n\
          {\n\
         \  mut scanner.diagnostics.push(\"peek\".copy())\n\
         \  scanner.source.substring(0, to: 1)\n\
          }\n\n\
          fn check(scanner: mut Scanner) -> UInt64 {\n\
         \  let first = peek_and_log(mut scanner)\n\
         \  let second = peek_and_log(mut scanner)\n\
         \  first.length() + second.length()\n\
          }\n")
        "ownership.mutated_while_viewed");
  Harness.test "modifies refines view storage checks on mut arguments" (fun () ->
      expect_fine
        "type ViewScanner(source: view String, diagnostics: List[String])\n\n\
         fn report(scanner: mut ViewScanner, message: view String)\n\
        \  modifies scanner.diagnostics\n\
         {\n\
        \  mut scanner.diagnostics.push(message.copy())\n\
         }\n\n\
         fn check(scanner: mut ViewScanner) {\n\
        \  let local_message = \"bad\".copy()\n\
        \  report(mut scanner, message: local_message)\n\
         }\n";
      expect_one_diagnostic
        "type Cached(source: String, notes: List[view String])\n\n\
         fn record(cached: mut Cached, note: view String)\n\
        \  modifies cached.notes\n\
         {\n\
        \  mut cached.notes.push(note)\n\
         }\n\n\
         fn check(cached: mut Cached) {\n\
        \  let word = cached.source.substring(0, to: 3)\n\
        \  record(mut cached, note: word)\n\
         }\n"
        "ownership.self_referential");
  Harness.test "a caller treats a foreign opaque type as modified as a whole" (fun () ->
      let lib =
        ( "lib.secret",
          "public opaque type Secret(source: String, diagnostics: List[String])\n\
           public type Wrapper(secret: Secret, title: String)\n\n\
           public fn Secret.report(mut self, message: String)\n\
          \  modifies self.diagnostics\n\
           {\n\
          \  mut self.diagnostics.push(message.copy())\n\
           }\n\n\
           public fn touch_nested(wrapper: mut Wrapper, message: String)\n\
          \  modifies wrapper.secret.diagnostics\n\
           {\n\
          \  mut wrapper.secret.report(message)\n\
           }\n\n\
           public fn touch_field(wrapper: mut Wrapper, message: String)\n\
          \  modifies wrapper.secret\n\
           {\n\
          \  mut wrapper.secret.report(message)\n\
           }\n" )
      in
      expect_one_diagnostic
        ~setup:(Support.setup ~dependencies:[ ("app", "lib") ])
        ~others:[ lib ]
        "use lib.secret\n\n\
         public fn check(wrapper: mut secret.Wrapper) -> UInt64 {\n\
        \  let title = wrapper.title.substring(0, to: 2)\n\
        \  secret.touch_nested(mut wrapper, message: \"bad\")\n\
        \  title.length()\n\
         }\n"
        "ownership.mutated_while_viewed";
      Support.expect_codes ~check
        ~setup:(Support.setup ~dependencies:[ ("app", "lib") ])
        ~others:[ lib ]
        "use lib.secret\n\n\
         public fn check(wrapper: mut secret.Wrapper) -> UInt64 {\n\
        \  let title = wrapper.title.substring(0, to: 2)\n\
        \  secret.touch_field(mut wrapper, message: \"bad\")\n\
        \  title.length()\n\
         }\n"
        [])

let () =
  Harness.test "function type modifies checks ranges, indirect calls, and lambdas" (fun () ->
      expect_fine
        "type State(a: Int64, b: Int64)\n\n\
         fn run_on_slice(items: mut List[Int64], f: (fn(items: mut List[Int64]) modifies \
         items[..])) {\n\
        \  if items.length() > 1 {\n\
        \    f(mut items[1..])\n\
        \  }\n\
         }\n\n\
         fn outer(s: mut State, cb: (fn(s: mut State) modifies s.a))\n\
        \  modifies s.a\n\
         {\n\
        \  cb(mut s)\n\
         }\n\n\
         fn use_lambdas(items: mut List[Int64], s: mut State) {\n\
        \  run_on_slice(mut items, fn(slice) {\n\
        \    if slice.length() > 0 {\n\
        \      slice[0] = 1\n\
        \    }\n\
        \  })\n\
        \  outer(mut s, fn(state) { state.a += 1 })\n\
        \  outer(mut s, fn(_) {})\n\
        \  let step: (fn(state: mut State) modifies state.a) = fn(state) { state.a += 1 }\n\
        \  step(mut s)\n\
         }\n";
      expect_one_diagnostic
        "fn run_on_slice(items: mut List[Int64], f: fn(mut List[Int64])) {\n\
        \  if items.length() > 1 {\n\
        \    f(mut items[1..])\n\
        \  }\n\
         }\n"
        "ownership.resized_range";
      expect_one_diagnostic
        "type State(a: Int64, b: Int64)\n\n\
         fn outer(s: mut State, cb: (fn(s: mut State) modifies s.b))\n\
        \  modifies s.a\n\
         {\n\
        \  s.a += 1\n\
        \  cb(mut s)\n\
         }\n"
        "ownership.undeclared_change";
      expect_one_diagnostic
        "type State(a: Int64, b: Int64)\n\n\
         fn take_a(s: mut State, f: (fn(s: mut State) modifies s.a)) {\n\
        \  f(mut s)\n\
         }\n\n\
         fn caller(s: mut State) {\n\
        \  take_a(mut s, fn(state) { state.b += 1 })\n\
         }\n"
        "ownership.undeclared_change";
      expect_one_diagnostic
        "fn run_on_slice(items: mut List[Int64], f: (fn(items: mut List[Int64]) modifies \
         items[..])) {\n\
        \  if items.length() > 1 {\n\
        \    f(mut items[1..])\n\
        \  }\n\
         }\n\n\
         fn caller(items: mut List[Int64]) {\n\
        \  run_on_slice(mut items, fn(slice) { mut slice.push(1) })\n\
         }\n"
        "ownership.undeclared_change";
      expect_one_diagnostic
        "type State(a: Int64, b: Int64)\n\n\
         fn caller(s: mut State) {\n\
        \  let bad: (fn(state: mut State) modifies state.a) = fn(state) { state.b += 1 }\n\
        \  bad(mut s)\n\
         }\n"
        "ownership.undeclared_change")

let () =
  Harness.test "a lambda cannot modify a variable that another argument of its call uses" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.lambda_modifying_a_variable_another_argument_uses
        "ownership.conflicting_loan");
  Harness.test "a variable that a lambda modifies is usable after the call" (fun () ->
      expect_fine Fixtures.Ownership.lambda_modifying_a_variable_read_after_the_call);
  Harness.test "a branch cannot read a variable that another branch modifies through a lambda"
    (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.branch_reading_a_variable_another_branch_modifies_through_a_lambda
        "ownership.data_race");
  Harness.test "two branches cannot call a function that may modify its captures" (fun () ->
      Support.expect_codes ~check
        Fixtures.Ownership.capture_modifying_function_called_in_two_branches
        [ "ownership.data_race"; "ownership.data_race" ]);
  Harness.test "a concurrent for cannot call a function that may modify its captures" (fun () ->
      expect_one_diagnostic ~says:"whose type says that it may modify its captures"
        Fixtures.Ownership.capture_modifying_function_called_in_a_concurrent_for
        "ownership.data_race");
  Harness.test "a function that may modify its captures is called and passed on in sequence"
    (fun () -> expect_fine Fixtures.Ownership.capture_modifying_function_used_in_sequence);
  Harness.test "a method's modifies clause covers what its lambdas modify" (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.lambda_modifying_a_part_of_self_its_method_does_not_list
        "ownership.undeclared_change");
  Harness.test "a lambda reinitializes a variable that it modifies before it returns" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.lambda_moving_out_of_a_variable_it_modifies
        "ownership.not_reinitialized";
      expect_fine Fixtures.Ownership.lambda_reinitializing_a_variable_it_moves_out_of);
  Harness.test "two branches cannot pass a widened function that may modify its captures" (fun () ->
      Support.expect_codes ~check
        Fixtures.Ownership.widened_capture_modifying_function_passed_in_two_branches
        [ "ownership.data_race"; "ownership.data_race" ]);
  Harness.test "a call takes a function that may modify its captures through two arguments"
    (fun () ->
      expect_fine Fixtures.Ownership.capture_modifying_function_passed_twice_to_one_call;
      expect_fine Fixtures.Ownership.capture_modifying_function_passed_beside_a_lambda_that_calls_it);
  Harness.test "two branches cannot call two functions that may modify their captures" (fun () ->
      Support.expect_codes ~check
        Fixtures.Ownership.two_capture_modifying_functions_called_in_two_branches
        [ "ownership.data_race"; "ownership.data_race" ]);
  Harness.test "two lambdas of one call modify the same variable" (fun () ->
      expect_fine Fixtures.Ownership.lambdas_modifying_one_variable_in_one_call);
  Harness.test "a lambda cannot read a variable that another lambda of the call modifies" (fun () ->
      expect_one_diagnostic ~says:"is modified by a lambda passed to"
        Fixtures.Ownership.lambda_reading_a_variable_another_lambda_modifies
        "ownership.conflicting_loan");
  Harness.test "a lambda cannot modify a variable that its other captures view" (fun () ->
      expect_one_diagnostic ~says:"is modified by a lambda passed to"
        Fixtures.Ownership.lambda_modifying_a_variable_that_a_captured_view_views
        "ownership.conflicting_loan";
      expect_one_diagnostic ~says:"is modified by a lambda passed to"
        Fixtures.Ownership.lambda_modifying_a_variable_that_a_captured_lambda_reads
        "ownership.conflicting_loan")

let () =
  Harness.test "a `mut` loop variable cannot be assigned while a view of it is live" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.mut_loop_variable_assigned_while_a_view_of_it_is_live
        "ownership.mutated_while_viewed");
  Harness.test "a `match mut` binding cannot be assigned while a view of it is live" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.match_mut_binding_assigned_while_a_view_of_it_is_live
        "ownership.mutated_while_viewed");
  Harness.test "a list cannot be iterated `mut` while a view of it is live" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.list_looped_over_mut_while_a_view_of_it_is_live
        "ownership.mutated_while_viewed");
  Harness.test "a range cannot be iterated `mut` inside a `mut` loop over the same range" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.range_looped_over_mut_inside_a_mut_loop_over_it
        "ownership.conflicting_loan");
  Harness.test "a `mut` loop variable cannot store a view of a read-only parameter" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.mut_loop_variable_storing_a_view_of_a_parameter
        "ownership.view_escapes");
  Harness.test "a `mut` loop variable cannot be passed `mut` beside a view of itself" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.view_of_a_mut_loop_variable_passed_beside_it
        "ownership.conflicting_loan");
  Harness.test "a `match mut` scrutinee cannot be passed beside its binding passed `mut`" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.match_mut_scrutinee_passed_beside_its_binding
        "ownership.conflicting_loan");
  Harness.test
    "a field of a `match mut` binding of a `mut` parameter cannot store a view of a local"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.match_mut_binding_field_storing_a_view_of_a_local
        "ownership.view_escapes");
  Harness.test "the scrutinee of an `is mut` cannot be read while its binding is live" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.scrutinee_read_while_its_is_mut_binding_is_live
        "ownership.conflicting_loan");
  Harness.test "a `concurrent` branch cannot read a place that another branch binds `is mut`"
    (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.concurrent_branch_reading_a_scrutinee_that_another_branch_binds_mut
        "ownership.data_race");
  Harness.test "a `concurrent` branch cannot read a list that another branch iterates `mut`"
    (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.concurrent_branch_reading_a_list_that_another_branch_loops_over_mut
        "ownership.data_race");
  Harness.test "the iterations of a `concurrent for` cannot iterate a shared list `mut`" (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.concurrent_for_iterations_looping_mut_over_a_shared_list
        "ownership.data_race");
  Harness.test "two `concurrent` branches cannot both write through `match mut` bindings of a place"
    (fun () ->
      Support.expect_codes ~check
        Fixtures.Ownership.concurrent_branches_writing_through_match_mut_bindings_of_one_place
        [ "ownership.data_race"; "ownership.data_race" ]);
  Harness.test "an `is mut` binding cannot store a view of a local that is dropped first" (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.is_mut_binding_storing_a_view_of_a_shorter_lived_local
        "ownership.view_escapes");
  Harness.test "a lent part cannot be assigned a view of a temporary" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.lent_part_assigned_a_view_of_a_temporary
        "ownership.views_temporary");
  Harness.test "a `mut` loop variable cannot be assigned a view of a temporary" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.mut_loop_variable_assigned_a_view_of_a_temporary
        "ownership.views_temporary");
  Harness.test "an `is mut` binding cannot be assigned a view of a temporary" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.is_mut_binding_assigned_a_view_of_a_temporary
        "ownership.views_temporary");
  Harness.test "a part lent from a `mut` parameter cannot store a view of a local" (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.lent_part_of_a_mut_parameter_storing_a_view_of_a_local
        "ownership.view_escapes");
  Harness.test "an element lent by `core.IndexMut` cannot store a view of a local" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.index_mut_output_storing_a_view_of_a_local
        "ownership.view_escapes");
  Harness.test "a part lent from a `mut` parameter cannot store a capturing lambda" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.lent_part_storing_a_capturing_lambda
        "ownership.view_escapes");
  Harness.test "a `match mut` binding of a `mut` parameter cannot store a view of a local"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.match_mut_binding_storing_a_view_of_a_local
        "ownership.view_escapes");
  Harness.test "a range bound by `match mut` cannot be passed to a call that changes its length"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.range_bound_by_match_mut_passed_to_a_resizing_call
        "ownership.resized_range");
  Harness.test "a range lent by a lending method cannot reach a call that changes its length"
    (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.range_lent_by_a_lending_method_passed_to_a_resizing_call
        "ownership.resized_range");
  Harness.test "a field of a `mut` loop variable cannot store a view of a local" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.mut_loop_variable_field_storing_a_view_of_a_local
        "ownership.view_escapes");
  Harness.test "a place stored through a lent part cannot be assigned while the lender is live"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.place_viewed_through_a_lent_part_assigned
        "ownership.mutated_while_viewed")

let () =
  Harness.test "a lambda given to `update_each` cannot store a view of its local in the element"
    (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.lambda_storing_a_view_of_its_local_in_an_update_each_element
        "ownership.view_escapes");
  Harness.test "a lambda cannot return a view of its local" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.lambda_returning_a_view_of_its_local
        "ownership.view_escapes");
  Harness.test "a lambda cannot return a view of its temporary" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.lambda_returning_a_view_of_its_temporary
        "ownership.view_escapes");
  Harness.test "a lambda cannot store a view of its read-only parameter in its `mut` parameter"
    (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.lambda_storing_a_view_of_its_parameter_in_its_mut_parameter
        "ownership.view_escapes");
  Harness.test "a lambda cannot store a view of its local in its `mut` parameter" (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.lambda_storing_a_view_of_its_local_in_its_mut_parameter
        "ownership.view_escapes")

let () =
  Harness.test "a function cannot return the result of a local lambda that views its local"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.result_of_a_lambda_viewing_a_local_returned
        "ownership.view_escapes");
  Harness.test "the result of calling a capturing lambda cannot outlive the capture" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.result_of_a_capturing_lambda_kept_past_its_capture
        "ownership.view_escapes");
  Harness.test
    "a lambda that another lambda returns cannot run in a branch beside an assignment of its \
     capture" (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.lambda_returned_by_a_lambda_called_beside_an_assignment_of_its_capture
        "ownership.data_race");
  Harness.test "a capturing lambda cannot store its capture in a `mut` argument that outlives it"
    (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.capturing_lambda_storing_its_capture_in_a_mut_argument
        "ownership.view_escapes");
  Harness.test
    "a function that may modify its captures cannot be called while a view of its result is live"
    (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.modifying_function_called_again_while_its_result_is_viewed
        "ownership.mutated_while_viewed");
  Harness.test
    "a function that may modify its captures cannot be called while another one's result is viewed"
    (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.modifying_function_called_while_another_ones_result_is_viewed
        "ownership.mutated_while_viewed");
  Harness.test "a call's result views the variables that its lambda argument modifies" (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.result_viewing_a_variable_that_a_lambda_argument_modifies
        "ownership.mutated_while_viewed")

let () =
  Harness.test "a generic function cannot return its callback's result on a temporary" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.generic_result_of_a_callback_on_a_temporary_returned
        "ownership.view_escapes");
  Harness.test "a generic function cannot return a list of its callback's results on a temporary"
    (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.generic_list_of_callback_results_on_a_temporary_returned
        "ownership.view_escapes");
  Harness.test "a generic function cannot return an element of a cursor that it owns" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.generic_element_of_an_owned_cursor_returned
        "ownership.view_escapes");
  Harness.test "a generic function cannot return its callback's result on its local" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.generic_result_of_a_callback_on_a_local_returned
        "ownership.view_escapes");
  Harness.test "a generic function cannot return an associated type of its local" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.associated_type_of_a_generic_local_returned
        "ownership.view_escapes");
  Harness.test "a generic function cannot store an element of a cursor that it owns" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.generic_element_of_an_owned_cursor_stored
        "ownership.view_escapes");
  Harness.test "a generic function cannot store a value that captures its local" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.generic_value_capturing_a_local_stored
        "ownership.view_escapes");
  Harness.test "a `concurrent for` over a generic cursor requires elements that are not views"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.concurrent_for_over_a_generic_cursor
        "ownership.task_outlives_view")

let () =
  Harness.test "a read-only list of views is returned only as a copy" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.read_only_list_of_views_returned
        "ownership.needs_owned");
  Harness.test "a read-only record that holds a view is returned only as a copy" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.read_only_record_holding_a_view_returned
        "ownership.needs_owned");
  Harness.test "a lambda returns a captured list of views only as a copy" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.captured_list_of_views_returned_by_a_lambda
        "ownership.needs_owned");
  Harness.test "a `var` cannot view a temporary list of views" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.temporary_list_of_views_viewed_by_a_var
        "ownership.views_temporary");
  Harness.test "a function cannot return a view of a temporary list of views" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.view_of_a_temporary_list_of_views_returned
        "ownership.view_escapes")

let () =
  Harness.test "a list of views filled by `append_items` cannot outlive the list it views"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.owned_strings_appended_as_views_outliving_them
        "ownership.view_escapes");
  Harness.test "a `mut` argument views an owned list given for a read-only list of views" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.owned_strings_kept_as_views_by_a_read_only_parameter
        "ownership.mutated_while_viewed");
  Harness.test "a `mut` argument views an owned list given for a generic read-only list" (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.owned_strings_kept_as_views_by_a_generic_read_only_parameter
        "ownership.mutated_while_viewed")

let () =
  Harness.test "an element that a cursor yields as a view cannot outlive the cursor" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.cursor_element_kept_past_the_cursor
        "ownership.view_escapes");
  Harness.test "an element that a temporary cursor yields as a view cannot outlive the loop"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.temporary_cursor_element_kept_past_the_loop
        "ownership.views_temporary");
  Harness.test "a cursor cannot advance while a view of an element it yielded is live" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.cursor_advanced_while_its_element_is_viewed
        "ownership.mutated_while_viewed")

let () =
  Harness.test "a lending method cannot lend an element of its owned local" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.lending_method_lending_an_element_of_its_local
        "ownership.view_escapes");
  Harness.test "a lending method cannot lend an element of another parameter" (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.lending_method_lending_an_element_of_another_parameter
        "ownership.lends_other_parameter");
  Harness.test "a lending method cannot lend its whole owned local" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.lending_method_lending_its_whole_local
        "ownership.view_escapes")

let () =
  Harness.test "a `concurrent for` body cannot read the cursor that the loop advances" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.concurrent_for_body_reading_its_cursor
        "ownership.data_race");
  Harness.test "a `concurrent for` body cannot iterate a list of the cursor that the loop advances"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.concurrent_for_body_iterating_its_cursors_list
        "ownership.data_race")

let () =
  Harness.test "a place that a temporary implementation views cannot be assigned in its body"
    (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.place_viewed_by_a_temporary_implementation_assigned_in_its_provide_body
        "ownership.mutated_while_viewed");
  Harness.test "a temporary implementation cannot view a place provided `mut` beside it" (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.temporary_implementation_viewing_a_place_provided_mut_beside_it
        "ownership.conflicting_loan");
  Harness.test "an implementation cannot view a place provided `mut` beside it" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.implementation_viewing_a_place_provided_mut_beside_it
        "ownership.conflicting_loan");
  Harness.test "a capability method cannot return a view that its implementation holds" (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.capability_method_returning_a_view_its_implementation_holds
        "ownership.view_crosses_capability");
  Harness.test
    "a capability method cannot store a view of its implementation's owned field in an argument"
    (fun () ->
      expect_one_diagnostic
        Fixtures.Ownership.capability_method_storing_a_view_of_its_implementations_owned_field
        "ownership.view_escapes")

let () =
  Harness.test "a field moved out in the condition of an `is mut` is reinitialized on every path"
    (fun () ->
      expect_one_diagnostic Fixtures.Ownership.field_moved_in_an_is_mut_condition_left_moved
        "ownership.not_reinitialized");
  Harness.test "a field moved out in a `match mut` guard is reinitialized on every path" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.field_moved_in_a_match_mut_guard_left_moved
        "ownership.not_reinitialized")

let () =
  Harness.test "a local cannot store a view of its own field" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.local_storing_a_view_of_its_own_field
        "ownership.self_referential");
  Harness.test "a local cannot be passed `mut` beside a view of its own field to store" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.local_passed_mut_with_a_view_of_its_own_field
        "ownership.self_referential");
  Harness.test "a `mut` loop variable cannot store a view of its own field" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.mut_loop_variable_storing_a_view_of_its_own_field
        "ownership.self_referential")

let () =
  Harness.test "a field default cannot be a view of a temporary" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.field_default_viewing_a_temporary
        "ownership.view_escapes");
  Harness.test "a parameter default cannot be a view of a temporary" (fun () ->
      expect_one_diagnostic Fixtures.Ownership.parameter_default_viewing_a_temporary
        "ownership.view_escapes")

let () =
  Harness.test "a `let` binds a range of a field of a temporary as a view" (fun () ->
      expect_fine Fixtures.Ownership.range_of_a_field_of_a_temporary_bound_by_let);
  Harness.test "a fieldless variant of a header is a view where a view is expected" (fun () ->
      expect_fine Fixtures.Ownership.fieldless_variant_of_a_header_returned_as_a_view)
