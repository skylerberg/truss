let check packages =
  Database.For_testing.list_diagnostics [ Resolve; Interface ] (Support.make_database packages)

let expect_one_diagnostic = Support.expect_one_diagnostic ~check
let expect_no_diagnostics = Support.expect_no_diagnostics ~check
let expect_codes = Support.expect_codes ~check
let app name : Path.t = Top { module_ = Support.parse_module "app.main"; name }
let make_interface packages = Database.make_interface_lookups (Support.make_database packages)
let make_standard_path = Path.make_standard_path
let int64 = Types.make_builtin Int64

let () =
  Harness.test "a constant of type UInt64 is a type argument in a signature" (fun () ->
      expect_no_diagnostics [ ("app.main", Fixtures.Interface.array_sized_by_a_uint64_constant) ]);
  Harness.test "a constant of another type is not a type argument in a signature" (fun () ->
      expect_one_diagnostic Fixtures.Interface.array_sized_by_an_int64_constant "types.mismatch"
        ~says:"`size` in a type argument must be a constant of type `UInt64`.");
  Harness.test "a function's signature is elaborated" (fun () ->
      let packages =
        Support.setup
          [
            ("app.main", "fn count(items: List[Int64], limit: own Int64 = 3) -> UInt64 { todo }\n");
          ]
      in
      match
        Interface.Definition.find_declared_signature (make_interface packages) (app "count")
      with
      | Some { parameters = [ items; limit ]; output = Returns output; _ } ->
          if Types.show items.type_ <> "List[Int64]" then
            Harness.fail "items: %s" (Types.show items.type_);
          if limit.mode <> Own || not limit.has_default then Harness.fail "limit";
          if not (Types.is_builtin UInt64 output) then Harness.fail "output %s" (Types.show output)
      | _ -> Harness.fail "no signature");
  Harness.test "a method's receiver has its type's generic parameters" (fun () ->
      let packages = Support.setup [ ("app.main", Fixtures.Interface.method_head_with_generics) ] in
      let path : Path.t = Method { owner = app "Box"; name = "get" } in
      match Interface.Definition.find_declared_signature (make_interface packages) path with
      | Some { receiver = Some (Read, self); _ } ->
          if Types.show self <> "Box[Value]" then Harness.fail "self: %s" (Types.show self)
      | _ -> Harness.fail "no receiver");
  Harness.test "a type with the wrong number of arguments is an error" (fun () ->
      expect_one_diagnostic "fn f(value: Option[Int64, Int64]) {}\n" "types.arity");
  Harness.test "a parameter whose bound is an error is an error, not an unbounded parameter"
    (fun () ->
      expect_one_diagnostic
        "use standard.core\n\n\
         fn sum[Item: core.Add](left: Item, right: Item) -> Item.Output {\n\
        \  todo\n\
         }\n"
        "types.arity");
  Harness.test "a trait in a type position is an error" (fun () ->
      expect_one_diagnostic "fn f(value: Equal) {}\n" "types.not_a_type");
  Harness.test "a type argument must meet the type's bounds" (fun () ->
      expect_one_diagnostic Fixtures.Interface.sorted_of_an_unordered_point
        "types.unsatisfied_bound");
  Harness.test "a generic parameter's bound meets a bound the type needs" (fun () ->
      expect_no_diagnostics [ ("app.main", Fixtures.Interface.sorted_of_an_ordered_item) ]);
  Harness.test "a public signature cannot mention a private type" (fun () ->
      expect_one_diagnostic Fixtures.Interface.public_function_taking_a_private_type
        "types.private_in_public");
  Harness.test "a method must be in its type's package" (fun () ->
      expect_one_diagnostic "fn Int64.double(self) -> Int64 { todo }\n"
        "types.method_outside_package");
  Harness.test "main must have its fixed signature" (fun () ->
      expect_one_diagnostic ~file:"app" "fn main() -> ExitCode { todo }\n" "types.main_signature");
  Harness.test "main with its fixed signature is accepted" (fun () ->
      expect_no_diagnostics [ ("app", Fixtures.Interface.main_with_arguments_and_exit_code) ]);
  Harness.test "a parameter of any mode may be a `List` or a `String`" (fun () ->
      expect_no_diagnostics
        [
          ( "app.main",
            "fn f(items: mut List[Int64], name: own String, visit: fn(own String)) {}\n\n\
             fn total(items: List[Int64], name: String, visit: fn(List[Int64])) {}\n\n\
             trait Summed {\n\
            \  fn total(self, items: List[Int64]) -> Int64\n\
             }\n" );
        ]);
  Harness.test
    "`view` applies to a `String` and to a `List`, in a field, a type argument, and a result"
    (fun () ->
      expect_no_diagnostics
        [
          ( "app.main",
            "type Reader(bytes: view List[UInt8], name: view String)\n\n\
             fn words(text: String) -> List[view String] { todo }\n\n\
             fn first(text: String) -> view String { todo }\n" );
        ]);
  Harness.test "`view` of a `Plain` type that holds no array is the type itself" (fun () ->
      expect_no_diagnostics
        [
          ( "app.main",
            "type Holder(count: view Int64)\nfn f(holder: Holder) -> Int64 { holder.count }\n" );
        ]);
  Harness.test "an impl's method restates its trait's `Self` parameter as a `List`" (fun () ->
      expect_no_diagnostics [ ("app.main", Fixtures.Interface.merged_impl_for_a_list) ]);
  Harness.test "a main outside the root module may have any signature" (fun () ->
      expect_no_diagnostics [ ("app.menu", "fn main() -> ExitCode { todo }\n") ]);
  Harness.test "a default may build a record from constants" (fun () ->
      expect_no_diagnostics [ ("app.main", Fixtures.Interface.record_default_argument) ]);
  Harness.test "an associated type no bound declares is an error" (fun () ->
      expect_one_diagnostic
        "use standard.core\n\nfn f[Items: core.Iterable](items: Items) -> Items.Key { todo }\n"
        "types.unknown_associated_type");
  Harness.test "an associated type of a bound is a projection" (fun () ->
      let packages =
        Support.setup
          [
            ( "app.main",
              "use standard.core\n\n\
               fn first[Items: core.Iterable](items: Items) -> Option[Items.Element] { todo }\n" );
          ]
      in
      match
        Interface.Definition.find_declared_signature (make_interface packages) (app "first")
      with
      | Some { output = Returns output; _ } ->
          if Types.show output <> "Option[Items.Element]" then
            Harness.fail "output %s" (Types.show output)
      | _ -> Harness.fail "no signature")

let () =
  let box = Types.make_named (app "Box") [ int64 ] in
  Harness.test "a substitution returns the type itself where it replaces no parameter" (fun () ->
      let pair = Types.make_named (app "Pair") [ int64; box ] in
      let substitution =
        Types.bind_argument
          { owner = app "Holder"; name = "Element" }
          (Types.Type int64) Types.no_substitution
      in
      if Types.substitute substitution pair != pair then
        Harness.fail "the substitution copied %s" (Types.show pair));
  Harness.test "erasing views returns each part that holds no view itself" (fun () ->
      let pair = Types.make_named (app "Pair") [ int64; box ] in
      if Types.erase_views pair != pair then Harness.fail "erasing copied %s" (Types.show pair);
      match Types.erase_views (Types.make_named (app "Pair") [ box; Types.make_view box ]) with
      | Named { arguments = [ Type first; Type second ]; _ } ->
          if first != box then Harness.fail "erasing copied the first argument";
          if not (Types.equal second box) then Harness.fail "erased to %s" (Types.show second)
      | erased -> Harness.fail "erased to %s" (Types.show erased))

let () =
  Harness.test "two fields with one name are an error" (fun () ->
      expect_one_diagnostic "type Point(x: Int64, x: Int64)\n" "types.duplicate_member");
  Harness.test "deriving needs every field to implement the trait" (fun () ->
      expect_one_diagnostic Fixtures.Interface.equal_derived_over_an_opaque_field
        "types.cannot_derive");
  Harness.test "a field with a default needs no Default of its type to derive Default" (fun () ->
      expect_no_diagnostics
        [
          ( "app.main",
            "type Token(text: String)\n\n\
             type Session(token: Token = Token(text: \"none\"), count: Int64)\n\
            \  derives Default\n" );
        ]);
  Harness.test "deriving Serialize needs every field to implement it" (fun () ->
      expect_one_diagnostic Fixtures.Interface.serialize_derived_over_an_opaque_field
        "types.cannot_derive";
      expect_no_diagnostics
        [ ("app.main", Fixtures.Interface.serialize_derived_over_a_defaulted_list) ]);
  Harness.test "deriving needs a field of an associated type to implement the trait" (fun () ->
      expect_one_diagnostic
        "trait Get {\n\
        \  type Value\n\
         }\n\n\
         type Holder[Source: Get](value: Source.Value) derives Equal\n"
        "types.cannot_derive" ~says:"A field of type `Source.Value` does not implement `Equal`");
  Harness.test "a type whose parameter has a bound derives a trait" (fun () ->
      expect_no_diagnostics
        [
          ("app.main", "trait Shown {}\n\ntype Holder[Value: Shown](value: Value) derives Equal\n");
        ]);
  Harness.test "a deriving type whose field's type is unknown reports only the unknown name"
    (fun () ->
      expect_one_diagnostic "type Holder(first: Missing, second: Int64) derives Equal\n"
        "resolve.unknown_name");
  Harness.test "a generic type derives under conditions on its parameters" (fun () ->
      expect_no_diagnostics [ ("app.main", "type Box[Value](value: Value)\n  derives Equal\n") ]);
  Harness.test "declaring Copyable on a type that is not opaque is an error" (fun () ->
      expect_one_diagnostic "type Point(x: Int64)\n  derives Copyable\n" "types.derives_inferred")

let () =
  Harness.test "an opaque type cannot declare Copyable when a field is not Copyable" (fun () ->
      expect_one_diagnostic
        "public type Session = todo\n\
         public opaque type Login(session: Session)\n\
        \  derives Copyable\n"
        "types.cannot_derive");
  Harness.test "an opaque type cannot declare Plain when a variant is held indirectly" (fun () ->
      expect_one_diagnostic
        "public opaque type Tree =\n\
        \  | Leaf\n\
        \  | indirect Node(left: Tree, right: Tree)\n\
        \  derives Plain\n"
        "types.cannot_derive");
  Harness.test "an opaque type declares Copyable on the condition that its arguments are Copyable"
    (fun () ->
      expect_no_diagnostics
        [ ("app.main", "public opaque type Box[Value](inner: Value)\n  derives Copyable\n") ]);
  Harness.test "an impl must give every method without a body" (fun () ->
      expect_one_diagnostic Fixtures.Interface.empty_equal_impl "types.missing_member");
  Harness.test "an impl may leave out a method with a body" (fun () ->
      expect_no_diagnostics [ ("app.main", Fixtures.Interface.equal_impl_giving_only_equal) ]);
  Harness.test "an impl's method must have the trait's signature" (fun () ->
      expect_one_diagnostic Fixtures.Interface.equal_impl_with_a_renamed_parameter
        "types.signature_mismatch");
  Harness.test "an impl cannot give a method its trait does not declare" (fun () ->
      expect_one_diagnostic Fixtures.Interface.equal_impl_with_an_extra_method "types.extra_member");
  Harness.test "an impl must give every associated type" (fun () ->
      expect_one_diagnostic Fixtures.Interface.add_impl_without_output "types.missing_member");
  Harness.test "a missing associated type is reported once where a method writes a type for it"
    (fun () ->
      expect_one_diagnostic Fixtures.Interface.add_impl_without_output_returning_meters
        "types.missing_member");
  Harness.test "the traits a trait requires must be implemented" (fun () ->
      expect_one_diagnostic Fixtures.Interface.ordered_impl_without_equal
        "types.missing_required_impl");
  Harness.test "nothing can implement Panic" (fun () ->
      expect_one_diagnostic Fixtures.Interface.panic_impl "types.implements_built_in_capability"
        ~says:"Nothing can implement `Panic`: no Truss code runs after a panic");
  Harness.test "nothing can implement RunForever" (fun () ->
      expect_one_diagnostic Fixtures.Interface.run_forever_impl
        "types.implements_built_in_capability"
        ~says:
          "Nothing can implement `RunForever`, since a `provide` of it would let a function that \
           does not declare `RunForever` run forever.");
  Harness.test "every standard capability is built in or has exactly one real implementation"
    (fun () ->
      let packages = Support.setup [] in
      let interface = make_interface packages in
      let capabilities =
        List.filter
          (fun (declaration : Names.declaration) -> declaration.kind = Capability)
          (List.concat_map
             (Support.list_declarations packages)
             (List.sort_uniq compare
                (List.map (fun ((file : Path.file), _) -> file.module_) Standard_library.files)))
      in
      let has_real_implementation (capability : Names.declaration) =
        Option.is_some (Interface.Definition.find_real_implementation interface capability.key.path)
      in
      let built_in, others =
        List.partition
          (fun (capability : Names.declaration) ->
            Option.is_some (Well_known.find_builtin_capability capability.key.path))
          capabilities
      in
      if List.length built_in <> List.length Language.Builtin_capability.all then
        Harness.fail "the standard library does not declare each built-in capability once";
      List.iter
        (fun (capability : Names.declaration) ->
          if has_real_implementation capability then
            Harness.fail "%s has a real implementation" (Path.show capability.key.path))
        built_in;
      List.iter
        (fun (capability : Names.declaration) ->
          if not (has_real_implementation capability) then
            Harness.fail "%s has no real implementation" (Path.show capability.key.path))
        others);
  Harness.test "a test declares Panic or RunForever, which leaves it deterministic" (fun () ->
      List.iter
        (fun (written, is_external) ->
          let text = Printf.sprintf "test \"t\" uses %s {}\n" written in
          expect_no_diagnostics [ ("app.main", text) ];
          let test : Path.t = Test { module_ = Support.parse_module "app.main"; name = "t" } in
          let packages = Support.setup [ ("app.main", text) ] in
          if Interface.Definition.is_external_test (make_interface packages) test <> is_external
          then Harness.fail "a test that uses %s is external: %b" written (not is_external))
        [ ("Panic", false); ("RunForever", false); ("Clock, Panic", true) ]);
  Harness.test "a test cannot declare a capability that has no real implementation" (fun () ->
      expect_one_diagnostic "capability Greeter {\n  fn greet()\n}\n\ntest \"t\" uses Greeter {}\n"
        "types.no_real_implementation"
        ~says:"`Greeter` has no real implementation, so the runtime cannot provide it to a test.");
  Harness.test "main cannot declare a capability that has no real implementation" (fun () ->
      expect_one_diagnostic ~file:"app" Fixtures.Interface.main_using_a_greeter
        "types.no_real_implementation"
        ~says:"`Greeter` has no real implementation, so the runtime cannot provide it to `main`.");
  Harness.test "main can declare Panic, RunForever, and the standard capabilities" (fun () ->
      expect_no_diagnostics
        [
          ( "app",
            "fn main(arguments: List[String]) -> ExitCode\n\
            \  uses Panic, RunForever, Console, Clock\n\
             {\n\
            \  todo\n\
             }\n" );
        ]);
  Harness.test "a modifies clause names fields of records in mut parameters" (fun () ->
      let scanner =
        "let limit: UInt64 = 4\n\
         type Region(stop: UInt64)\n\
         type Scanner(position: UInt64, region: Region, last: Option[UInt64], tokens: List[UInt64])\n"
      in
      expect_no_diagnostics
        [
          ( "app.main",
            scanner
            ^ "fn f(scanner: mut Scanner)\n\
              \  modifies scanner.position, scanner.region.stop, scanner.tokens[..]\n\
               { todo }\n" );
        ];
      let declare parts =
        scanner ^ "fn f(scanner: mut Scanner, count: UInt64)\n  modifies " ^ parts ^ "\n{ todo }\n"
      in
      List.iter
        (fun (parts, code, says) -> expect_one_diagnostic (declare parts) code ~says)
        [
          ("scanner.region[0]", "types.not_a_field_path", "One element or a narrower range");
          ("scanner.position[..]", "types.not_a_field_path", "has no elements");
          ("limit.bits", "types.not_a_field_path", "`limit` is not a parameter");
          ("count.bits", "types.read_only_part", "`count` is not `mut`");
          ("scanner", "types.not_a_field_path", "`scanner` is a whole parameter");
          ("scanner.position, scanner.position", "types.repeated_part", "`scanner.position` twice");
          ( "scanner.region.stop, scanner.region",
            "types.repeated_part",
            "`scanner.region.stop` is a part of `scanner.region`" );
          ("scanner.postion", "types.unknown_member", "`Scanner` has no field `postion`.");
          ("scanner.position.bits", "types.not_a_field_path", "which has no fields to name");
          ("scanner.last.value", "types.not_a_field_path", "belong to its variants");
        ]);
  Harness.test "an impl's method changes only the parts that its trait's method names" (fun () ->
      let recorder =
        "type Journal(entries: List[UInt64], total: UInt64)\n\
         type Quiet()\n\
         trait Recorder {\n\
        \  fn record(self, log: mut Journal)\n\
        \    modifies log.entries\n\
         }\n"
      in
      expect_no_diagnostics
        [
          ( "app.main",
            recorder
            ^ "impl Recorder for Quiet {\n  fn record(self, log: mut Journal) { todo }\n}\n" );
        ];
      expect_one_diagnostic
        (recorder
       ^ "impl Recorder for Quiet {\n\
         \  fn record(self, log: mut Journal)\n\
         \    modifies log.total\n\
         \  { todo }\n\
          }\n")
        "types.impl_modifies" ~says:"names `log.total` in `modifies`");
  Harness.test "a trait impl cannot implement a capability" (fun () ->
      expect_one_diagnostic Fixtures.Interface.trait_impl_for_capability "types.not_a_trait");
  Harness.test "a capability impl cannot implement a trait" (fun () ->
      expect_one_diagnostic Fixtures.Interface.capability_impl_for_trait "types.not_a_capability");
  Harness.test "a capability's impl takes a receiver and may have uses" (fun () ->
      expect_no_diagnostics [ ("app.main", Fixtures.Interface.clock_impl_using_random) ]);
  Harness.test "a capability's impl method may repeat its impl's uses" (fun () ->
      expect_no_diagnostics [ ("app.main", Fixtures.Interface.clock_impl_method_repeating_uses) ]);
  Harness.test "an impl's method may declare its trait's set or the capabilities in it" (fun () ->
      expect_no_diagnostics
        [ ("app.main", Fixtures.Interface.countdown_cursor_naming_its_set_of_panic) ];
      expect_no_diagnostics
        [ ("app.main", Fixtures.Interface.countdown_cursor_declaring_the_panic_its_set_holds) ]);
  Harness.test "an impl's method cannot declare a capability outside its trait's set" (fun () ->
      expect_one_diagnostic Fixtures.Interface.countdown_cursor_declaring_a_clock_its_set_lacks
        "types.impl_uses");
  Harness.test "a method of a capability's impl cannot declare `uses`" (fun () ->
      expect_one_diagnostic Fixtures.Interface.clock_impl_method_declaring_uses "types.impl_uses");
  Harness.test "an impl's method can rename its generic parameters" (fun () ->
      expect_no_diagnostics [ ("app.main", Fixtures.Interface.impl_renaming_method_generics) ]);
  Harness.test "an impl's method names its capability parameters as the trait's method does"
    (fun () ->
      expect_one_diagnostic Fixtures.Interface.impl_renaming_a_capability_parameter
        "types.signature_mismatch");
  Harness.test "traits cannot require each other in a cycle" (fun () ->
      let packages =
        Support.setup [ ("app.main", Fixtures.Interface.traits_requiring_each_other) ]
      in
      match Support.list_codes (check packages (Support.parse_file "app.main")) with
      | [ "types.trait_cycle"; "types.trait_cycle" ] -> ()
      | reported -> Harness.fail "found [%s]" (String.concat "; " reported));
  Harness.test "a trait hierarchy of many diamonds is checked without visiting each path through it"
    (fun () ->
      let levels = 24 in
      let make_level_source index =
        let body = if index = 0 then "{\n  fn size(self) -> UInt64\n}" else "{}" in
        Printf.sprintf "trait T%d: A%d + B%d %s\n\ntrait A%d: T%d {}\n\ntrait B%d: T%d {}\n\n" index
          index index body index (index + 1) index (index + 1)
      in
      let text =
        String.concat ""
          (List.init levels make_level_source
          @ [
              Printf.sprintf "trait T%d {}\n\n" levels;
              "fn measure[Value: T0](value: Value) -> UInt64 {\n  value.size()\n}\n";
            ])
      in
      expect_no_diagnostics [ ("app.main", text) ]);
  Harness.test "a bound keeps a trait that it requires twice with different arguments" (fun () ->
      expect_no_diagnostics
        [
          ( "app.main",
            "trait Convert[Target] {\n\
            \  fn convert(self) -> Target\n\
             }\n\n\
             trait ToCount: Convert[Int64] {}\n\n\
             trait ToText: Convert[String] {}\n\n\
             trait Both: ToCount + ToText {}\n\n\
             fn needs_text[Value: Convert[String]](value: Value) {}\n\n\
             fn passes[Value: Both](value: Value) {\n\
            \  needs_text(value)\n\
             }\n" );
        ]);
  Harness.test "a trait cannot redeclare a method of a trait it requires" (fun () ->
      expect_one_diagnostic Fixtures.Interface.subtrait_redeclaring_compare
        "types.redeclared_method");
  Harness.test "a trait cannot overload a method of a trait it requires by receiver mode" (fun () ->
      expect_one_diagnostic Fixtures.Interface.subtrait_overloading_element
        "types.redeclared_method");
  Harness.test "a trait may restate a method of a trait it requires to promise more" (fun () ->
      expect_no_diagnostics [ ("app.main", Fixtures.Interface.subtrait_restating_next) ]);
  Harness.test "any capability takes a condition on values, apart from bounds and capabilities"
    (fun () ->
      expect_no_diagnostics [ ("app.main", Fixtures.Interface.condition_on_values_of_run_forever) ];
      expect_one_diagnostic Fixtures.Interface.condition_on_values_joined_with_a_bound
        "types.misplaced_value_condition" ~says:"cannot be joined with a bound";
      expect_one_diagnostic Fixtures.Interface.condition_on_values_in_a_capability
        "types.misplaced_value_condition" ~says:"A capability's method takes no condition");
  Harness.test "a trait's method takes a condition on values" (fun () ->
      expect_no_diagnostics [ ("app.main", Fixtures.Interface.condition_on_values_in_a_trait) ]);
  Harness.test "an impl's method panics only unless a condition where its trait's does" (fun () ->
      expect_one_diagnostic Fixtures.Interface.impl_panicking_beyond_its_trait_condition
        "types.impl_uses" ~says:"could use `Panic` where that condition holds");
  Harness.test "a restated method has no body" (fun () ->
      expect_one_diagnostic Fixtures.Interface.subtrait_restating_next_with_a_body
        "types.restated_method_body");
  Harness.test "a restated method adds no requires" (fun () ->
      expect_one_diagnostic Fixtures.Interface.subtrait_restating_next_with_a_requires
        "types.restated_method_clause" ~at:("requires", 1));
  Harness.test "a restated method keeps the result of the method it restates" (fun () ->
      expect_one_diagnostic Fixtures.Interface.subtrait_restating_next_with_another_result
        "types.signature_mismatch"
        ~says:"so it has the signature `next(mut self) -> Option[Self.Element] uses Self.Uses`");
  Harness.test "a restated method keeps the uses of the method it restates" (fun () ->
      expect_one_diagnostic Fixtures.Interface.subtrait_restating_next_without_its_uses
        "types.signature_mismatch");
  Harness.test "an impl of a trait that restates a method does not give the method" (fun () ->
      expect_one_diagnostic Fixtures.Interface.impl_giving_a_restated_method "types.extra_member"
        ~says:"Give `next` in the `impl` of `standard.core.Cursor` for `Countdown`." ~at:("next", 2));
  Harness.test "a restated method may declare and rename method-level generic parameters" (fun () ->
      expect_no_diagnostics [ ("app.main", Fixtures.Interface.subtrait_restating_generic_methods) ]);
  Harness.test "a restated generic method rejects mismatched generic arity" (fun () ->
      expect_one_diagnostic Fixtures.Interface.subtrait_restating_generic_method_with_wrong_arity
        "types.signature_mismatch"
        ~says:"so it has the signature `pass[Out](self, value: Int64) -> Int64`");
  Harness.test "a restated generic method rejects an added bound" (fun () ->
      expect_one_diagnostic Fixtures.Interface.subtrait_restating_generic_method_with_added_bound
        "types.signature_mismatch"
        ~says:"so it has the signature `pass[Mapped](self, value: Int64) -> Int64`");
  Harness.test "a restated generic method rejects a dropped bound" (fun () ->
      expect_one_diagnostic Fixtures.Interface.subtrait_restating_generic_method_with_dropped_bound
        "types.signature_mismatch"
        ~says:"so it has the signature `pass[Mapped: Copyable](self, value: Int64) -> Int64`");
  Harness.test "a restated value generic rejects a type generic parameter" (fun () ->
      expect_one_diagnostic Fixtures.Interface.subtrait_restating_value_generic_as_type_generic
        "types.signature_mismatch"
        ~says:
          "so it has the signature `fill[count: UInt64](self, input: Array[Int64, count]) -> \
           Array[Int64, count]`");
  Harness.test "a restated generic method rejects a swapped generic result type" (fun () ->
      expect_one_diagnostic Fixtures.Interface.subtrait_restating_generic_method_with_swapped_result
        "types.signature_mismatch"
        ~says:
          "so it has the signature `choose[Left, Right](self, first: Left, second: Right) -> Left`");
  Harness.test "a restated generic method rejects a renamed capability parameter" (fun () ->
      expect_one_diagnostic
        Fixtures.Interface.subtrait_restating_generic_method_with_renamed_capability
        "types.signature_mismatch")

let expect_signature_mismatch text ~declared =
  expect_one_diagnostic text "types.signature_mismatch" ~says:declared

let () =
  Harness.test "an impl's callback type cannot add a time clause to its trait's" (fun () ->
      expect_signature_mismatch Fixtures.Interface.walk_impl_adding_a_time_clause_to_its_callback
        ~declared:
          "`each` must have the signature `each(self, visit: fn(Int64))` that `Walk` declares.");
  Harness.test "an impl's callback type cannot drop its trait's time clause" (fun () ->
      expect_signature_mismatch
        Fixtures.Interface.walk_impl_dropping_the_time_clause_of_its_callback
        ~declared:"`each(self, visit: (fn(Int64) cost time O(1)))`");
  Harness.test "an impl's callback type cannot drop `amortized` from its trait's cost" (fun () ->
      expect_signature_mismatch
        Fixtures.Interface.walk_impl_dropping_amortized_from_the_cost_of_its_callback
        ~declared:"`each(self, visit: (fn(Int64) cost amortized time O(1)))`");
  Harness.test "an impl's callback type cannot bound the allocations that its trait's does not"
    (fun () ->
      expect_signature_mismatch
        Fixtures.Interface.walk_impl_bounding_the_allocations_of_its_callback
        ~declared:"`each(self, visit: (fn(Int64) cost time O(1)))`");
  Harness.test "an impl's callback type cannot use fewer capabilities than its trait's" (fun () ->
      expect_signature_mismatch Fixtures.Interface.walk_impl_dropping_a_capability_of_its_callback
        ~declared:"`each(self, visit: (fn(Int64) uses Log))`");
  Harness.test "an impl's callback type cannot use more capabilities than its trait's" (fun () ->
      expect_signature_mismatch Fixtures.Interface.walk_impl_adding_a_capability_to_its_callback
        ~declared:"`each(self, visit: (fn(Int64) uses Log))`");
  Harness.test "an impl's callback type cannot add a time clause beside a capability parameter"
    (fun () ->
      expect_signature_mismatch
        Fixtures.Interface.walk_impl_adding_a_time_clause_to_its_polymorphic_callback
        ~declared:"`each(self, visit: (fn(Int64) uses generic Granted))`");
  Harness.test "an impl's callback types name the capability parameters that its trait's name"
    (fun () ->
      expect_signature_mismatch
        Fixtures.Interface.walk_impl_swapping_the_capability_parameters_of_its_callbacks
        ~declared:
          "`each(self, visit: (fn(Int64) uses generic Visiting), finish: (fn() uses generic \
           Finishing))`");
  Harness.test
    "an impl may repeat its trait's polymorphic callback type and rename a type parameter in it"
    (fun () ->
      expect_no_diagnostics
        [ ("app.main", Fixtures.Interface.walk_impls_repeating_a_polymorphic_callback) ]);
  Harness.test "an impl's callback type may name its trait's capability set or list the set"
    (fun () ->
      expect_no_diagnostics
        [ ("app.main", Fixtures.Interface.walk_impls_naming_their_capability_set_in_a_callback) ]);
  Harness.test "an impl may name the capability set of a parameter that a subtrait bounds"
    (fun () ->
      expect_no_diagnostics
        [ ("app.main", Fixtures.Interface.walk_impl_naming_the_capability_set_of_a_subtrait_bound) ]);
  Harness.test "an impl's callback type cannot list a capability outside its trait's set" (fun () ->
      expect_signature_mismatch
        Fixtures.Interface.walk_impl_listing_a_capability_outside_its_set_in_a_callback
        ~declared:"`each(self, visit: (fn(Int64) uses Log))`");
  Harness.test "an unknown capability in an impl's callback type is reported once" (fun () ->
      expect_one_diagnostic
        Fixtures.Interface.walk_impl_naming_an_unknown_capability_in_its_callback
        "resolve.unknown_name");
  Harness.test "a capability's implementation cannot add a time clause to a callback type"
    (fun () ->
      expect_signature_mismatch Fixtures.Interface.runner_impl_adding_a_time_clause_to_its_callback
        ~declared:
          "`run` must have the signature `run(self, work: fn(Int64))` that `Runner` declares.");
  Harness.test "an impl that overrides a provided method cannot add a time clause to its callback"
    (fun () ->
      expect_signature_mismatch
        Fixtures.Interface.walk_impl_overriding_each_with_a_time_clause_on_its_callback
        ~declared:"`each(self, visit: fn(Int64))`");
  Harness.test "an impl's result type cannot drop the time clause of its trait's function type"
    (fun () ->
      expect_signature_mismatch
        Fixtures.Interface.chooses_impl_dropping_the_time_clause_of_its_result
        ~declared:"`choose(self) -> (fn(Int64) -> Int64 cost time O(1))`")

let () =
  let feed = "`feed[Item: Convert[Int64]](self, item: Item) -> UInt64`" in
  Harness.test "an impl's method cannot write its trait's bound with another type argument"
    (fun () ->
      expect_signature_mismatch
        Fixtures.Interface.feeds_impl_bounding_its_item_by_another_trait_argument
        ~declared:
          "`feed` must have the signature `feed[Item: Convert[Int64]](self, item: Item) -> UInt64` \
           that `Feeds` declares.");
  Harness.test "an impl's method cannot write its trait's bound with another constraint" (fun () ->
      expect_signature_mismatch
        Fixtures.Interface.feeds_impl_bounding_its_item_under_another_constraint
        ~declared:"`feed[Item: Cursor[Element = Int64]](self, item: Item) -> UInt64`");
  Harness.test "an impl's method cannot add a bound to its trait's type parameter" (fun () ->
      expect_signature_mismatch Fixtures.Interface.feeds_impl_adding_a_bound_to_its_item
        ~declared:feed;
      expect_signature_mismatch
        Fixtures.Interface.feeds_impl_adding_a_bound_of_the_same_trait_to_its_item ~declared:feed);
  Harness.test "an impl's method cannot drop a bound of its trait's type parameter" (fun () ->
      expect_signature_mismatch Fixtures.Interface.feeds_impl_dropping_the_bound_of_its_item
        ~declared:"`feed[Item: Display](self, item: Item) -> UInt64`");
  Harness.test "an impl's method may write its trait's bounds in another order" (fun () ->
      expect_no_diagnostics
        [ ("app.main", Fixtures.Interface.feeds_impl_reordering_the_bounds_of_its_item) ]);
  Harness.test
    "an impl's method may write a bound that names `Self.Element` with the type its impl chooses"
    (fun () ->
      expect_no_diagnostics
        [ ("app.main", Fixtures.Interface.feeds_impls_bounding_an_item_by_their_element) ]);
  Harness.test
    "a signature mismatch shows a bound that names `Self.Element` with the type the impl chooses"
    (fun () ->
      expect_signature_mismatch
        Fixtures.Interface.feeds_impl_bounding_its_item_by_a_type_other_than_its_element
        ~declared:"`feed[Item: Convert[Int64]](self, item: Item) -> Int64`");
  Harness.test "an impl's method may rename a type parameter and keep its trait's bounds" (fun () ->
      expect_no_diagnostics
        [ ("app.main", Fixtures.Interface.feeds_impl_renaming_its_bounded_items) ]);
  Harness.test
    "a signature mismatch shows the trait's bounds under the impl's name for a type parameter"
    (fun () ->
      expect_signature_mismatch Fixtures.Interface.feeds_impl_renaming_its_item_under_another_bound
        ~declared:"`feed[Morsel: Convert[Int64]](self, item: Morsel) -> UInt64`");
  Harness.test
    "a signature mismatch shows a type parameter's bounds beside a capability parameter at its use"
    (fun () ->
      expect_signature_mismatch
        Fixtures.Interface.feeds_impl_with_another_bound_beside_a_capability_parameter
        ~declared:
          "`feed_each[Morsel: Convert[Int64]](self, item: Morsel, visit: (fn(Morsel) uses generic \
           Granted))`");
  Harness.test
    "a capability's implementation cannot write its capability's bound with another type argument"
    (fun () ->
      expect_signature_mismatch
        Fixtures.Interface.feeds_capability_impl_bounding_its_item_by_another_trait_argument
        ~declared:feed);
  Harness.test
    "an impl's method cannot take a type parameter for its trait's `UInt64` generic parameter"
    (fun () ->
      expect_signature_mismatch
        Fixtures.Interface.filler_impl_taking_a_type_parameter_for_a_value_parameter
        ~declared:"`fill[count: UInt64](self) -> Array[Int64, count]`");
  Harness.test "a method that an impl must give is shown with its generic parameters" (fun () ->
      expect_one_diagnostic Fixtures.Interface.feeds_impl_without_feed "types.missing_member"
        ~says:
          "This `impl` must give `feed[Item: Convert[Int64] + Display](self, item: Item, visit: \
           (fn(Item) uses generic Granted)) -> UInt64`, which `Feeds` declares.")

let () =
  Harness.test "a trait's method without a body has no default" (fun () ->
      expect_one_diagnostic
        Fixtures.Interface.steps_trait_giving_a_default_to_a_method_without_a_body
        "types.default_without_body" ~at:("3", 1)
        ~says:"a method that an `impl` writes has no default");
  Harness.test "an impl overrides no method that has a default" (fun () ->
      expect_one_diagnostic Fixtures.Interface.steps_impl_overriding_a_method_that_has_a_default
        "types.overridden_method_default" ~at:("step", 2)
        ~says:"`Steps` declares `step` with a default, so no `impl` overrides it");
  Harness.test "a trait restates no method that has a default" (fun () ->
      expect_one_diagnostic Fixtures.Interface.strides_restating_a_method_that_has_a_default
        "types.restated_method_default" ~at:("step", 2)
        ~says:"`step` restates `app.main.Steps.step`, which has a default");
  Harness.test "an impl's method gives no default where its trait's parameter has none" (fun () ->
      expect_signature_mismatch Fixtures.Interface.steps_impl_adding_a_default
        ~declared:"`step(self, by: Int64) -> Int64`");
  Harness.test "a capability's implementation takes every argument, so it gives no default"
    (fun () ->
      expect_signature_mismatch Fixtures.Interface.steps_capability_impl_giving_a_default
        ~declared:"`step(self, by: Int64) -> Int64`";
      expect_no_diagnostics
        [ ("app.main", Fixtures.Interface.steps_capability_impl_taking_every_argument) ]);
  Harness.test "an impl's callback type may write its trait's cost clauses in another order"
    (fun () ->
      expect_no_diagnostics
        [
          ( "app.main",
            Fixtures.Interface.walk_impl_writing_the_cost_clauses_of_its_callback_in_another_order
          );
        ]);
  Harness.test "an impl's method may name an associated type of a required trait through `Self`"
    (fun () ->
      expect_no_diagnostics
        [ ("app.main", Fixtures.Interface.impl_of_a_subtrait_naming_a_base_key_through_self) ])

let () =
  let text = Fixtures.Interface.feeds_impl_with_another_bound_and_another_parameter_type in
  let read_feed () =
    let packages = Support.setup [ ("app.main", text) ] in
    let interface =
      Database.For_testing.make_unchecked_interface_lookups (Support.make_database packages)
    in
    let feeds : Types.trait_reference =
      { trait = app "Feeds"; trait_arguments = []; associated = [] }
    in
    match
      Interface.Impls.find_evidence interface ~list_bounds:Interface.Impls.list_no_bounds
        (Types.make_named (app "Reader") [])
        feeds
    with
    | Some (Evidence (Impl { impl; _ })) -> (interface, Path.Method { owner = impl; name = "feed" })
    | _ -> failwith "no impl"
  in
  let show_bounds bounds = String.concat " + " (List.map Types.show_trait bounds) in
  Harness.test "an impl's method has its trait's bounds and parameter types under its own names"
    (fun () ->
      let interface, feed = read_feed () in
      match Interface.Impls.read_signature interface feed with
      | Some
          {
            generics = [ { generic = { name = "Morsel"; _ }; kind = Type_generic bounds } ];
            parameters = [ item; count ];
            _;
          } ->
          if show_bounds bounds <> "Convert[Int64]" then
            Harness.fail "bounds: %s" (show_bounds bounds);
          if Types.show item.type_ <> "Morsel" then Harness.fail "item: %s" (Types.show item.type_);
          if Types.show count.type_ <> "UInt64" then
            Harness.fail "count: %s" (Types.show count.type_)
      | Some _ -> Harness.fail "another shape of signature"
      | None -> Harness.fail "no signature");
  Harness.test "the body of an impl's method is checked under its trait's bounds" (fun () ->
      let interface, feed = read_feed () in
      match interface.find_key feed with
      | None -> Harness.fail "no key"
      | Some key -> (
          match
            List.filter
              (fun ((parameter : Types.parameter), _) -> parameter.name = "Morsel")
              (Interface.Impls.read_scope interface key).bounds
          with
          | [ (_, bounds) ] ->
              if show_bounds bounds <> "Convert[Int64]" then
                Harness.fail "bounds: %s" (show_bounds bounds)
          | _ -> Harness.fail "no bounds for `Morsel`"))

let expect_property name expected text make_type check =
  Harness.test name (fun () ->
      let packages = Support.setup [ ("app.main", text) ] in
      let actual =
        check (make_interface packages) ~list_bounds:Interface.Impls.list_no_bounds
          (make_type packages)
      in
      if actual <> expected then Harness.fail "expected %b" expected)

let option type_ = Types.make_named (make_standard_path [ "option" ] "Option") [ type_ ]
let list type_ = Types.make_named (make_standard_path [ "list" ] "List") [ type_ ]
let view_of type_ = Types.make_view (list type_)
let string = Types.make_named (make_standard_path [ "text" ] "String") []

let () =
  expect_property "an integer is Plain" true "" (fun _ -> int64) Interface.Impls.is_plain;
  expect_property "an Option of plain data is Plain" true ""
    (fun _ -> option int64)
    Interface.Impls.is_plain;
  expect_property "a List is Copyable" true "" (fun _ -> list int64) Interface.Impls.is_copyable;
  expect_property "a handle is not Copyable" false ""
    (fun _ -> Types.make_builtin Handle)
    Interface.Impls.is_copyable;
  expect_property "a handle is not Plain" false ""
    (fun _ -> Types.make_builtin Handle)
    Interface.Impls.is_plain;
  expect_property "an Option of a handle is not Copyable" false ""
    (fun _ -> option (Types.make_builtin Handle))
    Interface.Impls.is_copyable;
  expect_property "an Option of a handle is not Plain" false ""
    (fun _ -> option (Types.make_builtin Handle))
    Interface.Impls.is_plain;
  expect_property "a List is not Plain" false "" (fun _ -> list int64) Interface.Impls.is_plain;
  expect_property "an Option of a view of a List is a view" true ""
    (fun _ -> option (view_of int64))
    Interface.Impls.is_view;
  expect_property "a List of integers is not a view" false ""
    (fun _ -> list int64)
    Interface.Impls.is_view;
  expect_property "a record of plain fields is Plain" true "type Point(x: Int64, y: Int64)\n"
    (fun _ -> Types.make_named (app "Point") [])
    Interface.Impls.is_plain;
  expect_property "a variant held indirectly is not Plain" false
    Fixtures.Interface.tree_of_leaves_and_nodes
    (fun _ -> Types.make_named (app "Tree") [])
    Interface.Impls.is_plain;
  expect_property "a recursive type is still Copyable" true
    Fixtures.Interface.tree_of_leaves_and_nodes
    (fun _ -> Types.make_named (app "Tree") [])
    Interface.Impls.is_copyable;
  expect_property "an opaque type is not Copyable unless it says so" false
    "public opaque type Token(code: Int64)\n"
    (fun _ -> Types.make_named (app "Token") [])
    Interface.Impls.is_copyable;
  expect_property "an opaque type that derives Plain is Plain" true
    "public opaque type Token(code: Int64)\n  derives Plain\n"
    (fun _ -> Types.make_named (app "Token") [])
    Interface.Impls.is_plain;
  expect_property "a generic opaque type is Plain when the fields that hold its argument are" false
    "public opaque type Box[Value](inner: Value)\n  derives Plain\n"
    (fun _ -> Types.make_named (app "Box") [ string ])
    Interface.Impls.is_plain;
  expect_property "an opaque type is Plain whatever an argument that no field holds is" true
    "public opaque type Id[Entity](value: UInt64)\n  derives Plain\n"
    (fun _ -> Types.make_named (app "Id") [ string ])
    Interface.Impls.is_plain;
  expect_property "a view of a List is Plain whatever its elements are" true ""
    (fun _ -> view_of string)
    Interface.Impls.is_plain;
  expect_property "a type defined as todo is not Copyable" false "type Session = todo\n"
    (fun _ -> Types.make_named (app "Session") [])
    Interface.Impls.is_copyable

let show_decision : Interface.Properties.decision -> string = function
  | Holds -> "Holds"
  | Fails -> "Fails"
  | Depends_on open_type -> "Depends_on " ^ Types.show open_type

let expect_decision name expected type_ property =
  Harness.test name (fun () ->
      let actual =
        Interface.Impls.decide_property property
          (make_interface (Support.setup [ ("app.main", "") ]))
          ~list_bounds:Interface.Impls.list_no_bounds type_
      in
      if actual <> expected then
        Harness.fail "expected %s, got %s" (show_decision expected) (show_decision actual))

let () =
  expect_decision "whether an Option of an open type is Plain depends on that type"
    (Depends_on Types.Hole) (option Types.Hole) Plain;
  expect_decision "whether an open type is a view depends on that type" (Depends_on Types.Hole)
    Types.Hole View;
  expect_decision "a List of an open type is not Plain" Fails (list Types.Hole) Plain;
  expect_decision "a view of a List of an open type is Plain" Holds (view_of Types.Hole) Plain;
  expect_decision "an Option of a view of a List of an open type is a view" Holds
    (option (view_of Types.Hole))
    View;
  Harness.test "is_plain of a type whose decision depends on an open type is a compiler bug"
    (fun () ->
      match
        Interface.Impls.is_plain
          (make_interface (Support.setup [ ("app.main", "") ]))
          ~list_bounds:Interface.Impls.list_no_bounds (option Types.Hole)
      with
      | exception Compiler_bug.Bug _ -> ()
      | holds -> Harness.fail "answered %b" holds)

let holder = "type Holder[Value](value: Value)\n"
let held type_ = Types.make_named (app "Holder") [ type_ ]
let chain = Fixtures.Interface.chain
let projection_holder = Fixtures.Interface.projection_holder

let () =
  expect_property "an Option of an Option of a List is not Plain" false ""
    (fun _ -> option (option (list int64)))
    Interface.Impls.is_plain;
  expect_property "an Option of an Option of plain data is Plain" true ""
    (fun _ -> option (option int64))
    Interface.Impls.is_plain;
  expect_property "a type nested in itself around a view of a List is a view" true holder
    (fun _ -> held (held (view_of int64)))
    Interface.Impls.is_view;
  expect_property "a type nested in itself around a List is not a view" false holder
    (fun _ -> held (held (list int64)))
    Interface.Impls.is_view;
  expect_property "a type nested in itself around a List is not Plain" false holder
    (fun _ -> held (held (list int64)))
    Interface.Impls.is_plain;
  expect_property "a type that contains itself is a view when its argument is" true chain
    (fun _ -> Types.make_named (app "Chain") [ view_of int64 ])
    Interface.Impls.is_view;
  expect_property "a type that contains itself is not a view when its argument is not" false chain
    (fun _ -> Types.make_named (app "Chain") [ int64 ])
    Interface.Impls.is_view;
  expect_property "a type that contains itself around a view of a List is a view" true
    Fixtures.Interface.nest_of_growing_ranges
    (fun _ -> Types.make_named (app "Nest") [ int64 ])
    Interface.Impls.is_view;
  expect_property "types that hold each other are Copyable when nothing in them says otherwise" true
    Fixtures.Interface.even_and_odd_of_copyable_fields
    (fun _ -> Types.make_named (app "Even") [])
    Interface.Impls.is_copyable;
  expect_property "types that hold each other are not Copyable when one holds a type that is not"
    false Fixtures.Interface.even_and_odd_holding_an_opaque_token
    (fun _ -> Types.make_named (app "Even") [])
    Interface.Impls.is_copyable;
  expect_property "a type that holds an associated type is a view when that type is one" true
    projection_holder
    (fun _ -> Types.make_named (app "Kept") [ Types.make_named (app "Numbers") [] ])
    Interface.Impls.is_view;
  expect_property "a type that holds an associated type is not a view when that type is not" false
    projection_holder
    (fun _ -> Types.make_named (app "Kept") [ Types.make_named (app "Counted") [] ])
    Interface.Impls.is_view;
  expect_property "a type that holds an associated type is Plain when that type is" true
    projection_holder
    (fun _ -> Types.make_named (app "Kept") [ Types.make_named (app "Counted") [] ])
    Interface.Impls.is_plain;
  expect_property
    "a type that holds a type holding an associated type is a view when that type is one" true
    (projection_holder ^ "\ntype Outer(held: Kept[Numbers])\n")
    (fun _ -> Types.make_named (app "Outer") [])
    Interface.Impls.is_view;
  let through_itself = projection_holder ^ Fixtures.Interface.tree_through_an_associated_type in
  expect_property "a type that contains itself through an associated type is Copyable" true
    through_itself
    (fun _ -> Types.make_named (app "Tree") [])
    Interface.Impls.is_copyable;
  expect_property "a type that contains itself through an associated type is not a view" false
    through_itself
    (fun _ -> Types.make_named (app "Tree") [])
    Interface.Impls.is_view

let trait name arguments : Types.trait_reference =
  {
    trait = make_standard_path [ "core" ] name;
    trait_arguments = List.map (fun type_ -> Types.Type type_) arguments;
    associated = [];
  }

let () =
  Harness.test "Int64 implements Add[Int64] with Output Int64" (fun () ->
      let packages = Support.setup [] in
      match
        Interface.Impls.project_associated_type (make_interface packages)
          ~list_bounds:Interface.Impls.list_no_bounds int64 (trait "Add" [ int64 ]) "Output"
      with
      | Some output when Types.equal output int64 -> ()
      | Some output -> Harness.fail "output %s" (Types.show output)
      | None -> Harness.fail "no impl");
  Harness.test "normalizing a projection normalizes its trait's arguments" (fun () ->
      let packages = Support.setup [] in
      let element_of_list : Types.ty =
        Projection { base = list int64; trait = trait "Iterable" []; name = "Element" }
      in
      let projection : Types.ty =
        Projection
          {
            base = Parameter { owner = app "f"; name = "Value" };
            trait = trait "Add" [ element_of_list ];
            name = "Output";
          }
      in
      match
        Interface.Impls.normalize (make_interface packages)
          ~list_bounds:Interface.Impls.list_no_bounds projection
      with
      | Projection { trait = { trait_arguments = [ Type argument ]; _ }; _ }
        when Types.equal argument int64 ->
          ()
      | normalized -> Harness.fail "normalized to %s" (Types.show normalized));
  Harness.test "Int64 does not implement Add[Int32]" (fun () ->
      let packages = Support.setup [] in
      if
        Option.is_some
          (Interface.Impls.find_evidence (make_interface packages)
             ~list_bounds:Interface.Impls.list_no_bounds int64
             (trait "Add" [ Types.make_builtin Int32 ]))
      then Harness.fail "found an impl");
  Harness.test "a derived impl holds when its conditions do" (fun () ->
      let packages = Support.setup [] in
      if
        Option.is_none
          (Interface.Impls.find_evidence (make_interface packages)
             ~list_bounds:Interface.Impls.list_no_bounds (option int64) (trait "Equal" []))
      then Harness.fail "no impl");
  Harness.test "a derived impl does not hold when its conditions do not" (fun () ->
      let packages = Support.setup [ ("app.main", "type Opaque(x: Int64)\n") ] in
      let opaque = Types.make_named (app "Opaque") [] in
      if
        Option.is_some
          (Interface.Impls.find_evidence (make_interface packages)
             ~list_bounds:Interface.Impls.list_no_bounds (option opaque) (trait "Equal" []))
      then Harness.fail "found an impl");
  Harness.test "an impl of a conversion is found by the argument's type" (fun () ->
      let packages = Support.setup [ ("app.main", Fixtures.Interface.meters_from_numbers) ] in
      let interface = make_interface packages in
      let meters = Types.make_named (app "Meters") [] in
      let find_from source =
        Interface.Impls.find_evidence interface ~list_bounds:Interface.Impls.list_no_bounds meters
          (trait "From" [ source ])
      in
      if Option.is_none (find_from int64) then Harness.fail "no impl of From[Int64]";
      if Option.is_some (find_from (Types.make_builtin Int32)) then
        Harness.fail "an impl of From[Int32]")

let () =
  let read () =
    let interface =
      make_interface
        (Support.setup [ ("app.main", Fixtures.Interface.named_impls_for_a_tag_and_a_crate) ])
    in
    match Interface.Definition.find_declared_signature interface (app "show") with
    | Some { generics = [ { generic = value; _ } ]; _ } -> (interface, value)
    | _ -> failwith "no generic parameter"
  in
  let named : Types.trait_reference =
    { trait = app "Named"; trait_arguments = []; associated = [] }
  in
  let tag = Types.make_named (app "Tag") [] in
  let make_crate item = Types.make_named (app "Crate") [ item ] in
  let bind_to_tag value = Types.bind_argument value (Types.Type tag) Types.no_substitution in
  let resolve interface substitution self_type evidence =
    Interface.Impls.resolve_evidence interface substitution ~self_type ~trait:named evidence
  in
  let expect_impl interface (evidence : Types.evidence) ~for_type ~item =
    match evidence with
    | Impl { impl; substitution } -> (
        let impl_interface = Interface.Definition.read_impl_interface interface impl in
        if Types.show impl_interface.for_type <> for_type then
          Harness.fail "an impl for %s" (Types.show impl_interface.for_type);
        match (impl_interface.impl_generics, item) with
        | [ { generic; _ } ], Some item -> (
            match Types.find_argument generic substitution with
            | Some (Type bound) when Types.show bound = item -> ()
            | Some (Type bound) -> Harness.fail "`Item` is %s" (Types.show bound)
            | Some (Value _) | None -> Harness.fail "`Item` is not bound")
        | [], None -> ()
        | _ -> Harness.fail "another number of generic parameters")
    | Derived_for_view _ -> Harness.fail "a view's derived impl"
    | Derived_for_tuple _ -> Harness.fail "a tuple's derived impl"
    | Bound -> Harness.fail "a bound"
  in
  Harness.test "evidence by a bound is the impl once a substitution makes its type concrete"
    (fun () ->
      let interface, value = read () in
      expect_impl interface
        (resolve interface (bind_to_tag value) (Parameter value) Bound)
        ~for_type:"Tag" ~item:None);
  Harness.test "evidence by a bound stays a bound while its type is a parameter" (fun () ->
      let interface, value = read () in
      match resolve interface Types.no_substitution (Parameter value) Bound with
      | Bound -> ()
      | Impl _ | Derived_for_view _ | Derived_for_tuple _ -> Harness.fail "not a bound");
  Harness.test "an impl is selected for a type whose argument has no bound in scope" (fun () ->
      let interface, value = read () in
      expect_impl interface
        (resolve interface Types.no_substitution (make_crate (Parameter value)) Bound)
        ~for_type:"Crate[Item]" ~item:(Some "Value"));
  Harness.test "evidence by an impl takes the types of a substitution" (fun () ->
      let interface, value = read () in
      let crate = make_crate (Parameter value) in
      expect_impl interface
        (resolve interface (bind_to_tag value) crate
           (resolve interface Types.no_substitution crate Bound))
        ~for_type:"Crate[Item]" ~item:(Some "Tag"))

let () =
  let text = Fixtures.Interface.described in
  let read_impl packages type_ wanted : Path.t =
    match
      Interface.Impls.find_evidence (make_interface packages)
        ~list_bounds:Interface.Impls.list_no_bounds type_ wanted
    with
    | Some (Evidence (Impl { impl; _ })) -> impl
    | _ -> failwith "no impl"
  in
  let read_method_signature packages type_ wanted name : Types.signature =
    let owner = read_impl packages type_ wanted in
    match Interface.Impls.read_signature (make_interface packages) (Method { owner; name }) with
    | Some signature -> signature
    | None -> failwith "no signature"
  in
  let show_generics (signature : Types.signature) =
    String.concat ", "
      (List.map (fun (generic : Types.generic) -> generic.generic.name) signature.generics)
  in
  let both = Types.make_named (app "Both") [ Types.make_named (app "One") [] ] in
  let described : Types.trait_reference =
    { trait = app "Described"; trait_arguments = []; associated = [] }
  in
  Harness.test "a method written inside an impl is generic over the impl's parameters" (fun () ->
      let packages = Support.setup [ ("app.main", text) ] in
      let signature = read_method_signature packages both described "describe" in
      if show_generics signature <> "Value" then
        Harness.fail "generics: %s" (show_generics signature));
  Harness.test "a method an impl leaves to its trait has the trait's signature there" (fun () ->
      let packages = Support.setup [ ("app.main", text) ] in
      let signature = read_method_signature packages both described "beside" in
      if show_generics signature <> "Value, Other" then
        Harness.fail "generics: %s" (show_generics signature);
      match signature.output with
      | Returns output when Types.show output = "Both[Value]" -> ()
      | Returns output -> Harness.fail "output %s" (Types.show output)
      | _ -> Harness.fail "no result");
  Harness.test "a derived impl's method has a signature" (fun () ->
      let packages = Support.setup [] in
      let signature = read_method_signature packages (option int64) (trait "Equal" []) "equal" in
      match (signature.generics, signature.receiver, signature.parameters) with
      | [ _ ], Some (Read, self), [ other ] when Types.equal self other.type_ -> ()
      | _ -> Harness.fail "generics: %s" (show_generics signature));
  Harness.test "a method of a capability's impl uses the impl's capabilities" (fun () ->
      let packages = Support.setup [ ("app.main", text) ] in
      let clock : Types.trait_reference =
        {
          trait = make_standard_path [ "capabilities" ] "Clock";
          trait_arguments = [];
          associated = [];
        }
      in
      let signature =
        read_method_signature packages (Types.make_named (app "FixedClock") []) clock "now"
      in
      match Types.list_capabilities signature.uses with
      | [ Capability _ ] -> ()
      | uses -> Harness.fail "%d uses" (List.length uses))

let () =
  let monoid = Fixtures.Interface.monoid in
  Harness.test "a law's proof names a law of its trait and a type that implements the trait"
    (fun () ->
      expect_no_diagnostics [ ("app.main", monoid ^ "proof Joined.associative for Meters {\n}\n") ];
      expect_one_diagnostic
        (monoid ^ "proof Joined.commutative for Meters {\n}\n")
        "types.unknown_member";
      expect_one_diagnostic (monoid ^ "proof Joined.associative for Feet {\n}\n") "types.no_impl");
  let boxed = monoid ^ Fixtures.Interface.boxed in
  Harness.test
    "a law's proof for a generic impl names the impl's type with its own generic parameters"
    (fun () ->
      expect_no_diagnostics
        [ ("app.main", boxed ^ "proof Joined.associative for Box[Element: Joined] {\n}\n") ]);
  Harness.test "a law's proof gives a generic parameter the bounds that the impl requires"
    (fun () ->
      expect_one_diagnostic
        (boxed ^ "proof Joined.associative for Box[Item] {\n}\n")
        "types.no_impl");
  Harness.test "a law's proof cannot assume a bound that the impl does not require" (fun () ->
      expect_one_diagnostic
        (boxed ^ "proof Joined.associative for Box[Item: Joined + Equal] {\n}\n")
        "types.unsatisfied_bound");
  Harness.test "a law's proof names every generic parameter of its type" (fun () ->
      expect_one_diagnostic (boxed ^ "proof Joined.associative for Box {\n}\n") "types.arity")

let () =
  Harness.test "a type that contains itself with growing arguments does not hang" (fun () ->
      let packages =
        Support.setup [ ("app.main", Fixtures.Package_checks.nested_type_with_growing_arguments) ]
      in
      ignore
        (Interface.Impls.is_copyable (make_interface packages)
           ~list_bounds:Interface.Impls.list_no_bounds
           (Types.make_named (app "Nested") [ int64 ])));
  Harness.test "an impl's method may have the trait method's own generic parameters" (fun () ->
      expect_no_diagnostics [ ("app.main", Fixtures.Interface.impl_method_with_its_own_generic) ]);
  Harness.test "associated types inside function types are substituted in an impl" (fun () ->
      expect_no_diagnostics
        [ ("app.main", Fixtures.Interface.impl_visiting_with_an_associated_element) ]);
  Harness.test "an associated type of a required trait is checked in an impl" (fun () ->
      expect_one_diagnostic Fixtures.Interface.impl_of_a_subtrait_naming_a_base_key
        "types.signature_mismatch");
  Harness.test "an impl's associated type must meet the trait's bound on it" (fun () ->
      expect_one_diagnostic Fixtures.Interface.keyed_impl_with_an_unhashable_key
        "types.unsatisfied_bound");
  Harness.test "an associated type's declared bound holds where it is used" (fun () ->
      expect_no_diagnostics [ ("app.main", Fixtures.Interface.keyed_trait_with_a_bounded_key) ]);
  Harness.test "Self in a required trait is substituted by the bounded type" (fun () ->
      expect_no_diagnostics [ ("app.main", Fixtures.Interface.trait_requiring_add_of_self) ]);
  Harness.test "an impl's trait argument must meet the bound of the trait's parameter" (fun () ->
      expect_one_diagnostic Fixtures.Interface.getter_impls_of_shown_and_unshown_values
        "types.unsatisfied_bound" ~says:"`Getter[Int64]` needs `Int64: Shown`"
        ~at:("Getter[Int64]", 1));
  Harness.test "a bound's trait argument must meet the bound of the trait's parameter" (fun () ->
      expect_one_diagnostic Fixtures.Interface.readers_bounded_by_getters "types.unsatisfied_bound"
        ~says:"`Getter[Int64]` needs `Int64: Shown`");
  Harness.test "the head of an impl or of a method must meet its type's bounds" (fun () ->
      expect_one_diagnostic Fixtures.Interface.measure_impl_for_a_holder_without_its_bound
        "types.unsatisfied_bound" ~says:"`Holder[Value]` needs `Value: Shown`";
      expect_one_diagnostic
        "trait Shown {}\n\n\
         type Holder[Value: Shown](value: Value)\n\n\
         fn Holder[Value].size(self) -> Int64 { todo }\n"
        "types.unsatisfied_bound" ~says:"`Holder[Value]` needs `Value: Shown`");
  Harness.test "a trait declares each associated type, capability set, and law once" (fun () ->
      expect_codes Fixtures.Interface.measure_declaring_each_member_twice
        [ "types.duplicate_member"; "types.duplicate_member"; "types.duplicate_member" ]);
  Harness.test "an impl defines each associated type once" (fun () ->
      expect_one_diagnostic
        "trait Measure {\n\
        \  type Unit\n\
         }\n\n\
         impl Measure for Int64 {\n\
        \  type Unit = Int64\n\
        \  type Unit = Bool\n\
         }\n"
        "types.duplicate_member" ~says:"This `impl` already defines `Unit`.");
  Harness.test "an impl's associated type may name one that the impl defines before it" (fun () ->
      expect_one_diagnostic Fixtures.Interface.getters_defining_a_list_of_their_first
        "types.unknown_associated_type"
        ~says:
          "`Second` is defined from itself, or from an associated type that this `impl` defines \
           after it."
        ~at:("Second", 3);
      expect_one_diagnostic
        "trait Get {\n  type Value\n}\n\nimpl Get for Int64 {\n  type Value = Self.Value\n}\n"
        "types.unknown_associated_type" ~says:"`Value` is defined from itself");
  Harness.test "an impl gives no associated type that its trait does not declare" (fun () ->
      expect_one_diagnostic "trait Measure {}\n\nimpl Measure for Int64 {\n  type Unit = Int64\n}\n"
        "types.extra_member" ~says:"`Measure` declares no associated type `Unit`.");
  Harness.test "an associated type that two traits of a parameter's bounds declare is ambiguous"
    (fun () ->
      expect_codes Fixtures.Interface.parts_of_two_traits
        [ "types.ambiguous_associated"; "types.ambiguous_associated" ]);
  Harness.test "an associated type of two instances of one trait is ambiguous" (fun () ->
      expect_one_diagnostic
        "use standard.core\n\n\
         fn take[Value: core.Add[Int64] + core.Add[UInt64]](output: Value.Output) {}\n"
        "types.ambiguous_associated" ~says:"`Add[Int64]`, `Add[UInt64]`");
  Harness.test "an associated type of `Self` that two required traits declare is ambiguous"
    (fun () ->
      expect_one_diagnostic Fixtures.Interface.part_of_self_in_a_trait_of_two_parts
        "types.ambiguous_associated"
        ~says:"More than one trait gives `Self` an associated type `Part`: `First`, `Second`.");
  Harness.test "an associated capability set that two bounds declare is ambiguous" (fun () ->
      expect_one_diagnostic
        "use standard.core\n\n\
         trait Logged {\n\
        \  capability Uses\n\
         }\n\n\
         fn drain[Source: core.Cursor + Logged](source: mut Source)\n\
        \  uses Source.Uses\n\
         {}\n"
        "types.ambiguous_associated" ~says:"an associated capability set `Uses`");
  Harness.test "a required trait's argument may be the trait's associated type" (fun () ->
      expect_one_diagnostic Fixtures.Interface.holders_requiring_a_getter_of_their_item
        "types.missing_required_impl"
        ~says:"`Holder` requires `Getter[Int64]`, which `Flag` does not implement.");
  Harness.test "a required trait's constraint may name the trait's associated type" (fun () ->
      expect_one_diagnostic Fixtures.Interface.keyed_cursors_of_numbers_and_flags
        "types.missing_required_impl"
        ~says:"`Keyed` requires `Cursor[Element = Int64]`, which `Flags` does not implement.");
  Harness.test "an associated type's bound may take another associated type as an argument"
    (fun () ->
      expect_one_diagnostic Fixtures.Interface.sources_with_sinks_taking_their_items
        "types.unsatisfied_bound"
        ~says:"`Source` declares `type Sink: Taker[Bool]`, and `Box` is not one.");
  Harness.test "an associated type's bound may fix the bound's associated type" (fun () ->
      expect_one_diagnostic Fixtures.Interface.sources_with_items_ending_in_their_item
        "types.unsatisfied_bound"
        ~says:"`Source` declares `type Items: Ends[Element = Int64]`, and `Flags` is not one.");
  Harness.test "an impl's associated type may be its parameter's, where that meets the bound"
    (fun () ->
      expect_one_diagnostic Fixtures.Interface.wholes_of_bounded_and_unbounded_pieces
        "types.unsatisfied_bound"
        ~says:"`Whole` declares `type Piece: Base`, and `Inner.Piece` is not one.");
  Harness.test "a generic impl needs its required trait's impl under its own conditions" (fun () ->
      expect_one_diagnostic Fixtures.Interface.complete_impl_without_the_conditions_of_partial
        "types.missing_required_impl"
        ~says:"`Complete` requires `Partial`, which `Wrapper[Item]` does not implement.");
  Harness.test "a trait that restates a method is implemented where the method's impl is written"
    (fun () ->
      expect_one_diagnostic Fixtures.Interface.impl_of_a_restating_trait_for_another_packages_method
        "types.missing_required_impl" ~says:"`Drained` adds clauses to `standard.core.Cursor.next`");
  Harness.test "a definition may name a type whose bound needs the definition" (fun () ->
      List.iter
        (fun text -> expect_no_diagnostics [ ("app.main", text) ])
        [
          Fixtures.Interface.chromosome_bounding_its_parameter_by_itself;
          Fixtures.Interface.chromosome_requiring_a_getter_of_its_holder;
          Fixtures.Interface.receipt_of_a_complete_task;
        ]);
  Harness.test "an impl's method takes `self` exactly where its trait's method does" (fun () ->
      expect_codes
        "trait Make {\n\
        \  fn make() -> Self\n\
         }\n\n\
         type Point(x: Int64)\n\n\
         impl Make for Point {\n\
        \  fn make(self) -> Point { todo }\n\
         }\n"
        [ "types.signature_mismatch" ]);
  Harness.test "a type is not a bound or the trait of an impl" (fun () ->
      expect_one_diagnostic "fn f[Value: Int64](value: Value) {}\n" "types.not_a_trait"
        ~says:"`Int64` is not a trait.";
      expect_one_diagnostic "type Point(x: Int64)\n\nimpl Int64 for Point {}\n" "types.not_a_trait"
        ~says:"`Int64` is not a trait.");
  Harness.test "an impl's head names every generic parameter of its type" (fun () ->
      expect_one_diagnostic
        "trait Measure {}\n\ntype Holder[Value](value: Value)\n\nimpl Measure for Holder {}\n"
        "types.arity" ~says:"`Holder` takes 1 generic parameter, and this head names 0.");
  Harness.test "a type takes no constraint among its arguments" (fun () ->
      expect_one_diagnostic "fn read(items: List[Element = Int64]) {}\n" "types.arity"
        ~says:"not among type arguments.");
  Harness.test "a trait whose header did not parse satisfies every bound that names it" (fun () ->
      let packages = Support.setup [ ("app.main", Fixtures.Interface.bound_on_a_broken_trait) ] in
      match
        Database.For_testing.list_diagnostics [ Interface ] (Support.make_database packages)
          (Support.parse_file "app.main")
      with
      | [] -> ()
      | reported -> Harness.fail "found [%s]" (String.concat "; " (Support.list_codes reported)));
  Harness.test "an opaque generic type is Copyable by its declaration and its arguments" (fun () ->
      let packages =
        Support.setup
          [ ("app.main", "public opaque type Box[Value](inner: Value)\n  derives Copyable\n") ]
      in
      if
        not
          (Interface.Impls.is_copyable (make_interface packages)
             ~list_bounds:Interface.Impls.list_no_bounds
             (Types.make_named (app "Box") [ int64 ]))
      then Harness.fail "not Copyable");
  Harness.test "a capability's impl must give every method" (fun () ->
      expect_one_diagnostic Fixtures.Interface.journal_impl_missing_a_method "types.missing_member");
  Harness.test "a capability's impl takes self or mut self" (fun () ->
      expect_one_diagnostic Fixtures.Interface.clock_impl_taking_own_self "types.wrong_receiver");
  Harness.test "a method's head names every generic parameter of its type" (fun () ->
      expect_one_diagnostic Fixtures.Interface.method_head_without_generics "types.arity");
  Harness.test "a function's value parameter of a type other than UInt64 is an error" (fun () ->
      expect_one_diagnostic Fixtures.Interface.offset_with_an_int64_value_parameter
        "types.wrong_value_parameter_type"
        ~says:"`shift` is a value parameter, so its type is `UInt64`, not `Int64`.");
  Harness.test "a type's value parameter of a type other than UInt64 is an error" (fun () ->
      expect_one_diagnostic Fixtures.Interface.ring_with_a_bool_value_parameter
        "types.wrong_value_parameter_type");
  Harness.test "a value parameter of an unknown type reports only the unknown name" (fun () ->
      Support.expect_one_diagnostic
        ~check:(fun packages ->
          Database.For_testing.list_diagnostics [ Resolve; Interface ]
            (Support.make_database packages))
        Fixtures.Interface.offset_with_a_value_parameter_of_an_unknown_type "resolve.unknown_name"
        ~at:("Missing", 1));
  Harness.test "a type argument must be of its parameter's kind" (fun () ->
      expect_one_diagnostic "fn f(items: List[3]) {}\n" "types.argument_kind");
  Harness.test "a count that names constants that read each other is an error at the count"
    (fun () ->
      let packages =
        Support.setup [ ("app.main", Fixtures.Interface.array_length_from_circular_constants) ]
      in
      match
        Support.list_codes
          (Database.For_testing.list_diagnostics [ Interface ] (Support.make_database packages)
             (Support.parse_file "app.main"))
      with
      | [ "types.cyclic_count" ] -> ()
      | found -> Harness.fail "found [%s]" (String.concat "; " found));
  Harness.test "nothing can implement Copyable" (fun () ->
      expect_one_diagnostic Fixtures.Interface.copyable_impl "types.implements_built_in");
  Harness.test "a public constant cannot have a private type" (fun () ->
      expect_one_diagnostic Fixtures.Interface.public_constant_of_a_private_type
        "types.private_in_public");
  Harness.test "uses names a capability parameter, not a type parameter" (fun () ->
      expect_one_diagnostic Fixtures.Interface.uses_naming_a_type_parameter "types.not_a_capability");
  Harness.test "Never implements no trait" (fun () ->
      let packages = Support.setup [] in
      if
        Option.is_some
          (Interface.Impls.find_evidence (make_interface packages)
             ~list_bounds:Interface.Impls.list_no_bounds Types.Never (trait "Hash" []))
      then Harness.fail "it does")

let () =
  Harness.test "`Self.Item` outside a trait and an impl of one is an error" (fun () ->
      expect_one_diagnostic Fixtures.Interface.method_returning_self_item
        "types.unknown_associated_type");
  Harness.test "a generic parameter is not a bound" (fun () ->
      expect_one_diagnostic Fixtures.Interface.generic_bounded_by_another_generic
        "types.not_a_trait");
  Harness.test "`Self` in a capability is an error" (fun () ->
      expect_one_diagnostic Fixtures.Interface.capability_method_taking_self_type
        "types.misplaced_self_type");
  Harness.test "`Self` in a function that is not a method is an error" (fun () ->
      expect_one_diagnostic "fn f(value: Self) {}\n" "types.misplaced_self_type");
  Harness.test "a trait is not the head of a method" (fun () ->
      expect_one_diagnostic Fixtures.Interface.method_headed_by_a_trait "types.not_a_type");
  Harness.test "a capability parameter is not a type" (fun () ->
      expect_one_diagnostic "fn f(value: Granted, visit: (fn() uses generic Granted)) {}\n"
        "resolve.unknown_name");
  Harness.test "a method of an unknown type keeps its head's generic parameters" (fun () ->
      expect_one_diagnostic Fixtures.Interface.method_of_an_unknown_generic_type
        "resolve.unknown_name")

let () =
  Harness.test "every definition the compiler names is in the standard library" (fun () ->
      let packages = Support.setup [] in
      let declared =
        List.map
          (fun (declaration : Names.declaration) -> declaration.key.path)
          ((Support.make_names packages).list_package_declarations Path.standard_package)
      in
      List.iter
        (fun path ->
          if not (List.exists (Path.equal path) declared) then
            Harness.fail "the standard library has no `%s`" (Path.show path))
        (List.map Well_known.make_path Well_known.For_testing.all
        @ List.map Well_known.make_builtin_capability_path Language.Builtin_capability.all));
  Harness.test "every member the compiler names is in the standard library" (fun () ->
      let interface = make_interface (Support.setup []) in
      let find_shape path =
        Option.map
          (fun (type_interface : Types.type_interface) -> type_interface.shape)
          (Interface.Definition.find_type_interface interface path)
      in
      let find_variant_fields variant =
        match find_shape (Well_known.make_variant_type_path variant) with
        | Some (Sum variants) ->
            Option.map
              (fun (declared : Types.variant) -> Option.value declared.fields ~default:[])
              (List.find_opt
                 (fun (declared : Types.variant) ->
                   declared.variant_name = Well_known.show_variant variant)
                 variants)
        | _ -> None
      in
      List.iter
        (fun method_ ->
          let path = Well_known.make_method_path method_ in
          if Option.is_none (Interface.Definition.find_declared_signature interface path) then
            Harness.fail "the standard library has no `%s`" (Path.show path))
        Well_known.For_testing.all_methods;
      List.iter
        (fun (associated, owner) ->
          let trait = Well_known.make_path owner and name = Well_known.show_associated associated in
          let is_declared (declared : Types.associated_type) = declared.associated_name = name in
          match Interface.Definition.find_trait_interface interface trait with
          | Some declared when List.exists is_declared declared.associated_types -> ()
          | _ -> Harness.fail "`%s` has no associated type `%s`" (Path.show trait) name)
        Well_known.For_testing.all_associated_types;
      List.iter
        (fun variant ->
          if Option.is_none (find_variant_fields variant) then
            Harness.fail "`%s` has no variant `%s`"
              (Path.show (Well_known.make_variant_type_path variant))
              (Well_known.show_variant variant))
        Well_known.For_testing.all_variants;
      List.iter
        (fun (field, (owner : Well_known.For_testing.field_owner)) ->
          let name = Well_known.show_field field in
          let fields =
            match owner with
            | Record record -> (
                match find_shape (Well_known.make_path record) with
                | Some (Record fields) -> Some fields
                | _ -> None)
            | Variant variant -> find_variant_fields variant
          in
          let is_declared (declared : Types.field) = declared.field_name = name in
          if not (Option.fold ~none:false ~some:(List.exists is_declared) fields) then
            Harness.fail "the standard library has no field `%s`" name)
        Well_known.For_testing.all_fields);
  Harness.test "a well-known definition is found by its path" (fun () ->
      List.iter
        (fun known ->
          if Well_known.of_path (Well_known.make_path known) <> Some known then
            Harness.fail "`%s` is not found by its path" (Path.show (Well_known.make_path known)))
        Well_known.For_testing.all;
      List.iter
        (fun method_ ->
          if Well_known.find_method (Well_known.make_method_path method_) <> Some method_ then
            Harness.fail "`%s` is not found by its path"
              (Path.show (Well_known.make_method_path method_)))
        Well_known.For_testing.all_methods;
      List.iter
        (fun builtin_capability ->
          let path = Well_known.make_builtin_capability_path builtin_capability in
          if Well_known.find_builtin_capability path <> Some builtin_capability then
            Harness.fail "`%s` is not found by its path" (Path.show path))
        Language.Builtin_capability.all)

let () =
  List.iter
    (fun (error, container, fixture, parser_code) ->
      Harness.test
        (Printf.sprintf "%s leaves %s unelaborated, and the other definitions are checked" error
           container) (fun () ->
          let database = Support.make_database (Support.setup [ ("app.main", fixture) ]) in
          match
            List.sort compare
              (Support.list_codes
                 (Database.For_testing.list_diagnostics [ Parse; Interface ] database
                    (Support.parse_file "app.main")))
          with
          | [ first; "types.arity" ] when first = parser_code -> ()
          | codes -> Harness.fail "reported [%s]" (String.concat "; " codes)))
    [
      ( "a cost bound that is not a literal in an impl's associated type",
        "the impl",
        Fixtures.Interface.impl_associated_type_with_a_cost_bound_that_is_not_a_literal,
        "parser.function_type_cost_bound" );
      ( "a named input of a function type in an impl's associated type",
        "the impl",
        Fixtures.Interface.impl_associated_type_naming_a_function_type_input,
        "parser.function_type_names" );
      ( "a cost bound that is not a literal in a law's parameter",
        "the trait",
        Fixtures.Interface.trait_law_parameter_with_a_cost_bound_that_is_not_a_literal,
        "parser.function_type_cost_bound" );
      ( "a named input of a function type in a law's parameter",
        "the trait",
        Fixtures.Interface.trait_law_parameter_naming_a_function_type_input,
        "parser.function_type_names" );
    ];
  Harness.test "a function type's modifies validates parts like a function signature" (fun () ->
      let check_one text expected_code =
        let database = Support.make_database (Support.setup [ ("app.main", text) ]) in
        match
          Support.list_codes
            (Database.For_testing.list_diagnostics [ Parse; Resolve; Interface ] database
               (Support.parse_file "app.main"))
        with
        | [ code ] when code = expected_code -> ()
        | codes -> Harness.fail "expected [%s], got [%s]" expected_code (String.concat "; " codes)
      in
      check_one "type State(a: Int64, b: Int64)\nfn f(step: (fn(s: State) modifies s.a)) {}\n"
        "types.read_only_part";
      check_one "type State(a: Int64, b: Int64)\nfn f(step: (fn(s: mut State) modifies s)) {}\n"
        "types.not_a_field_path";
      check_one
        "type State(a: Int64, b: Int64)\nfn f(step: (fn(s: mut State) modifies s.missing)) {}\n"
        "types.unknown_member";
      check_one
        "type State(a: Int64, b: Int64)\nfn f(step: (fn(s: mut State) modifies s.a[..])) {}\n"
        "types.not_a_field_path";
      check_one
        "type State(a: Int64, b: Int64)\ntype Runner(step: (fn(s: mut State) modifies s.missing))\n"
        "types.unknown_member";
      check_one
        "type State(a: Int64, b: Int64)\n\
         trait Stepper {\n\
        \  fn run(self, s: mut State, f: (fn(s: mut State) modifies s.a))\n\
         }\n\
         type Box()\n\
         impl Stepper for Box {\n\
        \  fn run(self, s: mut State, f: (fn(s: mut State) modifies s.b)) {}\n\
         }\n"
        "types.signature_mismatch")

let () =
  let expect_accepted name text =
    Harness.test name (fun () -> expect_no_diagnostics [ ("app.main", text) ])
  in
  let expect_rejected name text ~says =
    Harness.test name (fun () -> expect_one_diagnostic text "types.cannot_derive" ~says)
  in
  expect_accepted "a wrapper that holds its type parameter derives `ViewByValue`"
    "type Tagged[Value](value: Value, tag: UInt8)\n  derives ViewByValue\n";
  expect_accepted "a header whose fields keep their layout in a view derives `ViewByValue`"
    "type Rope(pieces: List[String], length: UInt64, first: Option[String])\n\
    \  derives ViewByValue\n";
  expect_accepted "a header with an `indirect` variant derives `ViewByValue`"
    "type Chain =\n  | End\n  | indirect Link(label: String, next: Chain)\n  derives ViewByValue\n";
  expect_accepted "a header whose field nests a wrapper in a wrapper derives `ViewByValue`"
    "type Label(text: Option[Option[String]])\n  derives ViewByValue\n";
  expect_rejected "an opaque type that holds its type parameter directly cannot be a wrapper"
    "public opaque type Tagged[Value](value: Value)\n  derives ViewByValue\n"
    ~says:"other packages cannot see the hidden field";
  expect_rejected "a wrapper cannot hold a field that is neither its parameter nor `Plain`"
    "type Tagged[Value](value: Value, label: String)\n  derives ViewByValue\n"
    ~says:"The field `label` has the type `String`";
  expect_rejected "a header cannot hold a field whose view is a pointer"
    "type Point(x: Int64, y: Int64, z: Int64)\n\
     type Path(points: List[Point], last: Point)\n\
     type Shape(path: Path)\n\
    \  derives ViewByValue\n"
    ~says:"whose view is a pointer rather than a copy";
  expect_rejected "a wrapper with an `indirect` variant cannot derive `ViewByValue`"
    "type Boxed[Value] =\n  | Empty\n  | indirect Held(value: Value)\n  derives ViewByValue\n"
    ~says:"The variant `Held` is `indirect`"

let () =
  let set_up_join app_text =
    Support.setup
      ~dependencies:[ ("app", "lib") ]
      [
        ("lib.join", "public trait Join[Left, Right] {}\n");
        ("app.main", "use lib.join\n\ntype Local(count: Int64)\n\n" ^ app_text);
      ]
  in
  let find_join packages type_ arguments =
    Interface.Impls.find_evidence (make_interface packages)
      ~list_bounds:Interface.Impls.list_no_bounds type_
      {
        trait = Top { module_ = Support.parse_module "lib.join"; name = "Join" };
        trait_arguments = List.map (fun argument -> Types.Type argument) arguments;
        associated = [];
      }
  in
  let local = Types.make_named (app "Local") [] in
  Harness.test "an impl that breaks the location rule implements nothing" (fun () ->
      let packages = set_up_join "impl join.Join[Element, Int64] for Option[Element] {}\n" in
      if Option.is_some (find_join packages (option local) [ local; int64 ]) then
        Harness.fail "found an impl");
  Harness.test "an impl placed by a trait argument is found through that argument" (fun () ->
      let packages = set_up_join "impl join.Join[Local, Element] for Option[Element] {}\n" in
      if Option.is_none (find_join packages (option int64) [ local; int64 ]) then
        Harness.fail "no impl");
  Harness.test "an impl placed by a trait argument is not found while that argument is unknown"
    (fun () ->
      let packages =
        set_up_join
          "type Other(count: Int64)\n\nimpl join.Join[Local, Element] for Option[Element] {}\n"
      in
      let other = Types.make_named (app "Other") [] in
      if Option.is_some (find_join packages (option other) [ Types.Variable 0; other ]) then
        Harness.fail "found an impl");
  Harness.test "an impl method must match its trait's proof modifier" (fun () ->
      expect_one_diagnostic Fixtures.Interface.impl_method_missing_proof_modifier
        "types.signature_mismatch"
        ~says:
          "`measure` must have the signature `proof fn measure(self) -> Int64` that `Measure` \
           declares.")
