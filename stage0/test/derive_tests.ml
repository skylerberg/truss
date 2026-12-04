let check packages =
  Database.For_testing.list_diagnostics [ Resolve; Derive; Interface ]
    (Support.make_database packages)

let expect_one_diagnostic = Support.expect_one_diagnostic ~check
let expect_no_diagnostics = Support.expect_no_diagnostics ~check
let expect_codes = Support.expect_codes ~check

let check_bodies packages =
  Database.For_testing.list_diagnostics
    [ Resolve; Derive; Interface; Infer ]
    (Support.make_database packages)

let () =
  Harness.test "only a record derives Default" (fun () ->
      expect_one_diagnostic Fixtures.Derive.variant_type_deriving_default "types.cannot_derive";
      expect_no_diagnostics [ ("app.main", "type Point(x: Int64, y: Int64)\n  derives Default\n") ]);
  Harness.test "a rejected derive generates no impl, so no field is checked for it" (fun () ->
      expect_one_diagnostic Fixtures.Derive.variant_with_an_opaque_field_deriving_default
        "types.cannot_derive" ~says:"only a record can derive it");
  Harness.test "deriving Deserialize rejects a type with an invariant" (fun () ->
      expect_one_diagnostic Fixtures.Derive.deserialize_of_bounds_with_an_invariant
        "types.cannot_derive");
  Harness.test "deriving Ordered needs Equal derived too" (fun () ->
      expect_one_diagnostic "type Point(x: Int64)\n  derives Ordered\n" "types.cannot_derive"
        ~says:"needs `Equal` to be derived too");
  Harness.test "a derived Hash writes tiebreak, so a map key needs no Ordered" (fun () ->
      Support.expect_no_diagnostics ~check:check_bodies
        [
          ( "app.main",
            "type Suit =\n\
            \  | Clubs\n\
            \  | Hearts(rank: Int64)\n\
            \  derives Equal, Hash\n\n\
             fn order(first: Suit, second: Suit) -> Ordering {\n\
            \  first.tiebreak(second)\n\
             }\n\n\
             fn count(table: Map[Suit, Int64]) -> UInt64 {\n\
            \  table.length()\n\
             }\n" );
        ]);
  Harness.test "a derived method's type parameter cannot shadow a type of its module" (fun () ->
      Support.expect_no_diagnostics ~check:check_bodies
        [
          ( "app.main",
            "use standard.serialization\n\n\
             type Sink(name: String)\n\n\
             type Source(name: String)\n\n\
             type Point(x: Int64, y: Int64)\n\
            \  derives serialization.Serialize, serialization.Deserialize\n" );
        ]);
  Harness.test "a type derives each trait once" (fun () ->
      expect_one_diagnostic "type Point(x: Int64) derives Equal, Equal\n" "types.repeated_derive"
        ~says:"The type already derives `Equal`.");
  Harness.test "only some traits can be derived" (fun () ->
      expect_one_diagnostic "type P()\n  derives Display\n" "types.not_derivable");
  Harness.test "a type cannot be derived" (fun () ->
      expect_one_diagnostic "type Point(x: Int64)\n  derives Int64\n" "types.not_derivable");
  Harness.test "a type parameter cannot be derived" (fun () ->
      expect_one_diagnostic "type Box[Value](value: Value)\n  derives Value\n" "types.not_derivable");
  Harness.test "an unknown name in derives is reported once, by resolution" (fun () ->
      expect_one_diagnostic "type Point(x: Int64)\n  derives Missing\n" "resolve.unknown_name");
  Harness.test "a trait with a written impl cannot be derived too" (fun () ->
      expect_one_diagnostic Fixtures.Derive.equal_derived_and_written "types.cannot_derive"
        ~says:"The type already has a written `impl` of `Equal`");
  Harness.test "a derived Ordered needs a derived Equal, not a written one" (fun () ->
      expect_codes Fixtures.Derive.equal_written_and_ordered_derived
        [ "types.cannot_derive"; "types.cannot_derive" ]);
  Harness.test "a redefined type reports the errors of its derives clause" (fun () ->
      expect_codes Fixtures.Derive.redefined_type_deriving_iterable
        [ "resolve.duplicate_definition"; "types.not_derivable" ]);
  Harness.test "a redefined type's derives clause derives nothing for the first definition"
    (fun () ->
      Support.expect_codes ~check:check_bodies Fixtures.Derive.redefined_type_deriving_equal
        [ "resolve.duplicate_definition"; "types.no_impl" ])

let () =
  let expect_fine text = Support.expect_no_diagnostics ~check:check_bodies [ ("app.main", text) ] in
  Harness.test "a tuple type's derived Default gives a field its written default" (fun () ->
      expect_fine Fixtures.Derive.tuple_type_deriving_default_with_a_written_default_for_an_enum);
  Harness.test "a tuple type's derived Deserialize gives a leading field its written default"
    (fun () -> expect_fine Fixtures.Derive.tuple_type_deriving_deserialize_with_a_leading_default);
  Harness.test "a derived Deserialize builds a variant written with an empty field list" (fun () ->
      expect_fine Fixtures.Derive.variant_with_an_empty_field_list_deriving_deserialize);
  Harness.test "deriving Hash beside a written Encode is rejected, since Hash derives Encode"
    (fun () ->
      Support.expect_one_diagnostic ~check:check_bodies
        Fixtures.Derive.derived_hash_beside_a_written_encode "types.cannot_derive")
