let make ?(notes = []) code location message =
  { Description.code = Types code; severity = Error; location; message; notes }

let say text : _ Description.piece list = [ Text text ]
let show_count = Diagnostic.show_count

let show_owner = function
  | Inference.Variant_name name -> name
  | Type_named type_ -> Types.show type_

let show_names names = String.concat ", " (List.map (fun name -> "`" ^ name ^ "`") names)

let show_shown = function
  | Inference.Some_integer -> "an integer"
  | Some_float -> "a float"
  | Exactly type_ -> "`" ^ Types.show type_ ^ "`"

let show_shown_capitalized shown = String.capitalize_ascii (show_shown shown)
let show_mode_keyword : Language.Mode.t -> string = function Mut -> "mut" | Own | Read -> "own"
let show_mutation = function Inference.Assignment -> "assigned" | Passed_mut -> "passed `mut`"

let code_of_mutation : Inference.mutation -> Diagnostic.Code.types = function
  | Assignment -> Not_assignable
  | Passed_mut -> Wrong_mode

let show_trait_name (trait : Path.t) =
  match trait with Top { name; _ } -> name | path -> Path.show path

let show_declaration : Path.t -> string = function
  | Method { owner; name } -> Path.show_name owner ^ "." ^ name
  | path -> Path.show_name path

let write_bracket_remedy declared_on ~is_type =
  Printf.sprintf "Give `%s` its %s in brackets." (show_declaration declared_on)
    (if is_type then "type arguments" else "arguments")

let write_impl_need = function
  | Some { Inference.needing; condition } ->
      Printf.sprintf " Its impl needs `%s: %s`." (Types.show needing) (Types.show_trait condition)
  | None -> ""

let show_cost_callee = function
  | Inference.Function_parameter name -> name
  | Bound_method { self_type; method_ } -> Printf.sprintf "%s.%s" (Types.show self_type) method_
  | Unknown_callee -> "..."

let show_cost_operand { Inference.cost_function; callee } =
  Printf.sprintf "%s(%s)" (Language.Metric.show cost_function) (show_cost_callee callee)

let describe_associated (type_ : Types.ty) =
  match type_ with
  | Projection { base; trait; name } ->
      Printf.sprintf "the `%s` of `%s` under `%s`" name (Types.show base)
        (Types.show_trait { trait with associated = [] })
  | type_ -> Printf.sprintf "`%s`" (Types.show type_)

let explain_decision (site : Inference.decision_site) ~name ~decided =
  let took where =
    name @ [ Description.Text (Printf.sprintf " took its default type, `%s`, %s." decided where) ]
  in
  let needs user =
    (Description.Text (user ^ " needs the type of ") :: name)
    @ (Description.Text ", so " :: name)
    @ [ Text (Printf.sprintf " takes its default type `%s` here." decided) ]
  in
  let is_decided prefix =
    (Description.Text prefix :: name) @ [ Text (Printf.sprintf " is `%s`." decided) ]
  in
  match site with
  | Use ->
      ( is_decided "An earlier statement decided that the type of ",
        is_decided "This statement decides that the type of " )
  | Statement_end -> (took "at an earlier statement", needs "This statement")
  | Actual_head ->
      ( took "where the type of an earlier value was needed",
        (Description.Text "The type of this value is needed here, so " :: name)
        @ [ Text (Printf.sprintf " takes its default type `%s`." decided) ] )
  | Method_call -> (took "at an earlier method call", needs "Method lookup")

let describe_mismatch : Inference.mismatch -> Diagnostic.Code.types * string = function
  | Expected { expected; actual; holds_view } ->
      let advice =
        if holds_view then
          " The value holds a view where an owned value is expected, and a view converts to no \
           owned value. Where the viewed place is given, copy it with `copy()`."
        else ""
      in
      ( Mismatch,
        Printf.sprintf "Expected %s, found %s.%s" (show_shown expected) (show_shown actual) advice
      )
  | Loop_element { element; annotated } ->
      ( Mismatch,
        Printf.sprintf "Each element of this loop is %s, not %s." (show_shown element)
          (show_shown annotated) )
  | Lambda_parameter_type { passed; annotated } ->
      ( Mismatch,
        Printf.sprintf "This lambda's function type gives this parameter %s, not %s."
          (show_shown passed) (show_shown annotated) )
  | Mismatched_integers { left; right } ->
      ( Mismatched_integers,
        Printf.sprintf
          "Integer types never convert implicitly: this compares or combines `%s` with `%s`."
          (Types.show left) (Types.show right) )
  | Unsatisfied_bound { of_type; subject; bound; unmet; impl_need } ->
      let needs =
        Printf.sprintf "%s needs `%s: %s`"
          (match of_type with
          | Some type_ -> Printf.sprintf "`%s`" (Types.show type_)
          | None -> "This")
          (Types.show subject) (Types.show_trait bound)
      in
      ( Unsatisfied_bound,
        (match unmet with
          | Does_not_hold_for_view ->
              needs
              ^ ", which does not hold: a view implements a trait only where an `impl` that \
                 forwards each method to its viewed type would be accepted. A view passes to no \
                 `own` or `mut` parameter of its viewed type, and it must implement each trait \
                 that the trait requires."
          | Does_not_hold -> needs ^ ", which does not hold."
          | Associated_differs { name; found } ->
              Printf.sprintf "%s, and its `%s` is `%s`." needs name (Types.show found))
        ^ write_impl_need impl_need )

let describe_undetermined at = function
  | Inference.Binding_type ->
      [
        Description.Text "The type of `";
        Build.quote at;
        Text "` cannot be inferred from this statement alone. Declare `";
        Build.quote at;
        Text "` with a type.";
      ]
  | Generic_argument { parameter; is_type; declared_on } ->
      say
        (Printf.sprintf "Nothing here determines `%s`, %s of `%s`. %s" parameter
           (if is_type then "a type parameter" else "a value parameter")
           (show_declaration declared_on)
           (write_bracket_remedy declared_on ~is_type))
  | List_element ->
      [
        Text "Nothing here determines the element type of `";
        Build.quote at;
        Text "`. Bind the list with a typed `let`, such as `let names: List[String] = []`.";
      ]
  | Map_entries ->
      [
        Text "Nothing here determines the key and value types of `";
        Build.quote at;
        Text "`. Bind the map with a typed `let`, such as `let ages: Map[String, UInt8] = [:]`.";
      ]
  | Lambda_parameter ->
      [
        Text "The type of `";
        Build.quote at;
        Text "` cannot be inferred from where this lambda is used. Declare `";
        Build.quote at;
        Text "` with a type.";
      ]

let show_construct = function
  | Inference.Unreachable_expression -> "`unreachable`"
  | Break_expression -> "`break`"
  | Continue_expression -> "`continue`"
  | Return_expression -> "`return`"
  | Try_expression -> "`?`"
  | Var_binding -> "A `var`"
  | For_statement -> "A `for` loop"
  | While_statement -> "A `while` loop"
  | Concurrent_block -> "A `concurrent` block"
  | Parallel_block -> "A `parallel` block"

let show_integer_subject = function
  | Inference.Potential -> "A `potential`"
  | Decreases_measure -> "A `decreases` measure"
  | Cost_bound -> "A cost bound"
  | Log_argument -> "An argument of `log`"
  | Power_argument -> "An argument of `power`"

let name_recipient = function
  | Inference.Named_parameter name -> Printf.sprintf "`%s`" name
  | Function_value -> "The function value"

let show_method_owner = function
  | Inference.Type_owner { type_; _ } -> Types.show type_
  | Named_owner name -> name
  | Path_owner path -> Path.show path

let write_labeled_form form =
  Description.Text "("
  :: List.concat
       (List.mapi
          (fun index (label, entry) ->
            (if index = 0 then [] else [ Description.Text ", " ])
            @ (match label with Some field -> [ Description.Text (field ^ ": ") ] | None -> [])
            @ [ Build.quote entry ])
          form)
  @ [ Text ")" ]

let make_capability ?(notes = []) code location message : Nodes.description =
  { code = Capabilities code; severity = Error; location; message; notes }

let make_pattern ?(severity = Diagnostic.Error) code location message : Nodes.description =
  { code = Patterns code; severity; location; message; notes = [] }

let capitalize = function
  | Description.Text text :: rest -> Description.Text (String.capitalize_ascii text) :: rest
  | pieces -> pieces

let describe_subject = function
  | Inference.Call origin -> capitalize (Build.describe_call origin)
  | Unmeasured_loop -> [ Text "This loop has no measure, so it" ]
  | Conditionally_measured_loop condition ->
      [
        Text
          (Printf.sprintf "This loop's measure holds only when %s, so the loop"
             (Types.show_condition condition));
      ]
  | Failing_operation -> [ Text "This operation may fail, so it" ]
  | Concurrent_block -> [ Text "This `concurrent` block" ]
  | Concurrent_for_loop -> [ Text "This `concurrent for` loop" ]
  | Implementation -> [ Text "This implementation" ]

let show_alternative = function
  | Inference.Add_decreases -> "give the loop a `decreases` clause"
  | Add_decreases_or_bound type_ ->
      Printf.sprintf "give the loop a `decreases` clause, or bound `%s` by `core.FiniteCursor`"
        (Types.show type_)
  | Add_decreases_or_implement type_ ->
      Printf.sprintf "give the loop a `decreases` clause, or implement `core.FiniteCursor` for `%s`"
        (Types.show type_)

let add_alternative ~sentence_start = function
  | Some alternative when sentence_start ->
      " " ^ String.capitalize_ascii (show_alternative alternative) ^ "."
  | Some alternative -> ", or " ^ show_alternative alternative
  | None -> ""

let value_reason =
  "Its meaning must be a value. A function that fails on some inputs says so with `requires` \
   instead."

let describe_restriction = function
  | Inference.Parallel_branch ->
      ("a `parallel` branch", "Parallel calls of one implementation could race.", true)
  | Parallel_for -> ("a `parallel for`", "Parallel calls of one implementation could race.", true)
  | Proof -> ("a proof", value_reason, true)
  | Specification -> ("a specification", value_reason, true)
  | Law -> ("a law", value_reason, true)
  | Quantifier_body -> ("a quantifier's body", value_reason, true)
  | Constant_expression ->
      ( "a constant expression",
        "It is evaluated when the code is checked, and a check has no capabilities.",
        false )

let show_exceptions = function
  | [] -> ""
  | allowed ->
      " except "
      ^ String.concat " and "
          (List.map
             (fun capability -> Printf.sprintf "`%s`" (Types.show_capability capability))
             allowed)

let show_declaring_clause clause capability =
  match clause with
  | Inference.Own_uses -> Printf.sprintf "`uses %s`" capability
  | Impl_uses -> Printf.sprintf "`uses %s` on the `impl`" capability
  | Associated_capability_set { name; is_defined; is_named } ->
      let set =
        if is_defined then Printf.sprintf "`%s` in the `impl`'s `capability %s`" capability name
        else Printf.sprintf "`capability %s = %s` in the `impl`" name capability
      in
      if is_named then set else Printf.sprintf "%s and `uses Self.%s` on the method" set name

let unreachable = "Earlier arms already match everything this arm matches, so it is never reached."
let is_any (field : Inference.field_witness) = field.witness = Any

let rec show_witness : Inference.witness -> string = function
  | Any -> "_"
  | Boolean value -> if value then "true" else "false"
  | Integers { low; high } ->
      if Z.equal low high then Z.to_string low
      else Printf.sprintf "%s..=%s" (Z.to_string low) (Z.to_string high)
  | Variant { variant; fields = [] } -> variant
  | Record [] -> "()"
  | Variant { variant; fields = [ { witness = Any; _ } ] } -> variant ^ "(_)"
  | Variant { variant; fields } when List.for_all is_any fields -> variant ^ "(..)"
  | Record fields when List.for_all is_any fields -> "_"
  | Variant { variant; fields = [ only ] } ->
      Printf.sprintf "%s(%s)" variant (show_witness only.witness)
  | Record [ only ] -> Printf.sprintf "(%s)" (show_witness only.witness)
  | Variant { variant; fields } -> Printf.sprintf "%s(%s)" variant (show_fields fields)
  | Record fields -> Printf.sprintf "(%s)" (show_fields fields)

and show_fields fields =
  String.concat ", "
    (List.map
       (fun (field : Inference.field_witness) -> field.field ^ ": " ^ show_witness field.witness)
       fields)

let show_row row = String.concat ", " (List.map show_witness row)

let describe : Inference.t -> Nodes.description = function
  | Mismatch { at = origin; mismatch; decision } -> (
      let code, message = describe_mismatch mismatch in
      match decision with
      | None -> make code (Build.at origin) (say message)
      | Some { name; decided; site; decided_at; declares } ->
          let explanation, note =
            explain_decision site
              ~name:[ Text "`"; Build.quote name; Text "`" ]
              ~decided:(Types.show decided)
          in
          make
            ~notes:[ (Build.at decided_at, note) ]
            code (Build.at origin)
            ((Description.Text (message ^ " ") :: explanation)
            @
            if declares then [ Text " Declare `"; Build.quote name; Text "` with a type." ] else []
            ))
  | Integer_for_float { at = origin; wanted; literals } ->
      make Integer_for_float (Build.at origin)
        (Description.Text
           (Printf.sprintf "An integer literal is never a float, and %s is expected here. Write "
              (show_shown wanted))
         :: List.concat
              (List.mapi
                 (fun index (literal, number) ->
                   (if index = 0 then [] else [ Description.Text " and " ])
                   @ [
                       Text "`";
                       Build.quote literal;
                       Text (Printf.sprintf "` as `%s.0`" (Z.to_string number));
                     ])
                 literals)
        @ [ Text "." ])
  | Decided_in_specification { at = origin; local } ->
      make Decided_in_specification (Build.at origin)
        (match local with
        | Some local ->
            [
              Text "A specification cannot decide the type of `";
              Build.quote local;
              Text "`. Declare `";
              Build.quote local;
              Text "` with a type.";
            ]
        | None ->
            say
              "A specification cannot decide a type that code computes with. Give the call its \
               type arguments.")
  | Operator_output { at = origin; found; wanted; impl_need } ->
      make Mismatch (Build.at origin)
        (say
           ((match found with
              | Projection _ ->
                  Printf.sprintf "%s may differ from %s."
                    (String.capitalize_ascii (describe_associated found))
                    (describe_associated wanted)
              | found ->
                  Printf.sprintf "This operator gives `%s`, and %s is expected." (Types.show found)
                    (describe_associated wanted))
           ^ write_impl_need impl_need))
  | Operator_not_implemented { at = origin; subject; trait; impl_need } ->
      make No_impl (Build.at origin)
        (say
           (Printf.sprintf "`%s` does not implement `%s`, so the operator does not apply.%s"
              (Types.show subject) (Types.show_trait trait) (write_impl_need impl_need)))
  | Not_implemented { at = origin; subject; trait; is_iteration; impl_need } ->
      make
        (if is_iteration then Not_iterable else No_impl)
        (Build.at origin)
        (say
           (Printf.sprintf "`%s` does not implement `%s`.%s" (Types.show subject)
              (Types.show_trait trait) (write_impl_need impl_need)))
  | Body_ends_without_value { body; output } ->
      make Mismatch (Build.after body)
        (say (Printf.sprintf "This body must end with a value of type `%s`." (Types.show output)))
  | Last_statement_without_value { statement; output } ->
      make Mismatch (Build.at statement)
        (say (Printf.sprintf "This body must end with a value of type `%s`." (Types.show output)))
  | Not_bit_vector { at = origin; type_ } ->
      make Not_bit_vector (Build.at origin)
        (say
           (Printf.sprintf
              "An assertion `by bit_vector` can name only integers and booleans, and this is a \
               `%s`."
              (Types.show type_)))
  | Argument_count { at = origin; callee; expected; given } ->
      let given_text = show_count given "is" "are" in
      make
        (if given < expected then Missing_argument else Too_many_arguments)
        (Build.at origin)
        (say
           (match callee with
           | Fields_of owner ->
               Printf.sprintf "`%s` has %s, and %s given." (show_owner owner)
                 (show_count expected "field" "fields")
                 (show_count given "argument is" "arguments are")
           | Method_besides_self ->
               Printf.sprintf "This method takes %s besides `self`, and %s given."
                 (show_count expected "argument" "arguments")
                 given_text
           | Plain_function ->
               Printf.sprintf "This function takes %s, and %s given."
                 (show_count expected "argument" "arguments")
                 given_text))
  | Label_in_indirect_call { label } ->
      make Unknown_label (Build.at label)
        (say "A call through a function value passes its arguments by position, without labels.")
  | Not_callable { at = origin; callee } ->
      make Not_callable (Build.at origin)
        (say
           (Printf.sprintf "%s is not a function, so it cannot be called."
              (show_shown_capitalized callee)))
  | Missing_parameter { at = origin; parameter } ->
      make Missing_argument (Build.at origin)
        (say (Printf.sprintf "`%s` is not given, and has no default." parameter))
  | Unknown_variant { at = origin; type_; variant } ->
      make Unknown_variant (Build.at origin)
        (say (Printf.sprintf "`%s` has no variant `%s`." (Types.show type_) variant))
  | Variant_without_fields { at = origin; variant } ->
      make Too_many_arguments (Build.at origin) (say (Printf.sprintf "`%s` has no fields." variant))
  | Not_a_record_construction { at = origin; type_ } ->
      make Not_a_record (Build.at origin)
        (say
           (Printf.sprintf "`%s` is not a record, so it cannot be built this way."
              (Types.show type_)))
  | Opaque_construction { at = origin; type_; boundary } ->
      make Private_field (Build.at origin)
        (say
           (Printf.sprintf "`%s` is opaque, so only its own %s can build it." (Types.show type_)
              (Types.show_field_boundary boundary)))
  | Mut_base_of_with { at = origin } ->
      make Wrong_mode (Build.at origin)
        (say "`with` takes ownership of its base, so the base is passed `own`, not `mut`.")
  | Unknown_label { label; written; owner } ->
      make Unknown_label (Build.at label)
        (say
           (match owner with
           | None -> Printf.sprintf "No parameter is named `%s`." written
           | Some owner -> Printf.sprintf "`%s` has no field `%s`." (show_owner owner) written))
  | Positional_after_labeled { argument } ->
      make Positional_after_labeled (Build.at argument)
        (say
           "A positional argument cannot follow a labeled argument. Label it, or move it before \
            the labeled arguments.")
  | Tuple_argument_out_of_order { argument; owner; filled; field } ->
      make Out_of_order (Build.at argument)
        [
          Text (Printf.sprintf "`%s` is a tuple type, built by position, so `" (show_owner owner));
          Build.quote argument;
          Text
            (Printf.sprintf
               "` here fills the field `%s`. Label it, or move it to the position of `%s`." filled
               field);
        ]
  | Bare_value { argument; owner; fields } ->
      make Missing_label (Build.at argument)
        (say
           (match owner with
           | Pattern_owner { owner; is_tuple_type } ->
               Printf.sprintf
                 "A bare pattern must name a field, since `%s` has %d fields: %s. In parentheses, \
                  fields match by name.%s"
                 (show_owner owner) (List.length fields) (show_names fields)
                 (if is_tuple_type then
                    " A list of patterns without parentheses, after `let`, `var`, or `for`, \
                     matches the fields of this tuple type by position."
                  else "")
           | Construction_owner owner ->
               Printf.sprintf
                 "`%s` has %d fields: %s. Fields have no order, so every argument needs a label, \
                  or a variable with its field's name."
                 (show_owner owner) (List.length fields) (show_names fields)))
  | Repeated_argument { at = origin; name; is_pattern } ->
      make Repeated_argument (Build.at origin)
        (say
           (Printf.sprintf "`%s` is %s more than once." name
              (if is_pattern then "matched" else "given")))
  | Not_an_integer { at = origin; subject; excluded } ->
      make Mismatch (Build.at origin)
        (say
           (Printf.sprintf "%s is an integer, not %s." (show_integer_subject subject)
              (show_shown excluded)))
  | No_method { at = origin; owner; name } ->
      make Unknown_member (Build.at origin)
        (say
           (match owner with
           | Type_owner { type_; list = Some list } ->
               Printf.sprintf
                 "`%s` has no method `%s`, and neither has `%s`, whose methods an `Array` has."
                 (Types.show type_) name (Types.show list)
           | owner -> Printf.sprintf "`%s` has no method `%s`." (show_method_owner owner) name))
  | Counted_not_a_capability { at = origin; written } ->
      make Not_a_capability (Build.at origin)
        (say "`calls` counts the calls of a capability, and `"
        @ [ Build.quote_over written ]
        @ say "` is not one.")
  | Counted_not_a_function { at = origin; name; type_ } ->
      make Not_callable (Build.at origin)
        (say
           (Printf.sprintf "`calls` counts the calls through a function, and `%s` is a `%s`." name
              (Types.show type_)))
  | Counted_neither { at = origin; name } ->
      make Not_callable (Build.at origin)
        (say
           (Printf.sprintf
              "`calls` counts the calls of a capability or through a function parameter, and `%s` \
               is neither."
              name))
  | Cost_of_other_metric { at = origin; operand; bounded } ->
      let bounded = Language.Metric.show bounded in
      make Cost_of_other_resource (Build.at origin)
        (say
           (Printf.sprintf
              "`%s` bounds the `%s` of one call, not its `%s`, which this clause bounds. Write \
               `%s(%s)`."
              (show_cost_operand operand)
              (Language.Metric.show operand.cost_function)
              bounded bounded (show_cost_callee operand.callee)))
  | Cost_of_calls { at = origin; operand } ->
      make Cost_of_other_resource (Build.at origin)
        (say
           (Printf.sprintf
              "`%s` bounds the `%s` of one call, not the calls it makes, which this clause counts."
              (show_cost_operand operand)
              (Language.Metric.show operand.cost_function)))
  | Upper_bound_in_exact_bound { at = origin; operand } ->
      make Upper_bound_in_exact_bound (Build.at origin)
        (say
           (Printf.sprintf
              "`%s` is an upper bound on one call, and a call may spend less, so an exact amount \
               that names it would be false for that call. State this bound with `<=` or `O(...)`."
              (show_cost_operand operand)))
  | Unbounded_time { clause; condition } ->
      let shown = Types.show_condition condition in
      make Unbounded_time (Build.at clause)
        (say
           (Printf.sprintf
              "This function uses `RunForever unless %s`, so it may run forever where the \
               condition does not hold, and a `time` clause bounds it only `when` a condition that \
               implies `%s`."
              shown shown))
  | Clause_never_holds { at = origin } ->
      make Decided_condition (Build.at origin)
        (say
           "This clause's condition never holds where it is written, so the clause would bind \
            nothing. Remove the clause, or name a type parameter in its condition.")
  | Constant_out_of_range { at = origin; constant; type_; low; high } ->
      make Constant_overflow (Build.at origin)
        (say
           (Printf.sprintf "This is %s, which does not fit in `%s`, which holds %s to %s."
              (Z.to_string constant) (Types.show type_) (Z.to_string low) (Z.to_string high)))
  | Division_by_zero { at = origin } ->
      make Constant_overflow (Build.at origin) (say "This divides by zero.")
  | Not_constant { at = origin } ->
      make Not_constant (Build.at origin)
        (say
           "A constant expression is evaluated once, when the code is checked, before any variable \
            or parameter has a value. It is made of literals, constants, operators, calls, \
            quantifiers over ranges and collections, and the records, variants, collections, and \
            strings built from them. Move this into a function, and call the function here.")
  | Condition_names_parameter { at = origin } ->
      make Condition_names_parameter (Build.at origin)
        (say
           "An assertion `by evaluation` is evaluated once, when the code is checked, so its \
            condition cannot mention a type parameter or a value parameter of the code around it.")
  | Constant_not_data { at = origin; part } ->
      make Constant_not_data (Build.at origin)
        (say
           (Printf.sprintf
              "A constant is stored in the compiled program as data, so this value cannot %s."
              (match part with
              | Function_type -> "be or hold a function"
              | Handle -> "be or hold a handle"
              | Shared_state ->
                  "be or hold state that tasks share: every use of the constant would share one \
                   mutable value"
              | Type_parameter ->
                  "have a type that names a type parameter, which an instantiation could make a \
                   function, a handle, or state that tasks share")))
  | Hidden_in_public_clause { at = origin; name; hidden } ->
      let hidden = Path.show hidden in
      make Private_in_public (Build.at origin)
        (say
           (Printf.sprintf
              "Other packages can call `%s`, so the proofs of its callers there read this clause, \
               and those packages cannot see `%s`. Make `%s` public, or state the clause with \
               functions and constants that are public."
              name hidden hidden))
  | Float_too_large { at = origin; target } ->
      make Literal_out_of_range (Build.at origin)
        (say
           (Printf.sprintf "This literal is too large for %s; it would round to infinity."
              (show_shown target)))
  | Runs_in_formula { at = origin; construct } ->
      make Not_in_specification (Build.at origin)
        (say
           (Printf.sprintf
              "%s runs, so it cannot be part of a specification, a proof, or a quantifier's body, \
               which the prover reads as formulas: they are built from `let`, `if`, `match`, and \
               calls."
              (show_construct construct)))
  | Self_outside_method { at = origin } ->
      make Not_a_value (Build.at origin)
        (say "`self` is a method's receiver, and this is not a method that takes one.")
  | Self_type_as_value { at = origin } ->
      make Not_a_value (Build.at origin)
        (say "`Self` is a type. Build a value of it, or call one of its methods.")
  | Quantifier_over_type_in_code { at = origin; quantifier } ->
      let keyword = match quantifier with Forall -> "forall" | Exists -> "exists" in
      make Specification_only (Build.at origin)
        (say
           (Printf.sprintf
              "`%s` over a whole type cannot run, so it is only for specifications and the bodies \
               of functions for specifications only. Quantify over a range or a collection, as in \
               `%s i in 0..count => ...`."
              keyword keyword))
  | Static_method_as_value { at = origin; name } ->
      make Not_a_value (Build.at origin)
        (say (Printf.sprintf "`%s` is a method; call it with `(...)`." name))
  | Method_with_type_arguments_as_value { at = origin } ->
      make Not_a_value (Build.at origin)
        (say "A method with type arguments is called: write `(...)` after it.")
  | String_indexed { at = origin } ->
      make Not_indexable (Build.at origin)
        (say "Strings cannot be indexed: say which you mean with `bytes()` or `characters()`.")
  | Not_sliceable { at = origin; base } ->
      make Not_indexable (Build.at origin)
        (say
           (Printf.sprintf "%s has no ranges: only a `List` and an `Array` have."
              (show_shown_capitalized base)))
  | Not_indexable { at = origin; base } ->
      make Not_indexable (Build.at origin)
        (say (Printf.sprintf "%s cannot be indexed." (show_shown_capitalized base)))
  | Several_indexes { at = origin } ->
      make Not_indexable (Build.at origin) (say "An index is one value.")
  | Parameter_with_arguments { at = origin; name } ->
      make Arity (Build.at origin)
        (say (Printf.sprintf "`%s` is a generic parameter, which takes no arguments." name))
  | Type_arity { at = origin; type_path; expected; given } ->
      make Arity (Build.at origin)
        (say
           (Printf.sprintf "`%s` takes %s, and %s given."
              (Types.show (Named { path = type_path; arguments = [] }))
              (show_count expected "argument" "arguments")
              (show_count given "is" "are")))
  | Not_a_type_argument { at = origin } ->
      make Not_a_type (Build.at origin) (say "A type argument is a type, or a `UInt64` value.")
  | Hidden_member { at = origin; hidden; visibility } ->
      make Member_not_visible (Build.at origin) (say (Build.write_hidden hidden visibility))
  | Old_arity { at = origin; given } ->
      make
        (if given = 0 then Missing_argument else Too_many_arguments)
        (Build.at origin)
        (say "`old` takes one value: `old(value)`.")
  | Final_misused { at = origin } ->
      make Not_callable (Build.at origin)
        (say
           "`final` takes the part that a lending method lends: `final(result)` is that part as \
            the caller left it.")
  | Identical_arity { at = origin; given } ->
      make
        (if given < 2 then Missing_argument else Too_many_arguments)
        (Build.at origin)
        (say "`identical` takes two values of one type.")
  | Not_a_function_or_type { at = origin; name } ->
      make Not_callable (Build.at origin)
        (say (Printf.sprintf "`%s` is not a function or a type, so it cannot be called." name))
  | Callback_ensures_in_code { at = origin; name } ->
      make Specification_only (Build.at origin)
        (say
           (Printf.sprintf
              "`%s.ensures` names the postcondition of the function passed for `%s`, so it appears \
               only in specifications."
              name name))
  | Callback_ensures_label { at = origin; name } ->
      make Unknown_label (Build.at origin)
        (say
           (Printf.sprintf
              "`%s.ensures` takes its arguments by position, as a call through `%s` does." name name))
  | Callback_ensures_arity { at = origin; name; inputs; has_result; given } ->
      let shape =
        List.concat_map
          (fun (mode : Language.Mode.t) ->
            match mode with
            | Mut -> [ "its value at entry"; "its value at exit" ]
            | Read | Own -> [ "an input" ])
          inputs
        @ if has_result then [ "the result" ] else []
      in
      let expected = List.length shape in
      make
        (if given < expected then Missing_argument else Too_many_arguments)
        (Build.at origin)
        (say
           (Printf.sprintf "`%s.ensures` takes %d %s: %s." name expected
              (if expected = 1 then "argument" else "arguments")
              (if shape = [] then "none" else String.concat ", " shape)))
  | Ensures_of_non_parameter { at = origin; name } ->
      make Not_callable (Build.at origin)
        (say
           (Printf.sprintf
              "`%s` is not a parameter of this definition, and `.ensures` names the postcondition \
               of the function passed for a function parameter, as in `transform.ensures(value, \
               output)`."
              name))
  | Ensures_without_function { at = origin; base } ->
      make Not_callable (Build.at origin)
        (say
           (Printf.sprintf
              "`.ensures` follows a function parameter, as in `transform.ensures(value, output)`, \
               and this is %s."
              (show_shown base)))
  | Cost_operand_not_callee { at = origin; metric; operand } ->
      let cost_function = Language.Metric.show metric in
      make Not_callable (Build.at origin)
        (say
           (Printf.sprintf
              "`%s` takes a function parameter, as in `%s(visit)`, or a method of a bound, as in \
               `%s(Element.equal)`, and %s."
              cost_function cost_function cost_function
              (match operand with
              | Operand_is_neither -> "its operand is neither"
              | Local_of_type { name; type_ } ->
                  Printf.sprintf "`%s` is a `%s`" name (Types.show type_)
              | Name_is_neither name -> Printf.sprintf "`%s` is neither" name)))
  | No_bound_method { at = origin; type_; name } ->
      make Unknown_member (Build.at origin)
        (say
           (Printf.sprintf "`%s` has no method `%s`: no trait that bounds it declares one."
              (Types.show type_) name))
  | Ambiguous_cost_method { at = origin; type_; name; metric } ->
      make Ambiguous_method (Build.at origin)
        (say
           (Printf.sprintf
              "`%s` has more than one trait declaring `%s`, so `%s` cannot tell which one is meant."
              (Types.show type_) name (Language.Metric.show metric)))
  | New_on_literal_type { at = origin; type_; literal } ->
      let literal = match literal with Empty_list -> "[]" | Empty_map -> "[:]" in
      make Unknown_member (Build.at origin)
        (say
           (Printf.sprintf "`%s` has no method `new`. The literal `%s` is an empty `%s`."
              (Types.show type_) literal (Types.show type_)))
  | Ambiguous_static_method { at = origin; type_; name; traits } ->
      make Ambiguous_method (Build.at origin)
        (say
           (Printf.sprintf
              "More than one trait gives `%s` a method `%s`: %s. Call it through the trait to say \
               which."
              (Types.show type_) name
              (String.concat ", "
                 (List.map (fun trait -> "`" ^ Types.show_trait trait ^ "`") traits))))
  | Trait_arity { at = origin; trait; expected; given } ->
      make Arity (Build.at origin)
        (say
           (Printf.sprintf "`%s` takes %s, and %s given." (Types.show_trait trait)
              (show_count expected "type argument" "type arguments")
              (show_count given "is" "are")))
  | Receiver_missing_in_full_call { at = origin } ->
      make Missing_argument (Build.at origin)
        (say "A method written in full takes its receiver as its first argument, without a label.")
  | Wrong_receiver { at = origin; name; wanted; expected } ->
      let show_mode mode = "`" ^ Language.Mode.show_prefix mode ^ "self`" in
      let show_expected = function None -> "no `self`" | Some mode -> show_mode mode in
      make Wrong_receiver (Build.at origin)
        (say
           (Printf.sprintf "`%s` takes %s, not %s." name (show_expected expected) (show_mode wanted)))
  | Missing_receiver_mode { receiver; name } ->
      make Missing_mode (Build.at receiver)
        (say
           (Printf.sprintf "`%s` takes `mut self`, so the call site passes its receiver `mut`." name))
  | Ambiguous_method_call { at = origin; type_; name } ->
      make Ambiguous_method (Build.at origin)
        (say
           (Printf.sprintf
              "More than one trait gives `%s` a method `%s`. Write the call in full to say which."
              (Types.show type_) name))
  | Index_not_mutable { at = origin; by; self_type; assigns } ->
      make (code_of_mutation by) (Build.at origin)
        (say
           (Printf.sprintf
              "An element of `%s` cannot be mutated in place: `%s` implements `core.Index`, which \
               returns a view of an element, and not `core.IndexMut`.%s"
              (Types.show self_type) (Types.show self_type)
              (if assigns then " Assign the whole element with `=`." else "")))
  | View_written { at = origin; by; view } ->
      make (code_of_mutation by) (Build.at origin)
        (Description.Text "`" :: Build.quote view
        :: say
             "` is a view, and a view is read-only, so nothing is written through it. Write \
              through the place that it views.")
  | Mutation_in_formula { at = origin; by } ->
      make Not_in_specification (Build.at origin)
        (say
           (Printf.sprintf
              "Nothing in a specification, a proof, or a quantifier's body can be %s: the prover \
               reads them as formulas, which mutate nothing."
              (show_mutation by)))
  | Captured_mutation { at = origin; by; name } ->
      make (code_of_mutation by) (Build.at origin)
        (say
           (Printf.sprintf
              "`%s` is captured from outside this lambda, which can mutate it only if it lists it, \
               as in `fn(...) modifies %s { ... }`. Such a lambda is passed only to a parameter \
               whose type says `modifies captures`; otherwise, return the new value or use a loop."
              name name))
  | Unmodifiable_capture { at = origin; name; is_captured = true } ->
      make Unmodifiable_capture (Build.at origin)
        (say
           (Printf.sprintf
              "`%s` is captured by the enclosing lambda, which does not list it in its `modifies`. \
               List `%s` there too."
              name name))
  | Unmodifiable_capture { at = origin; name; is_captured = false } ->
      make Unmodifiable_capture (Build.at origin)
        (say
           (Printf.sprintf
              "`%s` cannot be modified here. A lambda's `modifies` names a `var`, a `mut` \
               parameter or loop variable, `mut self`, or a parameter whose type says `modifies \
               captures`."
              name))
  | Modified_view_capture { at = origin; name; type_ } ->
      make Modified_view_capture (Build.at origin)
        (say
           (Printf.sprintf
              "A lambda cannot list `%s` in its `modifies`, because its type `%s` holds a view or \
               a function. The lambda could store in `%s` a view of a value that is freed first, \
               leaving a dangling view. Give `%s` a type that owns its value."
              name (Types.show type_) name name))
  | Misplaced_modifying_lambda { at = origin } ->
      make Misplaced_modifying_lambda (Build.at origin)
        (say
           "This lambda modifies variables it captures, so it is passed only directly to a \
            parameter whose function type says `modifies captures`. A parameter of another type \
            may be called from parallel branches, which would race on those variables.")
  | Unlisted_modifying_capture { at = origin; name } ->
      make Unlisted_capture (Build.at origin)
        (say
           (Printf.sprintf
              "`%s` may modify its captures, so calling or passing it changes state outside this \
               lambda. List `%s` in the lambda's `modifies`."
              name name))
  | Copied_modifying_function { at = origin; copy = Bound_copy name } ->
      make Copied_modifying_function (Build.at origin)
        (say
           (Printf.sprintf
              "`%s` would be an alias of a function that may modify its captures. The alias and \
               the parameter that holds the function could call it concurrently, a data race. Call \
               or pass the function through that parameter."
              name))
  | Copied_modifying_function { at = origin; copy = Computed_copy } ->
      make Copied_modifying_function (Build.at origin)
        (say
           "This expression gives a function that may modify its captures. Write such a function \
            as a lambda in the call's parentheses, or pass it by the name of the parameter that \
            holds it: another expression could give an alias, and the alias and the parameter \
            could call the function concurrently, a data race.")
  | Copied_modifying_function { at = origin; copy = Type_argument_copy parameter } ->
      make Copied_modifying_function (Build.at origin)
        (say
           (Printf.sprintf
              "The type parameter `%s` would stand for a type that holds a function that may \
               modify its captures. Generic code does not know that, so it could call that \
               function from concurrent branches, a data race."
              parameter))
  | Read_only_mutation { at = origin; by; name } ->
      make (code_of_mutation by) (Build.at origin)
        (say
           (Printf.sprintf
              "`%s` cannot be mutated here: only a `var`, a `mut` parameter, or `mut self`, and \
               their parts, can be %s."
              name (show_mutation by)))
  | Mode_on_assignment_target { at = origin; inner; keyword } ->
      make Redundant_mode (Build.at origin)
        [
          Text "An assignment writes its target, so `";
          Build.quote inner;
          Text (Printf.sprintf "` takes no `%s`." (show_mode_keyword keyword));
        ]
  | Not_assignable_place { at = origin } ->
      make Not_assignable (Build.at origin)
        (say "Only a place, such as a variable, a field, or an element, can be assigned.")
  | Not_a_place { at = origin } ->
      make Not_a_place (Build.at origin)
        (say
           "Only a place, such as a variable, a field, or an element, can take `mut` or `own`. A \
            temporary value is always passed as owned.")
  | Mode_on_read_argument { at = origin; recipient } ->
      make Redundant_mode (Build.at origin)
        (say
           (Printf.sprintf "%s only reads its argument, so it takes no mode keyword."
              (name_recipient recipient)))
  | Missing_mut_argument { at = origin; recipient } ->
      make Missing_mode (Build.at origin)
        (say
           (Printf.sprintf "%s may mutate its argument, so the call site passes it `mut`."
              (name_recipient recipient)))
  | Temporary_passed_mut { at = origin; recipient } ->
      make Wrong_mode (Build.at origin)
        (say
           (Printf.sprintf "%s mutates its argument in place, so it must be a place passed `mut`."
              (name_recipient recipient)))
  | Redundant_own { at = origin; type_ } ->
      make Redundant_mode (Build.at origin)
        (say (Printf.sprintf "`%s` copies implicitly, so it needs no `own`." (Types.show type_)))
  | Mut_for_own { at = origin; recipient } ->
      make Wrong_mode (Build.at origin)
        (say
           (Printf.sprintf "%s takes ownership of its argument, so it is passed `own`, not `mut`."
              (name_recipient recipient)))
  | Lambda_parameter_mode { at = origin; passed; annotated } ->
      let show_passing : Language.Mode.t -> string = function
        | Read -> "read-only"
        | Mut -> "`mut`"
        | Own -> "`own`"
      in
      make Wrong_mode (Build.at origin)
        (say
           (Printf.sprintf "This lambda's function type passes this parameter %s, not %s."
              (show_passing passed) (show_passing annotated)))
  | Type_parameter_as_value { at = origin; name } ->
      make Not_a_value (Build.at origin) (say (Printf.sprintf "`%s` is a type, not a value." name))
  | Theorem_as_value { at = origin; name } ->
      make Not_a_value (Build.at origin)
        (say
           (Printf.sprintf
              "`%s` is a theorem, so it is not a value. Call it in a proof to use its `ensures`."
              name))
  | Type_as_value { at = origin; name } ->
      make Not_a_value (Build.at origin)
        (say (Printf.sprintf "`%s` is a type. Build a value with `%s(...)`." name name))
  | Trait_as_value { at = origin; name } ->
      make Not_a_value (Build.at origin) (say (Printf.sprintf "`%s` is not a value." name))
  | Specification_function_as_value { at = origin; name } ->
      make Not_a_value (Build.at origin)
        (say (Printf.sprintf "`%s` is applied to its subject, as in `%s(...)`." name name))
  | Variant_with_fields_as_function { at = origin; variant; fields } ->
      make Not_a_value (Build.at origin)
        (say
           (Printf.sprintf
              "`%s` has %d fields, so it is not a function: a function takes its arguments by \
               position, and fields have no order. Build it with named fields, as in `%s(%s)`."
              variant (List.length fields) variant
              (String.concat ", " (List.map (fun field -> field ^ ": ...") fields))))
  | No_variants { at = origin; type_ } ->
      make Unknown_variant (Build.at origin)
        (say (Printf.sprintf "`%s` has no variants." (Types.show type_)))
  | Unknown_field { at = origin; base; name } ->
      make Unknown_member (Build.at origin)
        (say (Printf.sprintf "%s has no field `%s`." (show_shown_capitalized base) name))
  | Opaque_field_read { at = origin; type_; boundary } ->
      make Private_field (Build.at origin)
        (say
           (Printf.sprintf "`%s` is opaque, so its fields can be read only in its own %s."
              (Types.show type_)
              (Types.show_field_boundary boundary)))
  | Method_as_field { at = origin; name } ->
      make Not_a_value (Build.at origin)
        (say (Printf.sprintf "`%s` is a method, so it is called: `%s()`." name name))
  | Lending_function_value { at = origin } ->
      make Not_a_value (Build.at origin)
        [
          Text "`";
          Build.quote origin;
          Text
            "` lends a part, and a function value cannot lend. Call it where the part is used, or \
             write a lambda that returns a copy of the part.";
        ]
  | View_passed_mut { at = origin } ->
      make Wrong_mode (Build.at origin)
        (say
           "This is a view, and a view is read-only, so it cannot be passed `mut`. Pass the place \
            that it views.")
  | Lent_value { at = origin } ->
      make Lent_value (Build.at origin)
        (say
           "A lending method lends `mut` access to a place of its first parameter, and this is a \
            value. Lend each place from a method of its own, or return the value with `->`.")
  | View_receiver { at = origin; name; receiver } ->
      make Wrong_receiver (Build.at origin)
        (say
           (Printf.sprintf
              "`%s` takes `%sself`, and its receiver here is a view, which is read-only. Copy the \
               view with `copy()` to own a value."
              name
              (Language.Mode.show_prefix receiver)))
  | No_member { at = origin; type_; name; list } ->
      make Unknown_member (Build.at origin)
        (say
           (match list with
           | Some list ->
               Printf.sprintf "`%s` has no member `%s` of its own. The method is `%s.%s`."
                 (Types.show type_) name list name
           | None -> Printf.sprintf "`%s` has no member `%s`." (Types.show type_) name))
  | Type_argument_count { at = origin; expected; given } ->
      make Arity (Build.at origin)
        (say
           (Printf.sprintf "This takes %s, and %s given."
              (show_count expected "type argument" "type arguments")
              (show_count given "is" "are")))
  | Type_for_value_argument { at = origin } ->
      make Argument_kind (Build.at origin)
        (say "A type argument is given where a `UInt64` value is expected.")
  | Value_for_type_argument { at = origin } ->
      make Argument_kind (Build.at origin)
        (say "A `UInt64` value is given where a type argument is expected.")
  | Specification_call_in_code { at = origin; callee; call } ->
      let name = Build.show_callee callee in
      make Specification_only (Build.at origin)
        (say
           (match call with
           | Theorem_call ->
               Printf.sprintf
                 "`%s` is a theorem, so it is called only in specifications and proofs, which are \
                  not compiled."
                 name
           | Mentions specification_type ->
               Printf.sprintf
                 "`%s` mentions `%s`, which exists only in specifications, so it is called only in \
                  specifications."
                 name (Types.show specification_type)
           | Specification_function_call ->
               Printf.sprintf
                 "`%s` is for specifications only, so it is called only in specifications." name))
  | Not_an_integer_operand { at = origin; operator; excluded } ->
      make No_impl (Build.at origin)
        (say
           (Printf.sprintf
              (match operator with
              | Bitwise -> "Bitwise operators work on built-in integers, not %s."
              | Shift -> "Shifts work on built-in integers, not %s."
              | Complement -> "`~` works on built-in integers, not %s.")
              (show_shown excluded)))
  | Shift_amount_not_unsigned { at = origin; excluded } ->
      make Mismatch (Build.at origin)
        (say
           (Printf.sprintf "A shift amount is an unsigned integer, not %s." (show_shown excluded)))
  | Try_error_mismatch { at = origin; output_error; error } ->
      make Wrong_try (Build.at origin)
        (say
           (Printf.sprintf
              "`?` returns the error unchanged, so it needs the function's error type `%s`, not \
               `%s`. Convert it first with `map_error`."
              (Types.show output_error) (Types.show error)))
  | Try_misused { at = origin } ->
      make Wrong_try (Build.at origin)
        (say
           "`?` works on a `Result` in a function that returns a `Result`, and on an `Option` in a \
            function that returns an `Option`. Convert between them with `ok_or` or `ok`.")
  | String_addition { at = origin } ->
      make String_addition (Build.at origin)
        (say "Strings have no `+`. Join them with interpolation, or with methods such as `push`.")
  | Alternative_type_mismatch { at = origin; name; first; here } ->
      make Mismatch (Build.at origin)
        (say
           (Printf.sprintf
              "`%s` is a `%s` in the first alternative, and a `%s` here; every alternative binds \
               it with one type."
              name (Types.show first) (Types.show here)))
  | Range_pattern_type { at = origin; excluded } ->
      make Mismatch (Build.at origin)
        (say
           (Printf.sprintf "A range pattern matches an integer or a `Character`, not %s."
              (show_shown excluded)))
  | Variant_pattern_without_fields { at = origin; variant } ->
      make Missing_argument (Build.at origin)
        (say
           (Printf.sprintf "`%s` has fields, so its pattern names them, or writes `(..)`." variant))
  | Parenthesized_tuple_pattern { at = origin; patterns; type_ } ->
      make Missing_label (Build.at origin)
        [
          Text
            (Printf.sprintf
               "`%s` is a tuple type, so a list of patterns without parentheses matches its fields \
                by position, as in `"
               (Types.show type_));
          Build.quote_over patterns;
          Text "`. In parentheses, fields match by name.";
        ]
  | Not_a_record_pattern { at = origin; type_ } ->
      make Not_a_record (Build.at origin)
        (say (Printf.sprintf "%s is not a record." (show_shown_capitalized type_)))
  | Not_a_tuple_type_pattern { at = origin; type_ } ->
      make Not_a_tuple_type (Build.at origin)
        (say
           (Printf.sprintf "%s is not a tuple type, so a list of patterns cannot match it."
              (show_shown_capitalized type_)))
  | Tuple_pattern_arity { at = origin; type_; fields; given } ->
      make Arity (Build.at origin)
        (say
           (Printf.sprintf
              "`%s` has %d fields, %s, so its tuple pattern has %d patterns, not %d. `_` skips a \
               field."
              (Types.show type_) (List.length fields) (show_names fields) (List.length fields) given))
  | Tuple_pattern_for_record { at = origin; type_; fields; form } -> (
      match form with
      | Some form ->
          make Not_a_tuple_type (Build.at origin)
            (Description.Text
               (Printf.sprintf
                  "`%s` is not a tuple type, so its fields match by name, in parentheses, as in `"
                  (Types.show type_))
             :: write_labeled_form form
            @ [ Text "`." ])
      | None ->
          make Not_a_tuple_type (Build.at origin)
            (say
               (Printf.sprintf
                  "`%s` is not a tuple type, so its fields, %s, match by name, in parentheses."
                  (Types.show type_) (show_names fields))))
  | Opaque_pattern { at = origin; type_; boundary } ->
      make Private_field (Build.at origin)
        (say
           (Printf.sprintf "`%s` is opaque, so only its own %s can match on it." (Types.show type_)
              (Types.show_field_boundary boundary)))
  | Tuple_pattern_out_of_order { at = origin; type_; name; bound_field } ->
      make Out_of_order (Build.at origin)
        (say
           (Printf.sprintf
              "The patterns name the fields of `%s` out of order. A tuple pattern matches each \
               field by its position, so `%s` here would bind the field `%s`."
              (Types.show type_) name bound_field))
  | Unmatched_fields { at = origin; missing } ->
      make Missing_argument (Build.at origin)
        (say
           (Printf.sprintf "This pattern does not match %s. Name %s, or write `..` for the rest."
              (show_names missing)
              (match missing with [ _ ] -> "it" | _ -> "them")))
  | Not_structural { at = origin; type_ } ->
      make Not_structural (Build.at origin)
        (say
           (Printf.sprintf
              "A constant in a pattern needs a type with structural equality, whose `==` compares \
               contents, because the checks that a `match` covers every case and that every arm is \
               reachable compare constants by their contents. `%s` does not have it: its equality \
               is hand-written, or it holds a float, whose `==` treats `-0.0` and `0.0` as equal. \
               Match with a guard instead, as in `value if value == "
              (Types.show type_))
        @ [ Build.quote origin ]
        @ say "`.")
  | Not_a_constant { at = origin } ->
      make Unknown_member (Build.at origin) (say "This names no constant.")
  | Literal_does_not_fit { at = origin; number; excluded; low; high } ->
      make Literal_out_of_range (Build.at origin)
        (say
           (Printf.sprintf "`%s` does not fit in %s, which holds %s to %s." (Z.to_string number)
              (show_shown excluded) (Z.to_string low) (Z.to_string high)))
  | Negated_unsigned { at = origin; excluded; is_unsigned } ->
      make Negated_unsigned (Build.at origin)
        (say
           (Printf.sprintf "%s %s unsigned, so it cannot be negated."
              (show_shown_capitalized excluded)
              (if is_unsigned then "is" else "may be")))
  | Literal_fits_no_integer { at = origin; number } ->
      make Literal_out_of_range (Build.at origin)
        (say (Printf.sprintf "`%s` does not fit in any integer type." (Z.to_string number)))
  | Character_literal { at = origin; tag } ->
      make Character_scalar_count (Build.at origin)
        (say
           (match tag with
           | Character ->
               "`Character\"...\"` holds exactly one Unicode scalar value, with no `${...}`."
           | _ -> "`UInt8\"...\"` holds exactly one ASCII character, with no `${...}`."))
  | Integer_pattern_type { at = origin; excluded } ->
      make Mismatch (Build.at origin)
        (say
           (Printf.sprintf "An integer pattern matches an integer, not %s." (show_shown excluded)))
  | String_pattern_type { at = origin; type_ } ->
      make Mismatch (Build.at origin)
        (say (Printf.sprintf "A string pattern matches a string, not `%s`." (Types.show type_)))
  | Capability_mismatch { at = origin; left; right } ->
      make Mismatch (Build.at origin)
        (say
           (Printf.sprintf
              "Two function types here must use the same capabilities, and one uses `%s` where the \
               other uses `%s`."
              (Types.show_capabilities left) (Types.show_capabilities right)))
  | Undetermined { at = origin; undetermined } ->
      make Cannot_infer (Build.at origin) (describe_undetermined origin undetermined)
  | Types_undetermined { at = origin } ->
      make Cannot_infer (Build.at origin)
        (say "The types here cannot be inferred from this code alone.")
  | Trait_arguments_undetermined { at = origin; trait } ->
      make Cannot_infer (Build.at origin)
        (say
           (Printf.sprintf
              "This call does not determine the arguments of `%s`. Write the call in full with \
               them."
              (show_trait_name trait)))
  | Range_not_integer { at = origin; owner; element } ->
      make Not_iterable (Build.at origin)
        (say
           (Printf.sprintf "%s range is of integers, not `%s`."
              (match owner with
              | Range_of_loop -> "A `for` loop's"
              | Range_of_quantifier -> "A quantifier's")
              (Types.show element)))
  | Unused_value { at = origin; type_ } ->
      make Unused_value (Build.at origin)
        (say
           (Printf.sprintf
              "This value of type `%s` is not used. Use it, or discard it with `let _ =`."
              (Types.show type_)))
  | Let_else_falls_through { at = origin } ->
      make Mismatch (Build.at origin)
        (say
           "The `else` of a `let` must leave the block, with `return`, `break`, `continue`, or \
            `unreachable`.")
  | Not_iterable_loop { at = origin; mode; is_view; type_ } ->
      make Not_iterable (Build.at origin)
        (say
           (match mode with
           | Mut when is_view ->
               "This is a view, and a view is read-only, so a `for` loop cannot mutate its \
                elements. Loop over the place that it views."
           | Read ->
               Printf.sprintf
                 "A `for` loop cannot go over %s: it implements neither `core.Iterable` nor \
                  `core.Cursor`."
                 (show_shown type_)
           | Mut ->
               Printf.sprintf
                 "A `for` loop cannot mutate the elements of %s: it implements neither \
                  `core.IterableMut` nor `core.Cursor`."
                 (show_shown type_)
           | Own ->
               Printf.sprintf
                 "A `for` loop cannot consume %s: it implements neither `core.IntoCursor` nor \
                  `core.Cursor`."
                 (show_shown type_)))
  | Cursor_not_cursor { at = origin; type_; cursor } ->
      make Not_iterable (Build.at origin)
        (say
           (Printf.sprintf
              "The `core.IntoCursor` impl of `%s` gives `%s` as its `Cursor`, which does not \
               implement `core.Cursor`."
              (Types.show type_) (Types.show cursor)))
  | Not_displayable { at = origin; type_ } ->
      make No_impl (Build.at origin)
        (say
           (Printf.sprintf "`%s` does not implement `Display`, so it cannot be interpolated."
              (Types.show type_)))
  | Interpolation_not_convertible { at = origin; interpolated_type; interpolation_type; tag_type }
    ->
      make No_impl (Build.at origin)
        (say
           (Printf.sprintf "`%s` cannot become a `%s`, the interpolation type of `%s`."
              (Types.show interpolated_type) (Types.show interpolation_type) (Types.show tag_type)))
  | Not_a_tag { at = origin; tag_type } ->
      make No_impl (Build.at origin)
        (say
           (Printf.sprintf "`%s` does not implement `text.FromTemplate`, so it is not a tag."
              (Types.show tag_type)))
  | Tag_not_a_type { at = origin } ->
      make Not_a_type (Build.at origin) (say "A string's tag is a type.")
  | Array_length { at = origin; given; count } ->
      make Mismatch (Build.at origin)
        (say
           (Printf.sprintf "This array has %d elements, and its type says %s." given
              (Z.to_string count)))
  | Lambda_arity { at = origin; given; function_type; expected } ->
      make Mismatch (Build.at origin)
        (say
           (Printf.sprintf "This lambda takes %d parameters, and `%s` takes %d." given
              (Types.show function_type) expected))
  | Arm_pattern_count { at = origin; given; expected } ->
      make Mismatch (Build.at origin)
        (say
           (Printf.sprintf "This arm has %d patterns, and the `match` has %d values." given expected))
  | Not_iterable_quantifier { at = origin; type_ } ->
      make Not_iterable (Build.at origin)
        (say
           (Printf.sprintf "A quantifier cannot go over %s: it does not implement `core.Iterable`."
              (show_shown type_)))
  | Specification_only_type { at = origin; subject; type_; specification_type } ->
      let subject =
        match subject with
        | Binding_subject binding -> [ Description.Text "`"; Build.quote binding; Text "`" ]
        | Value_subject -> [ Text "This value" ]
      in
      make Specification_only (Build.at origin)
        (subject
        @ say
            (if Types.equal type_ specification_type then
               Printf.sprintf
                 " has the type `%s`, which exists only in specifications and has no \
                  representation in code that runs."
                 (Types.show type_)
             else
               Printf.sprintf
                 " has the type `%s`, which holds `%s`. `%s` exists only in specifications and has \
                  no representation in code that runs."
                 (Types.show type_) (Types.show specification_type) (Types.show specification_type))
        )
  | Lambda_uses { lambda; capability; use } ->
      let shown = Types.show_capability capability in
      make_capability Lambda_uses (Build.at lambda)
        ~notes:
          (match use with
          | Some (origin, subject) ->
              [
                ( Build.at origin,
                  describe_subject subject @ [ Text (Printf.sprintf " uses `%s`." shown) ] );
              ]
          | None -> [])
        [
          Text
            (Printf.sprintf
               "This lambda uses `%s`, which the function type it is passed as does not allow."
               shown);
        ]
  | Must_terminate { at = origin; subject; restriction; alternative } ->
      let description, _, _ = describe_restriction restriction in
      make_capability Not_available (Build.at origin)
        (describe_subject subject
        @ [
            Text
              (Printf.sprintf " uses `RunForever`, but %s must terminate.%s" description
                 (add_alternative ~sentence_start:true alternative));
          ])
  | Not_in_restriction { at = origin; subject; capability; restriction; allowed } ->
      let description, reason, is_within_code = describe_restriction restriction in
      make_capability Not_available (Build.at origin)
        (describe_subject subject
        @ [
            Text
              (Printf.sprintf " uses `%s`, but %s may use no capability%s%s. %s"
                 (Types.show_capability capability)
                 description (show_exceptions allowed)
                 (if is_within_code then ", even one that is available outside it" else "")
                 reason);
          ])
  | Not_available { at = origin; subject; capability; declaration; can_provide; alternative } ->
      let shown = Types.show_capability capability in
      make_capability Not_available (Build.at origin)
        (describe_subject subject
        @ [
            Text
              (match declaration with
              | Some (Declared_by clause) ->
                  Printf.sprintf " uses `%s`, which is not available here. Declare it with %s%s%s."
                    shown
                    (show_declaring_clause clause shown)
                    (if can_provide then ", or `provide` an implementation" else "")
                    (add_alternative ~sentence_start:false alternative)
              | Some (Fixed_by_trait { trait; method_name }) ->
                  Printf.sprintf
                    " uses `%s`, but `%s` can use only the capabilities `%s` declares for it.%s%s"
                    shown method_name (Types.show_trait trait)
                    (if can_provide then " Provide an implementation with `provide`." else "")
                    (add_alternative ~sentence_start:true alternative)
              | None ->
                  Printf.sprintf " uses `%s`, which is not available here.%s" shown
                    (add_alternative ~sentence_start:true alternative));
          ])
  | Not_an_implementation { implementation; type_ } ->
      make_capability Not_an_implementation (Build.at implementation)
        [
          Text
            (Printf.sprintf "`%s` implements no capability, so it provides nothing."
               (Types.show type_));
        ]
  | Provide_missing_mut { implementation } ->
      make_capability Provide_mode (Build.at implementation)
        [ Text "This implementation mutates its own state, so the place is provided `mut`." ]
  | Provide_needless_mut { implementation } ->
      make_capability Provide_mode (Build.at implementation)
        [
          Text
            "This implementation never mutates its own state, so the place is provided without \
             `mut`.";
        ]
  | Monitor_needs_tasks { implementation; type_ } ->
      make_capability Monitor_needs_tasks (Build.at implementation)
        [
          Text
            (Printf.sprintf
               "`%s` is provided `mut`, and the body of this `provide` uses `Tasks`, so two tasks \
                could call its methods at the same time. Its methods are locked through `Tasks`, \
                but `Tasks` is provided only inside the body: it is not available at this \
                `provide`, and no implementation in it provides `Tasks`. Without the lock, the two \
                calls are a data race. Provide the implementation of `Tasks` in this `provide` or \
                in an enclosing one."
               (Types.show type_));
        ]
  | Callback_may_deadlock { implementation; capability; method_name; parameter } ->
      make_capability Callback_may_deadlock (Build.at implementation)
        [
          Text
            (Printf.sprintf
               "The body of this `provide` can use `Tasks`, so this implementation is a monitor: \
                each call of its methods runs to completion before the next call starts. `%s.%s` \
                takes `%s`, which can call code that uses a capability. Called while the monitor \
                is held, that code could enter the monitor of a nested `provide`, and two tasks \
                could deadlock. Pass the method the values that it needs instead of a callback."
               (Path.show_name capability) method_name parameter);
        ]
  | Shadowing_arm { arm; name; constant } ->
      let written = Path.show constant in
      make_pattern Unreachable_arm (Build.at arm) ~severity:Warning
        [
          Text
            (Printf.sprintf
               "%s `%s` in an earlier arm binds a variable, which matches every value. To match \
                the constant, write `%s`."
               unreachable name written);
        ]
  | Unreachable_arm { arm } ->
      make_pattern Unreachable_arm (Build.at arm) ~severity:Warning [ Text unreachable ]
  | Unreachable_alternative { alternative; is_after_alternatives } ->
      make_pattern Unreachable_alternative (Build.at alternative) ~severity:Warning
        [
          Text
            (if is_after_alternatives then
               "The alternatives before this one already match everything it matches."
             else "Earlier arms already match everything this alternative matches.");
        ]
  | Not_covered { match_; witness; other_count; may_have_more } ->
      make_pattern Not_covered (Build.at match_)
        [
          Text
            (Printf.sprintf "This `match` does not cover every case: `%s` is not covered%s."
               (show_row witness)
               (match (other_count, may_have_more) with
               | 0, _ -> ""
               | _, true -> ", nor others"
               | 1, false -> ", nor 1 other"
               | count, false -> Printf.sprintf ", nor %d others" count));
        ]
  | Refutable { pattern; witness } ->
      make_pattern Refutable (Build.at pattern)
        [
          Text
            (Printf.sprintf
               "This pattern can fail: it does not match `%s`. Use `match`, an `is` test, or `let \
                ... else`."
               (show_witness witness));
        ]
  | Interface diagnostic -> Interface_description.describe diagnostic
