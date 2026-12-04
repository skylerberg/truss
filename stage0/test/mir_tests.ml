let make_mir_parts packages = Database.For_testing.make_mir_lookups (Support.make_database packages)
let find_code (parts : Mir.lookups) key = Mir.find_code (parts.read_body_part key)

let lower_tree_and_graph text =
  let packages = Support.setup [ ("app.main", text) ] in
  match
    List.find_map
      (fun (declaration : Names.declaration) ->
        let key = declaration.key in
        if key.path = Path.Top { module_ = Support.parse_module "app.main"; name = "g" } then
          Some key
        else None)
      (Support.list_declarations packages (Support.parse_module "app.main"))
  with
  | Some key -> (
      match (make_mir_parts packages).read_body_part key with
      | Body { tree; graph; _ } ->
          Mir_lint.check_graph "g" graph;
          (tree, graph)
      | Initializer _ | No_code -> failwith "g has no MIR")
  | None -> failwith "the program has no g"

let lower_graph text = snd (lower_tree_and_graph text)

let locate_named (body : Mir.Graph.body) name =
  let found = ref None in
  Array.iteri
    (fun local (info : Mir.local_info) ->
      match info.kind with
      | Source { local = core; _ } when Mir.find_local_name core = Some name -> found := Some local
      | _ -> ())
    body.locals;
  match !found with Some local -> local | None -> failwith ("no local is named " ^ name)

let compute_reachable (body : Mir.Graph.body) ~from =
  let seen = Array.make (Array.length body.blocks) false in
  let rec visit block =
    if not seen.(block) then begin
      seen.(block) <- true;
      List.iter visit (Mir.Graph.list_block_successors body block)
    end
  in
  List.iter visit from;
  seen

let list_statements (body : Mir.Graph.body) =
  List.concat_map
    (fun (basic : Mir.Graph.basic_block) -> basic.statements)
    (Array.to_list body.blocks)

let list_terminators (body : Mir.Graph.body) =
  List.mapi
    (fun index (basic : Mir.Graph.basic_block) -> (index, basic.terminator))
    (Array.to_list body.blocks)

let () =
  Harness.test "an assignment evaluates its value, then its target" (fun () ->
      let mir = lower_graph Fixtures.Mir.indexed_assignments_with_calls_on_both_sides in
      let order =
        List.filter_map
          (fun (statement : Mir.Graph.statement) ->
            match statement.kind with
            | Basic
                (Call
                   {
                     call =
                       {
                         callee = { target = Function { path = Top { name = "step"; _ }; _ }; _ };
                         arguments = [ _; { value = Immediate { value = Integer next; _ }; _ } ];
                         _;
                       };
                     _;
                   }) ->
                Some (Z.to_int next)
            | _ -> None)
          (list_statements mir.body)
      in
      if order <> [ 2; 1; 4; 3 ] then
        Harness.fail "the calls run in the order %s"
          (String.concat ", " (List.map string_of_int order)));
  Harness.test
    "a short-circuit operator evaluates its right operand only where the left does not decide"
    (fun () ->
      let mir = lower_graph Fixtures.Mir.short_circuit_and in
      let body = mir.body in
      let a = locate_named body "a" and b = locate_named body "b" in
      let negates (basic : Mir.Graph.basic_block) =
        List.exists
          (fun (statement : Mir.Graph.statement) ->
            match statement.kind with
            | Basic (Assign { value = Not value; _ }) ->
                List.mem b (Mir_lint.list_operand_locals value)
            | _ -> false)
          basic.statements
      in
      match
        List.find_map
          (fun (_, terminator) ->
            match (terminator : Mir.Graph.terminator) with
            | Branch { condition; yes; no; _ }
              when List.mem a (Mir_lint.list_operand_locals condition) ->
                Some (yes, no)
            | _ -> None)
          (list_terminators body)
      with
      | None -> Harness.fail "nothing branches on a"
      | Some (yes, no) ->
          let from_yes = compute_reachable body ~from:[ yes ]
          and from_no = compute_reachable body ~from:[ no ] in
          Array.iteri
            (fun index basic ->
              if negates basic && (from_no.(index) || not from_yes.(index)) then
                Harness.fail "block %d evaluates !b on a path where a is false" index)
            body.blocks);
  Harness.test "a range loop binds a copy of its counter, and a continue ends the iteration"
    (fun () ->
      let mir = lower_graph Fixtures.Mir.range_loop_with_a_continue in
      let body = mir.body in
      let i = locate_named body "i" in
      match
        List.find_map
          (fun (_, terminator) ->
            match (terminator : Mir.Graph.terminator) with
            | For { iteration = Range { inclusive; _ }; part; blocks; _ } ->
                Some (inclusive, part, blocks)
            | _ -> None)
          (list_terminators body)
      with
      | None -> Harness.fail "no range loop"
      | Some (inclusive, part, blocks) ->
          if not inclusive then Harness.fail "the range is not inclusive";
          if body.locals.(i).kind = Temporary || i = part then
            Harness.fail "i is the loop's counter";
          let ends =
            List.filter
              (fun block ->
                match body.blocks.(block).terminator with Iteration_end _ -> true | _ -> false)
              blocks
          in
          if List.length ends < 2 then Harness.fail "the continue does not end the iteration");
  Harness.test "a loop over a list binds each element place and calls no `element`" (fun () ->
      let body = (lower_graph Fixtures.Mir.for_loop_with_a_break).body in
      (match
         List.find_map
           (fun (_, (terminator : Mir.Graph.terminator)) ->
             match terminator with For { elements; _ } -> elements | _ -> None)
           (list_terminators body)
       with
      | Some
          {
            element = Sequence_element { place = { projections = [ Element _ ]; _ }; mode = Read };
            _;
          } ->
          ()
      | _ -> Harness.fail "the loop's element is not the place of the list's element");
      if
        List.exists
          (fun (statement : Mir.Graph.statement) ->
            match statement.kind with Basic (Lend _) -> true | _ -> false)
          (list_statements body)
      then Harness.fail "the loop lends its element through a call");
  Harness.test "a loop over another collection reads each element from a call of its `element`"
    (fun () ->
      let body = (lower_graph Fixtures.Mir.for_loop_over_an_iterable_row).body in
      match
        List.find_map
          (fun (_, (terminator : Mir.Graph.terminator)) ->
            match terminator with For { elements; _ } -> elements | _ -> None)
          (list_terminators body)
      with
      | Some { element = From_call part; _ } ->
          if
            not
              (List.exists
                 (fun (statement : Mir.Graph.statement) ->
                   match statement.kind with
                   | Basic
                       (Call
                          { destination = Some { root = Local destination; projections = [] }; _ })
                     ->
                       destination = part
                   | _ -> false)
                 (list_statements body))
          then Harness.fail "no call writes the loop's element"
      | _ -> Harness.fail "the loop's element is not read from a call");
  Harness.test "a loop over a collection runs its body for each element, and a break exits it"
    (fun () ->
      let mir = lower_graph Fixtures.Mir.for_loop_with_a_break in
      let body = mir.body in
      match
        List.find_map
          (fun (_, terminator) ->
            match (terminator : Mir.Graph.terminator) with
            | For { iteration = Range _; elements = Some _; blocks; after; _ } ->
                Some (blocks, after)
            | _ -> None)
          (list_terminators body)
      with
      | None -> Harness.fail "no loop over a collection's positions that lends each element"
      | Some (blocks, after) ->
          if
            not
              (List.exists
                 (fun block ->
                   Mir.Graph.find_iteration_loop body.blocks.(block).terminator = None
                   && List.mem after (Mir.Graph.list_block_successors body block))
                 blocks)
          then Harness.fail "the break does not leave the loop");
  let check_range_base_ends body name compare =
    let all = list_statements body in
    let rec read_base_root (local : Mir.local) =
      match
        List.find_map
          (fun (statement : Mir.Graph.statement) ->
            match statement.kind with
            | Basic
                (Assign
                   {
                     target = { root = Local target; projections = [] };
                     value = Operand (Borrow { place = { root = Local borrowed; _ }; _ });
                     _;
                   })
              when target = local && body.locals.(local).kind <> Temporary ->
                Some borrowed
            | _ -> None)
          all
      with
      | Some borrowed -> read_base_root borrowed
      | None -> local
    in
    let find_end local =
      List.find_index
        (fun (statement : Mir.Graph.statement) ->
          match statement.kind with Basic (Dead locals) -> List.mem local locals | _ -> false)
        all
    in
    let find_ranged_root : Mir.operand -> Mir.local option = function
      | Use { place = { root = Local base; projections = Range _ :: _ }; _ }
      | Borrow { place = { root = Local base; projections = Range _ :: _ }; _ } ->
          Some (read_base_root base)
      | _ -> None
    in
    match
      List.find_map
        (fun (statement : Mir.Graph.statement) ->
          match statement.kind with
          | Basic (Assign { value = Operand operand; _ }) -> find_ranged_root operand
          | Basic (Call { call; _ }) ->
              List.find_map
                (fun (argument : Mir.argument) -> find_ranged_root argument.value)
                call.arguments
          | _ -> None)
        all
    with
    | None -> Harness.fail "no range"
    | Some base -> (
        if body.locals.(base).kind <> Temporary then
          Harness.fail "the range's base is not a temporary";
        match (find_end base, find_end (locate_named body name)) with
        | Some base_end, Some named_end -> compare base_end named_end
        | _ -> Harness.fail "the base or %s is never ended" name)
  in
  Harness.test "a let keeps the base temporary of a range it binds until its bindings end"
    (fun () ->
      let mir = lower_graph Fixtures.Mir.let_of_a_range_of_a_temporary in
      check_range_base_ends mir.body "middle" (fun base_end middle_end ->
          if base_end < middle_end then Harness.fail "the range's base ends before middle"));
  Harness.test "a let ends a temporary that its bindings do not view with its statement" (fun () ->
      let mir = lower_graph Fixtures.Mir.let_of_a_temporary_ranges_length in
      check_range_base_ends mir.body "count" (fun base_end count_end ->
          if base_end > count_end then Harness.fail "the range's base outlives its statement"));
  Harness.test "a let with an else binds its pattern only where it matches" (fun () ->
      let mir = lower_graph Fixtures.Mir.let_else_on_an_option in
      let body = mir.body in
      let x = locate_named body "x" in
      let binds (basic : Mir.Graph.basic_block) =
        List.exists
          (fun (statement : Mir.Graph.statement) ->
            match statement.kind with Basic (Live locals) -> List.mem x locals | _ -> false)
          basic.statements
      in
      let returns_one = function
        | Mir.Graph.Return (Some (Immediate { value = Integer one; _ })) -> Z.equal one Z.one
        | _ -> false
      in
      match
        List.find_opt (fun (_, terminator) -> returns_one terminator) (list_terminators body)
      with
      | None -> Harness.fail "the else does not return 1"
      | Some (else_return, _) ->
          let from_entry = compute_reachable body ~from:[ 0 ] in
          Array.iteri
            (fun index basic ->
              if
                from_entry.(index) && binds basic
                && (compute_reachable body ~from:[ index ]).(else_return)
              then Harness.fail "block %d binds x on the way to the else" index)
            body.blocks;
          if not (Array.exists binds body.blocks) then Harness.fail "x is never bound");
  Harness.test "a match guard that fails ends its arm's bindings before the next arm's test"
    (fun () ->
      let mir = lower_graph Fixtures.Mir.match_with_a_guarded_arm in
      let body = mir.body in
      let x = locate_named body "x" in
      let holding_x =
        x
        :: List.filter_map
             (fun (statement : Mir.Graph.statement) ->
               match statement.kind with
               | Basic
                   (Assign
                      { target = { root = Local held; projections = [] }; value = Operand value; _ })
                 when Mir_lint.list_operand_locals value = [ x ] ->
                   Some held
               | _ -> None)
             (list_statements body)
      in
      let guard =
        List.find_map
          (fun (statement : Mir.Graph.statement) ->
            match statement.kind with
            | Basic
                (Assign
                   {
                     target = { root = Local result; projections = [] };
                     value = Compare { left; _ };
                     _;
                   })
              when List.exists
                     (fun local -> List.mem local holding_x)
                     (Mir_lint.list_operand_locals left) ->
                Some result
            | _ -> None)
          (list_statements body)
      in
      let guard_values =
        match guard with
        | Some guard ->
            guard
            :: List.filter_map
                 (fun (statement : Mir.Graph.statement) ->
                   match statement.kind with
                   | Basic
                       (Assign
                          {
                            target = { root = Local held; projections = [] };
                            value = Operand value;
                            _;
                          })
                     when Mir_lint.list_operand_locals value = [ guard ] ->
                       Some held
                   | _ -> None)
                 (list_statements body)
        | None -> []
      in
      let failed =
        List.find_map
          (fun (_, terminator) ->
            match (terminator : Mir.Graph.terminator) with
            | Branch { condition; no; _ }
              when List.exists
                     (fun guard -> Mir_lint.list_operand_locals condition = [ guard ])
                     guard_values ->
                Some no
            | _ -> None)
          (list_terminators body)
      in
      match failed with
      | None -> Harness.fail "nothing branches on the guard"
      | Some failed ->
          let rec walk visited block =
            if not (List.mem block visited) then
              let basic = body.blocks.(block) in
              let rec walk_successors = function
                | [] ->
                    List.iter (walk (block :: visited)) (Mir.Graph.list_block_successors body block)
                | (statement : Mir.Graph.statement) :: rest -> (
                    match statement.kind with
                    | Basic (Dead locals) when List.mem x locals -> ()
                    | Basic (Assign { value = Is_variant _; _ }) ->
                        Harness.fail "block %d tests the next arm with x bound" block
                    | _ -> walk_successors rest)
              in
              walk_successors basic.statements
          in
          walk [] failed);
  Harness.test "a body's final `if` returns its value in each branch, and its graph branches"
    (fun () ->
      let built, graph = lower_tree_and_graph Fixtures.Mir.if_else_on_two_comparisons in
      let chosen = ref 0 and jumps = ref [] in
      Mir.iter_code
        (fun (statement : Mir.statement) ->
          match statement.kind with
          | Choose _ -> incr chosen
          | Jump jump -> jumps := jump :: !jumps
          | _ -> ())
        built;
      if !chosen = 0 then Harness.fail "the body holds no choice between blocks";
      (match !jumps with
      | [ Return (Some _); Return (Some _) ] -> ()
      | jumps -> Harness.fail "the body holds %d jumps" (List.length jumps));
      if
        not
          (Array.exists
             (fun (block : Mir.Graph.basic_block) ->
               match block.terminator with Branch _ -> true | _ -> false)
             graph.body.blocks)
      then Harness.fail "nothing in the graph branches");
  let count_boolean_assignments (body : Mir.Graph.body) truth =
    Array.fold_left
      (fun count (block : Mir.Graph.basic_block) ->
        List.fold_left
          (fun count (statement : Mir.Graph.statement) ->
            match statement.kind with
            | Basic (Assign { value = Operand (Immediate { value = Boolean value; _ }); _ })
              when value = truth ->
                count + 1
            | _ -> count)
          count block.statements)
      0 body.blocks
  in
  Harness.test "an `if` on a conjunction branches on each comparison and stores no truth value"
    (fun () ->
      let graph = lower_graph Fixtures.Mir.if_else_on_two_comparisons in
      let stored =
        count_boolean_assignments graph.body true + count_boolean_assignments graph.body false
      in
      if stored <> 0 then Harness.fail "the graph stores %d truth values" stored);
  Harness.test "a chain of conjunctions used as a value decides it false in one block" (fun () ->
      let graph = lower_graph Fixtures.Mir.chain_of_conjunctions in
      match count_boolean_assignments graph.body false with
      | 1 -> ()
      | count -> Harness.fail "the graph stores false %d times" count);
  Harness.test "a loop is one statement that holds its body, and a break is a jump in it" (fun () ->
      let built, graph = lower_tree_and_graph Fixtures.Mir.while_loop_with_a_break in
      let loops =
        List.filter_map
          (fun (statement : Mir.statement) ->
            match statement.kind with While { body; _ } -> Some body | _ -> None)
          built.body.code.statements
      in
      (match loops with
      | [ body ] ->
          let breaks (block : Mir.block) =
            block.value = None
            && List.exists
                 (fun (statement : Mir.statement) -> statement.kind = Jump Break)
                 block.statements
          in
          if
            not
              (List.exists
                 (fun (statement : Mir.statement) ->
                   match statement.kind with
                   | Choose { choice = Conditional { then_; else_; _ }; _ } ->
                       breaks then_ && else_.value <> None
                   | _ -> false)
                 body.statements)
          then Harness.fail "the loop's body holds no `if` that a `break` leaves"
      | loops -> Harness.fail "the body's code holds %d loops" (List.length loops));
      if built.body.code.value <> None then
        Harness.fail "control reaches the end of the body's code";
      if
        not
          (List.exists
             (fun (index, _) ->
               List.exists
                 (fun target -> target <= index)
                 (Mir.Graph.list_block_successors graph.body index))
             (list_terminators graph.body))
      then Harness.fail "no block of the graph jumps back");
  Harness.test "a name that the alternatives of a pattern bind to a part says so" (fun () ->
      let mir = lower_graph Fixtures.Mir.mut_match_whose_alternatives_bind_a_part in
      if not mir.body.locals.(locate_named mir.body "value").has_several_bindings then
        Harness.fail "`value`, which two alternatives bind, does not say so";
      if mir.body.locals.(locate_named mir.body "only").has_several_bindings then
        Harness.fail "`only`, which one pattern binds, says that several statements bind it");
  Harness.test "an argument names the function reference or the lambda expression that it is"
    (fun () ->
      let mir, _ = lower_tree_and_graph Fixtures.Mir.function_and_lambda_passed_to_apply in
      let functions = ref [] in
      Mir.iter_code
        (fun (statement : Mir.statement) ->
          match statement.kind with
          | Basic (Call { call = { arguments = { function_ = Some function_; _ } :: _; _ }; _ }) ->
              functions := function_ :: !functions
          | _ -> ())
        mir;
      match List.rev !functions with
      | [
       Function_reference { path = Top { name = "double"; _ }; _ }; Lambda_expression { body; _ };
      ] ->
          if not mir.lambdas.(body).is_functional then
            Harness.fail "the lambda's body is not functional"
      | _ -> Harness.fail "the calls of `apply` do not name `double` and the lambda");
  Harness.test "a lambda's captures and parameters are locals of its body" (fun () ->
      let mir = lower_graph Fixtures.Mir.lambda_capturing_an_offset in
      match mir.lambdas with
      | [| lambda |] ->
          if lambda.parameters <> [ locate_named lambda "value" ] then
            Harness.fail "the lambda's parameter is not value";
          if lambda.captures <> [ locate_named lambda "offset" ] then
            Harness.fail "the lambda does not capture offset";
          let offset = locate_named mir.body "offset" in
          if
            not
              (List.exists
                 (fun (statement : Mir.Graph.statement) ->
                   match statement.kind with
                   | Basic (Assign { value = Lambda { captures = [ capture ]; _ }; _ }) ->
                       Mir_lint.list_place_locals capture.place = [ offset ]
                   | _ -> false)
                 (list_statements mir.body))
          then Harness.fail "the lambda value does not capture g's offset"
      | lambdas -> Harness.fail "%d lambdas" (Array.length lambdas));
  Harness.test "a variable that a lambda modifies is a hidden mut argument of the call" (fun () ->
      let mir = lower_graph Fixtures.Mir.lambda_modifying_a_captured_total in
      let total = locate_named mir.body "total" in
      let calls =
        List.filter_map
          (fun (statement : Mir.Graph.statement) ->
            match statement.kind with
            | Basic (Call { call; _ })
              when List.exists
                     (fun (argument : Mir.argument) -> Option.is_some argument.function_)
                     call.arguments ->
                Some call
            | _ -> None)
          (list_statements mir.body)
      in
      (match calls with
      | [ call ] -> (
          if List.length (Mir.list_parameter_arguments call) <> 2 then
            Harness.fail "the call of `each` does not bind its two parameters";
          match List.rev call.arguments with
          | {
              mode = Mut;
              is_lent_capture = true;
              value = Borrow { place = { root = Local local; projections = [] }; mode = Mut; _ };
              _;
            }
            :: _
            when local = total ->
              ()
          | _ -> Harness.fail "the call of `each` does not lend `total` mut after its arguments")
      | calls -> Harness.fail "%d calls pass a lambda" (List.length calls));
      match mir.lambdas with
      | [| lambda |] -> (
          match lambda.locals.(locate_named lambda "total").kind with
          | Source { mode = Mut; _ } -> ()
          | _ -> Harness.fail "the lambda's capture of `total` is not mut")
      | lambdas -> Harness.fail "%d lambdas" (Array.length lambdas));
  Harness.test
    "a parameter ends at its body's return, with no `Dead`, in a function and in a lambda, and the \
     bindings of a destructured parameter end with the lambda's scope" (fun () ->
      let is_ended (body : Mir.Graph.body) local =
        List.exists
          (fun (statement : Mir.Graph.statement) ->
            match statement.kind with Basic (Dead locals) -> List.mem local locals | _ -> false)
          (list_statements body)
      in
      let mir = lower_graph Fixtures.Mir.lambda_with_a_destructured_and_a_plain_parameter in
      match mir.lambdas with
      | [| lambda |] ->
          if is_ended mir.body (locate_named mir.body "offset") then
            Harness.fail "a `Dead` ends g's parameter offset";
          List.iter
            (fun parameter ->
              if is_ended lambda parameter then Harness.fail "a `Dead` ends a lambda's parameter")
            lambda.parameters;
          if not (is_ended lambda (locate_named lambda "left")) then
            Harness.fail "no `Dead` ends the binding left"
      | lambdas -> Harness.fail "%d lambdas" (Array.length lambdas));
  Harness.test "a method an impl inherits shares its trait's default method's MIR" (fun () ->
      let packages =
        Support.setup [ ("app.main", Fixtures.Mir.impls_inheriting_a_default_method) ]
      in
      let module_ = Support.parse_module "app.main" in
      let make_method_path owner name : Path.t = Method { owner; name } in
      let make_impl_path type_name : Path.t =
        Impl
          {
            module_;
            trait = { path = Top { module_; name = "Shape" }; arguments = []; associated = [] };
            for_type = Top { module_; name = type_name };
          }
      in
      let parts = make_mir_parts packages in
      let read_source path =
        match Mir.read_graph parts path with
        | Some { source; _ } -> source
        | None -> failwith (Path.show path ^ " has no MIR")
      in
      let default_method = make_method_path (Top { module_; name = "Shape" }) "doubled" in
      let default_key =
        match (Support.make_names packages).find_key default_method with
        | Some key -> key
        | None -> failwith "the default method is not declared"
      in
      List.iter
        (fun type_name ->
          if read_source (make_method_path (make_impl_path type_name) "doubled") <> default_key then
            Harness.fail "`%s` has a MIR of its own for the method it inherits" type_name)
        [ "Square"; "Cube" ];
      if read_source default_method <> default_key then
        Harness.fail "the default method's MIR by its path is not its definition's";
      if
        read_source (make_method_path (make_impl_path "Square") "side")
        = read_source (make_method_path (make_impl_path "Cube") "side")
      then Harness.fail "two written methods share one MIR");
  Harness.test "defaults have bodies of their own, apart from the MIR of any function's body"
    (fun () ->
      let packages =
        Support.setup [ ("app.main", Fixtures.Mir.defaults_of_a_capability_a_type_and_a_method) ]
      in
      let module_ = Support.parse_module "app.main" in
      let make_top_path name : Path.t = Top { module_; name } in
      let parts = make_mir_parts packages in
      let read_default owner ?variant name =
        match Mir.read_initializer_graph parts (Default { owner; variant; name }) with
        | Some { form; _ } -> form
        | None -> Harness.fail "`%s` has no default for `%s`" (Path.show owner) name
      in
      let find_returned (default : Mir.Graph.t) =
        Mir_lint.check "a default" default.body;
        List.find_map
          (fun (_, (terminator : Mir.Graph.terminator)) ->
            match terminator with
            | Return (Some (Immediate { value = Integer value; _ })) -> Some (Z.to_int value)
            | _ -> None)
          (list_terminators default.body)
      in
      let add : Path.t = Method { owner = make_top_path "Tally"; name = "add" } in
      if Mir.read_code parts add <> None then Harness.fail "`Tally.add` has a body's MIR";
      if find_returned (read_default add "amount") <> Some 5 then
        Harness.fail "the default of `amount` is not 5";
      let advance : Path.t = Method { owner = make_top_path "Counter"; name = "advance" } in
      if find_returned (read_default advance "times") <> Some 3 then
        Harness.fail "the default of `times` is not 3";
      if find_returned (read_default (make_top_path "Counter") "step") <> Some 2 then
        Harness.fail "the default of `step` is not 2");
  Harness.test "an omitted argument reads the default of the definition that declares it" (fun () ->
      let packages = Support.setup [ ("app.main", Fixtures.Mir.calls_that_omit_arguments) ] in
      let { Mir.form = code; _ } =
        Option.get (Mir.read_code (make_mir_parts packages) (Support.make_top_path "app.main" "f"))
      in
      let defaults = ref [] in
      Mir.iter_places
        (fun _ (place : Mir.place) ->
          match place.root with
          | Constant { path = Default _ as path; _ } -> defaults := Path.show path :: !defaults
          | Constant _ | Local _ | Literal _ -> ())
        code;
      let expected =
        [ "app.main.Scaled.scaled(factor)"; "app.main.Tally.add(amount)"; "app.main.scale(factor)" ]
      in
      if List.sort_uniq compare !defaults <> expected then
        Harness.fail "the defaults read are [%s]"
          (String.concat "; " (List.sort_uniq compare !defaults)));
  Harness.test "a contract's clauses are formulas that take the function's parameters" (fun () ->
      let packages =
        Support.setup
          [ ("app.main", Fixtures.Mir.contract_with_quantified_and_conditional_clauses) ]
      in
      let g : Path.t = Top { module_ = Support.parse_module "app.main"; name = "g" } in
      let list_parameters (clause : Mir.formula) =
        List.map
          (fun parameter ->
            match clause.locals.(parameter).kind with
            | Source { local; _ } -> Mir.find_local_name local
            | Temporary | Lent _ -> None)
          clause.parameters
      in
      let list_specifications (clause : Mir.formula) =
        let found = ref [] in
        Mir.iter_formula
          (fun (statement : Mir.statement) ->
            match statement.kind with
            | Basic (Assign { value = Specification specification; _ }) ->
                found := specification :: !found
            | _ -> ())
          clause;
        List.rev !found
      in
      let list_choices (clause : Mir.formula) =
        let found = ref [] in
        Mir.iter_formula
          (fun (statement : Mir.statement) ->
            match statement.kind with Choose { choice; _ } -> found := choice :: !found | _ -> ())
          clause;
        List.rev !found
      in
      let computes_a_comparison (block : Mir.block) =
        List.exists
          (fun (statement : Mir.statement) ->
            match statement.kind with Basic (Assign { value = Compare _; _ }) -> true | _ -> false)
          block.statements
      in
      match Mir.read_contract (make_mir_parts packages) g with
      | Some
          { form = { requires = [ quantified; connected; chosen ]; ensures = [ ensured ]; _ }; _ }
        -> (
          List.iter
            (fun clause ->
              if list_parameters clause <> [ Some "count"; Some "items" ] then
                Harness.fail "a clause does not take `count` and `items`")
            [ quantified.clause; connected.clause; chosen.clause; ensured ];
          if quantified.is_executable then Harness.fail "the quantified clause can run";
          if not connected.is_executable then Harness.fail "the clause of comparisons cannot run";
          (match list_specifications ensured with
          | [ Result; Entry count ] | [ Entry count; Result ] ->
              if not (List.mem count ensured.parameters) then
                Harness.fail "`old` reads no parameter"
          | values ->
              Harness.fail "the `ensures` holds %d specification values" (List.length values));
          (match list_choices connected.clause with
          | [ Connective { connective = And; right; _ } ] ->
              if not (computes_a_comparison right) then
                Harness.fail "the right operand of `&&` is not computed in its block"
          | values -> Harness.fail "the clause of comparisons holds %d values" (List.length values));
          (match list_choices chosen.clause with
          | [ Conditional { then_; else_; _ } ] ->
              if not (computes_a_comparison then_ && computes_a_comparison else_) then
                Harness.fail "a case of the `if` is not computed in its block"
          | values -> Harness.fail "the clause with an `if` holds %d values" (List.length values));
          if quantified.clause.lambdas <> [||] then
            Harness.fail "the quantifier's body is a body of its own";
          match list_specifications quantified.clause with
          | [ Quantified { quantifier = Forall; range = Over_range _; parameter; body; _ } ] ->
              if quantified.clause.locals.(parameter).kind <> Temporary then
                Harness.fail "the quantifier's index is no temporary of the clause";
              if not (computes_a_comparison body) then
                Harness.fail "the quantifier's body is not computed in its block"
          | values -> Harness.fail "the quantified clause holds %d values" (List.length values))
      | Some { form = contract; _ } ->
          Harness.fail "%d `requires` and %d `ensures`" (List.length contract.requires)
            (List.length contract.ensures)
      | None -> Harness.fail "`g` has no contract");
  Harness.test "a clause that quantifies over a range and can run holds the quantifier as a loop"
    (fun () ->
      let packages =
        Support.setup [ ("app.main", Fixtures.Mir.contract_with_a_quantified_clause_that_runs) ]
      in
      let f : Path.t = Top { module_ = Support.parse_module "app.main"; name = "f" } in
      match Mir.read_contract (make_mir_parts packages) f with
      | Some { form = { requires = [ quantified ]; _ }; _ } ->
          if not quantified.is_executable then Harness.fail "the quantified clause cannot run";
          let loops = ref 0 in
          Mir.iter_formula
            (fun (statement : Mir.statement) ->
              match statement.kind with
              | For { loop = { quantified = Some _; _ }; _ } -> incr loops
              | _ -> ())
            quantified.clause;
          if !loops <> 1 then Harness.fail "the clause holds %d quantifier loops" !loops
      | Some { form = contract; _ } -> Harness.fail "%d `requires`" (List.length contract.requires)
      | None -> Harness.fail "`f` has no contract");
  Harness.test "a loop holds its clauses as formulas, and a `proof` block's statement its body"
    (fun () ->
      let packages =
        Support.setup [ ("app.main", Fixtures.Mir.while_loop_with_an_invariant_and_a_proof_block) ]
      in
      let module_ = Support.parse_module "app.main" in
      let g : Path.t = Top { module_; name = "g" } in
      let key =
        match (Support.make_names packages).find_key g with
        | Some key -> key
        | None -> failwith "the program has no g"
      in
      let mir =
        match find_code (make_mir_parts packages) key with
        | Some mir -> mir
        | None -> failwith "g has no MIR"
      in
      let loops = ref [] and proofs = ref 0 in
      Mir.iter_code
        (fun (statement : Mir.statement) ->
          match statement.kind with
          | While { loop; compared; _ } -> loops := (loop, compared) :: !loops
          | Basic (Proof _) -> incr proofs
          | _ -> ())
        mir;
      (match !loops with
      | [ ({ clauses = [ Invariant { clause = invariant; _ } ]; _ }, compared) ] -> (
          if List.length invariant.parameters <> 2 then
            Harness.fail "the invariant's formula takes %d locals"
              (List.length invariant.parameters);
          match compared with
          | Some { comparison = Less; _ } -> ()
          | Some _ -> Harness.fail "the loop's condition is another comparison"
          | None -> Harness.fail "the loop's condition is no comparison")
      | loops -> Harness.fail "%d `while` loops with one invariant" (List.length loops));
      if !proofs <> 1 then Harness.fail "%d proof blocks" !proofs);
  Harness.test "an early exit from concurrent code ends the tasks it leaves" (fun () ->
      let mir = lower_graph Fixtures.Mir.early_return_from_a_concurrent_loop in
      let blocks = mir.body.blocks in
      let resumptions =
        Array.to_list blocks
        |> List.filter_map (fun (basic : Mir.Graph.basic_block) ->
            match basic.terminator with
            | For { resumption; _ } | Fork { resumption; _ } -> resumption
            | _ -> None)
      in
      let resume winner number =
        List.find_map
          (fun (resumption : Mir.Graph.resumption) ->
            if resumption.winner = winner then Some (List.nth resumption.exits (number - 1)).resume
            else None)
          resumptions
      in
      let rec follow_winner winner number =
        match resume winner number with
        | None -> "lost"
        | Some block -> (
            match blocks.(block).terminator with
            | Cancel { winner; number; _ } -> follow_winner winner number
            | Return _ -> "return"
            | Goto _ -> "jump"
            | Iteration_end _ -> "next"
            | _ -> "other")
      in
      let exits =
        List.filter_map
          (fun (_, terminator) ->
            match (terminator : Mir.Graph.terminator) with
            | Cancel { task; winner; number; _ } ->
                Some
                  ( (match task with Branch _ -> "branch" | Iteration _ -> "iteration"),
                    follow_winner winner number )
            | _ -> None)
          (list_terminators mir.body)
      in
      List.iter
        (fun expected ->
          if not (List.mem expected exits) then
            Harness.fail "no exit from a %s that is a %s" (fst expected) (snd expected))
        [ ("branch", "return"); ("branch", "jump"); ("iteration", "return"); ("iteration", "jump") ];
      List.iter
        (fun ({ winner; _ } : Mir.Graph.resumption) ->
          if
            not
              (List.exists
                 (fun (statement : Mir.Graph.statement) ->
                   match statement.kind with
                   | Basic (Assign { target = { root = Local local; projections = [] }; _ }) ->
                       local = winner
                   | _ -> false)
                 (list_statements mir.body))
          then Harness.fail "the winner _%d of a group is never given a value" winner)
        resumptions;
      Array.iter
        (fun (basic : Mir.Graph.basic_block) ->
          match basic.terminator with
          | For { blocks = inside; resumption = Some { exits; _ }; _ } ->
              List.iter
                (fun (exit : Mir.Graph.early_exit) ->
                  if List.mem exit.resume inside then
                    Harness.fail "exit block %d is a block of the loop it exits" exit.resume)
                exits
          | _ -> ())
        blocks)

let analyse_moves text =
  let mir = lower_graph text in
  let body = mir.body in
  let needs_drop (path : Moves.path) =
    path.projections <> []
    ||
    match body.locals.(path.local).type_ with
    | Named { path = Path.Top { name = "Int64" | "Bool" | "UInt64"; _ }; _ } -> false
    | Named { path = Path.Top { module_; _ }; _ } -> not (List.mem "intrinsic" module_.modules)
    | _ -> true
  in
  (body, Moves.analyse ~tracks:needs_drop body)

let show_status : Moves.status option -> string = function
  | Some Holds -> "holds"
  | Some Empty -> "empty"
  | Some Maybe -> "maybe"
  | None -> "untracked"

let show_statuses_where_ended (body : Mir.Graph.body) moves (path : Moves.path) =
  let statuses = ref [] in
  Array.iteri
    (fun block (basic : Mir.Graph.basic_block) ->
      let state = Moves.copy_entry_state moves block in
      List.iter
        (fun (statement : Mir.Graph.statement) ->
          (match statement.kind with
          | Basic (Dead locals) when List.mem path.local locals ->
              statuses := show_status (Moves.find_status moves state path) :: !statuses
          | _ -> ());
          Moves.apply moves state statement)
        basic.statements)
    body.blocks;
  match List.sort_uniq compare !statuses with
  | [] -> failwith "the local is never ended"
  | statuses -> String.concat " " statuses

let moves_program =
  {|type Pair(first: String, second: String)

fn text() -> String {
  "text"
}

fn take(value: own String) {
}

fn pair() -> Pair {
  Pair(first: text(), second: text())
}
|}

let () =
  Harness.test "a value moved out on every path holds nothing where its local ends" (fun () ->
      let body, moves =
        analyse_moves (moves_program ^ "fn g() {\n  let kept = text()\n  take(own kept)\n}\n")
      in
      Harness.expect_string ~expected:"empty"
        (show_statuses_where_ended body moves
           { local = locate_named body "kept"; projections = [] }));
  Harness.test "a value moved out on one path may hold a value where its local ends, under a flag"
    (fun () ->
      let body, moves =
        analyse_moves
          (moves_program
         ^ "fn g(moved: Bool) {\n\
           \  let kept = text()\n\
           \  if moved {\n\
           \    take(own kept)\n\
           \  }\n\
           \  let last = text()\n\
           \  take(own last)\n\
            }\n")
      in
      let path : Moves.path = { local = locate_named body "kept"; projections = [] } in
      Harness.expect_string ~expected:"maybe" (show_statuses_where_ended body moves path);
      if not (List.mem path (Moves.list_flagged moves)) then Harness.fail "the local has no flag");
  Harness.test "a record a field of which was moved out still holds its other fields" (fun () ->
      let body, moves =
        analyse_moves (moves_program ^ "fn g() {\n  let both = pair()\n  take(own both.first)\n}\n")
      in
      let both = locate_named body "both" in
      Harness.expect_string ~expected:"holds"
        (show_statuses_where_ended body moves { local = both; projections = [] });
      Harness.expect_string ~expected:"empty"
        (show_statuses_where_ended body moves { local = both; projections = [ Field "first" ] }));
  Harness.test "a field given a value again holds one" (fun () ->
      let body, moves =
        analyse_moves
          (moves_program
         ^ "fn g() {\n  var both = pair()\n  take(own both.first)\n  both.first = text()\n}\n")
      in
      Harness.expect_string ~expected:"holds"
        (show_statuses_where_ended body moves
           { local = locate_named body "both"; projections = [ Field "first" ] }))

let () =
  Harness.test
    "a let of a branch may hold nothing where an exit of another branch ends it, since the branch \
     may never start" (fun () ->
      let body, moves =
        analyse_moves
          (moves_program
         ^ "fn g(early: Bool) -> UInt64\n\
           \  uses Tasks\n\
            {\n\
           \  concurrent {\n\
           \    {\n\
           \      if early {\n\
           \        return 7\n\
           \      }\n\
           \    }\n\
           \    let kept = text()\n\
           \  }\n\
           \  kept.length()\n\
            }\n")
      in
      Harness.expect_string ~expected:"holds maybe"
        (show_statuses_where_ended body moves
           { local = locate_named body "kept"; projections = [] }));
  Harness.test
    "a value that a branch moves may still hold one where an exit of another branch ends it"
    (fun () ->
      let body, moves =
        analyse_moves
          (moves_program
         ^ "fn g(early: Bool)\n\
           \  uses Tasks\n\
            {\n\
           \  let kept = text()\n\
           \  concurrent {\n\
           \    {\n\
           \      if early {\n\
           \        return\n\
           \      }\n\
           \    }\n\
           \    take(own kept)\n\
           \  }\n\
            }\n")
      in
      Harness.expect_string ~expected:"empty maybe"
        (show_statuses_where_ended body moves
           { local = locate_named body "kept"; projections = [] }));
  Harness.test "a branch that never ends keeps the branches after it" (fun () ->
      let mir = lower_graph Fixtures.Mir.concurrent_block_whose_first_branch_crashes in
      match
        List.filter_map
          (fun (_, (terminator : Mir.Graph.terminator)) ->
            match terminator with
            | Fork { branches; join; _ } -> Some (List.length branches, join)
            | _ -> None)
          (list_terminators mir.body)
      with
      | [ (2, None) ] -> ()
      | [ (count, join) ] ->
          Harness.fail "the block keeps %d branches and %s" count
            (if Option.is_some join then "a join" else "no join")
      | forks -> Harness.fail "%d blocks fork" (List.length forks))

let make_call_edge_lookups text : Call_edges.lookups =
  let database = Support.make_database (Support.setup [ ("app.main", text) ]) in
  let file = Support.parse_file "app.main" in
  (match
     Support.list_codes
       (Database.For_testing.list_diagnostics Database.For_testing.fragment_checkers database file)
   with
  | [] -> ()
  | codes -> Harness.fail "the program has diagnostics: %s" (String.concat ", " codes));
  {
    interface = Database.make_interface_lookups database;
    mir = Database.For_testing.make_mir_lookups database;
  }

let make_derived_impl type_name trait : Path.t =
  Impl
    {
      module_ = Support.parse_module "app.main";
      trait = { path = Well_known.make_path trait; arguments = []; associated = [] };
      for_type = Support.make_top_path "app.main" type_name;
    }

let expect_paths ~expected paths =
  let actual = List.sort compare (List.map Path.show paths) in
  if actual <> List.sort compare expected then
    Harness.fail "the paths are [%s], not [%s]" (String.concat "; " actual)
      (String.concat "; " expected)

let () =
  let lookups =
    lazy (make_call_edge_lookups Fixtures.Mir.types_deriving_over_written_and_derived_fields)
  in
  let expect_edges path ~expected =
    expect_paths ~expected (Call_edges.list_path_edges (Lazy.force lookups) path)
  in
  let equal_of type_name =
    Well_known.make_impl_method_path Equal_equal ~impl:(make_derived_impl type_name Equal)
  and default_of type_name =
    Well_known.make_impl_method_path Default_default ~impl:(make_derived_impl type_name Default)
  in
  let meters_equal = "app.main.impl standard.core.Equal for app.main.Meters.equal" in
  Harness.test "a derived method of a record calls the method of each field's impl" (fun () ->
      expect_edges (equal_of "Span") ~expected:[ meters_equal ]);
  Harness.test "a derived method of a sum type calls the methods of every variant's fields"
    (fun () ->
      expect_edges (equal_of "Shape") ~expected:[ meters_equal ];
      expect_edges
        (Method { owner = make_derived_impl "Shape" Hash; name = "hash" })
        ~expected:
          [
            "app.main.impl standard.core.Encode for app.main.Meters.encoding";
            "app.main.impl standard.core.Hash for app.main.Meters.hash";
            "standard.core.after_concatenation";
            "standard.core.after_no_words";
            "standard.numbers.unsigned.impl standard.core.Encode for \
             standard.intrinsic.UInt64.encoding";
            "standard.numbers.unsigned.impl standard.core.Hash for standard.intrinsic.UInt64.hash";
            "standard.specification.Sequence.concatenate";
            "standard.specification.Sequence.empty";
          ]);
  Harness.test "a derived method of a type that holds itself calls itself" (fun () ->
      expect_edges (equal_of "Tree")
        ~expected:[ "app.main.impl standard.core.Equal for app.main.Tree.equal"; meters_equal ]);
  Harness.test
    "a derived method of a type that holds a list of itself calls the list's method and gives it \
     the type's impl" (fun () ->
      expect_edges (equal_of "Forest")
        ~expected:
          [
            "standard.list.impl standard.core.Equal for standard.list.List.equal";
            "app.main.impl standard.core.Equal for app.main.Forest.equal";
            "app.main.impl standard.core.Equal for app.main.Forest.not_equal";
          ]);
  Harness.test "a derived method has no call edge for a field of a type parameter's type" (fun () ->
      expect_edges (equal_of "Pair") ~expected:[ meters_equal ]);
  Harness.test "a derived method calls the derived method of a field whose type derives the trait"
    (fun () ->
      expect_edges (equal_of "Outer")
        ~expected:[ "app.main.impl standard.core.Equal for app.main.Span.equal" ]);
  Harness.test "a derived default calls the default of each field that has no written default"
    (fun () ->
      expect_edges (default_of "Limits") ~expected:[];
      expect_edges (default_of "Config")
        ~expected:[ "app.main.impl standard.core.Default for app.main.Limits.default" ]);
  Harness.test "a call resolved to a derived method is a call edge to that method" (fun () ->
      expect_edges
        (Support.make_top_path "app.main" "make")
        ~expected:[ "app.main.impl standard.core.Default for app.main.Config.default" ]);
  let expect_assumed path ~expected =
    expect_paths ~expected (Call_edges.list_assumed_paths (Lazy.force lookups) path)
  in
  let meters_impl = "app.main.impl standard.core.Equal for app.main.Meters" in
  Harness.test "a derived impl assumes its own method, and its method assumes the fields' impls"
    (fun () ->
      expect_assumed (make_derived_impl "Span" Equal)
        ~expected:[ "app.main.impl standard.core.Equal for app.main.Span.equal" ];
      expect_assumed (equal_of "Span")
        ~expected:[ "app.main.Meters"; "app.main.Span"; meters_impl; meters_equal ];
      expect_assumed (equal_of "Tree")
        ~expected:
          [
            "app.main.Meters";
            "app.main.Tree";
            meters_impl;
            meters_equal;
            "app.main.impl standard.core.Equal for app.main.Tree";
            "app.main.impl standard.core.Equal for app.main.Tree.equal";
          ];
      expect_assumed (equal_of "Pair")
        ~expected:[ "app.main.Meters"; "app.main.Pair"; meters_impl; meters_equal ];
      expect_assumed (equal_of "Forest")
        ~expected:
          [
            "app.main.Forest";
            "app.main.impl standard.core.Equal for app.main.Forest";
            "app.main.impl standard.core.Equal for app.main.Forest.equal";
            "app.main.impl standard.core.Equal for app.main.Forest.not_equal";
            "standard.list.impl standard.core.Equal for standard.list.List";
            "standard.list.impl standard.core.Equal for standard.list.List.equal";
          ]);
  Harness.test "a derived impl's method and a comparison assume the derived impl of a field's type"
    (fun () ->
      expect_assumed (equal_of "Outer")
        ~expected:
          [
            "app.main.Outer";
            "app.main.Span";
            "app.main.impl standard.core.Equal for app.main.Span";
            "app.main.impl standard.core.Equal for app.main.Span.equal";
          ];
      expect_assumed
        (Support.make_top_path "app.main" "same_outer")
        ~expected:[ "app.main.Outer"; "app.main.impl standard.core.Equal for app.main.Outer" ])

let () =
  let lookups = lazy (make_call_edge_lookups Fixtures.Mir.code_reading_constants) in
  let expect_edges name ~expected =
    expect_paths ~expected
      (List.filter
         (fun (path : Path.t) -> Path.locate_package path <> Path.standard_package)
         (Call_edges.list_path_edges (Lazy.force lookups) (Support.make_top_path "app.main" name)))
  in
  Harness.test
    "code has an edge to each constant that it returns, indexes, names in a pattern, or reads \
     through an omitted field" (fun () ->
      expect_edges "pass_limit" ~expected:[ "app.main.limit" ];
      expect_edges "read_an_offset" ~expected:[ "app.main.offsets" ];
      expect_edges "match_limit" ~expected:[ "app.main.limit" ];
      expect_edges "build_window" ~expected:[ "app.main.limit" ]);
  Harness.test
    "a call that omits an argument has an edge to each constant that the default reads, and the \
     callee has none" (fun () ->
      expect_edges "pick_size" ~expected:[ "app.main.limit"; "app.main.size_window" ];
      expect_edges "size_window" ~expected:[]);
  Harness.test "a constant has an edge to each function it calls and each constant it reads"
    (fun () -> expect_edges "doubled" ~expected:[ "app.main.limit"; "app.main.pass_limit" ]);
  Harness.test "a dependency records what reads the constant and through which field default"
    (fun () ->
      let { Mir.form = code; _ } =
        Option.get
          (Mir.read_code (Lazy.force lookups).mir (Support.make_top_path "app.main" "build_window"))
      in
      match
        List.filter
          (fun (dependency : Call_edges.dependency) -> dependency.kind = Read)
          (Call_edges.list_dependencies (Lazy.force lookups) Types.no_substitution code)
      with
      | [ { path; default = Some (Default { name = "size"; _ }); _ } ] ->
          expect_paths ~expected:[ "app.main.limit" ] [ path ]
      | dependencies -> Harness.fail "%d reads" (List.length dependencies));
  Harness.test "a dependency records what reads the constant and through which parameter default"
    (fun () ->
      let { Mir.form = code; _ } =
        Option.get
          (Mir.read_code (Lazy.force lookups).mir (Support.make_top_path "app.main" "pick_size"))
      in
      match
        List.filter
          (fun (dependency : Call_edges.dependency) -> dependency.kind = Read)
          (Call_edges.list_dependencies (Lazy.force lookups) Types.no_substitution code)
      with
      | [ { path; default = Some (Default { name = "size"; _ }); _ } ] ->
          expect_paths ~expected:[ "app.main.limit" ] [ path ]
      | dependencies -> Harness.fail "%d reads" (List.length dependencies))

let () =
  let lookups = lazy (make_call_edge_lookups Fixtures.Mir.tagged_template) in
  let code =
    lazy
      (match Mir.read_body_part (Lazy.force lookups).mir (Support.make_top_path "app.main" "f") with
      | Some { form = Body code; _ } -> code
      | Some { form = Initializer _ | No_code; _ } | None -> failwith "f has no body")
  in
  let list_literals (code : Mir.t) =
    let literals = ref [] in
    Mir.iter_places
      (fun _ (place : Mir.place) ->
        match place.root with
        | Literal { value; _ } -> literals := value :: !literals
        | Local _ | Constant _ -> ())
      code;
    List.sort_uniq compare !literals
  in
  let method_of name = "app.main.impl standard.text.FromTemplate for app.main.Shout." ^ name in
  Harness.test
    "a tagged template is an assertion by evaluation and a call of from_template that name one \
     literal constant" (fun () ->
      expect_paths
        ~expected:[ method_of "from_template"; method_of "is_valid_template" ]
        (List.filter
           (fun (path : Path.t) -> Path.locate_package path <> Path.standard_package)
           (Call_edges.list_path_edges (Lazy.force lookups) (Support.make_top_path "app.main" "f")));
      let literals : Language.Literal.t = Elements [ Text "hey" ] in
      (match (Lazy.force code).evaluated_asserts with
      | [ _ ] -> ()
      | evaluated -> Harness.fail "%d assertions by evaluation" (List.length evaluated));
      if not (List.mem literals (list_literals (Lazy.force code).tree)) then
        Harness.fail "the call names another literal")

let () =
  let lookups = lazy (make_call_edge_lookups Fixtures.Mir.code_asserting_by_evaluation) in
  let expect_edges path ~expected =
    expect_paths ~expected (Call_edges.list_path_edges (Lazy.force lookups) path)
  in
  Harness.test
    "a function and a theorem have an edge to each function and constant of their assertions by \
     evaluation" (fun () ->
      expect_edges
        (Support.make_top_path "app.main" "f")
        ~expected:[ "app.main.is_small"; "app.main.limit" ];
      expect_edges (Support.make_top_path "app.main" "tiny") ~expected:[ "app.main.is_tiny" ])

let () =
  let lookups = lazy (make_call_edge_lookups Fixtures.Mir.impls_inheriting_a_provided_method) in
  let list_edges path = Call_edges.list_path_edges (Lazy.force lookups) path in
  let level = Support.make_top_path "app.main" "Level" in
  let method_of type_name name =
    "app.main.impl app.main.Level for app.main." ^ type_name ^ "." ^ name
  in
  let find_edge ~ending edges =
    match List.filter (fun edge -> String.ends_with ~suffix:ending (Path.show edge)) edges with
    | [ edge ] -> edge
    | matching -> failwith (Printf.sprintf "%d edges end with %s" (List.length matching) ending)
  in
  let raised_of_shelf () =
    find_edge ~ending:"Shelf.raised" (list_edges (Support.make_top_path "app.main" "raise"))
  in
  Harness.test "a call of a method that an impl inherits is a call edge to the impl's method"
    (fun () ->
      expect_paths
        ~expected:[ method_of "Shelf" "raised" ]
        (list_edges (Support.make_top_path "app.main" "raise")));
  Harness.test "an inherited method calls its own impl's method where its body calls through Self"
    (fun () ->
      expect_paths
        ~expected:[ method_of "Shelf" "height" ]
        (List.filter
           (fun edge -> Path.locate_package edge <> Path.standard_package)
           (list_edges (raised_of_shelf ()))));
  Harness.test "an integer's inherited `max` calls that integer's `compare` and no other type's"
    (fun () ->
      expect_paths
        ~expected:
          [
            "standard.numbers.signed.impl standard.core.Ordered for \
             standard.intrinsic.Int64.compare";
            "standard.core.impl standard.core.Equal for standard.core.Ordering.equal";
          ]
        (list_edges (find_edge ~ending:"Int64.max" (list_edges (raised_of_shelf ())))));
  Harness.test "the body of a provided method calls its trait's method where it calls through Self"
    (fun () ->
      expect_paths ~expected:[ "app.main.Level.height" ]
        (List.filter
           (fun edge -> Path.locate_package edge <> Path.standard_package)
           (list_edges (Method { owner = level; name = "raised" }))));
  Harness.test "a call of a generic impl's method has edges to the impl of the type argument"
    (fun () ->
      expect_paths
        ~expected:
          [
            method_of "Pot" "height";
            method_of "Stair" "height";
            method_of "Stair" "raised";
            method_of "Stair" "picked";
          ]
        (list_edges (Support.make_top_path "app.main" "measure")));
  Harness.test "a generic function named as a value has edges to the impl of its type argument"
    (fun () ->
      expect_paths
        ~expected:
          [
            "app.main.pick";
            method_of "Stair" "height";
            method_of "Stair" "raised";
            method_of "Stair" "picked";
          ]
        (list_edges (Support.make_top_path "app.main" "name_pick")));
  Harness.test
    "the body of a provided method that gives its receiver to a bound has edges to its trait's \
     methods" (fun () ->
      expect_paths
        ~expected:
          [
            "app.main.pick";
            "app.main.Level.height";
            "app.main.Level.raised";
            "app.main.Level.picked";
          ]
        (list_edges (Method { owner = level; name = "picked" })));
  Harness.test
    "an inherited method that gives its receiver to a bound has edges to its own impl's methods"
    (fun () ->
      let picked_of_shelf : Path.t =
        match raised_of_shelf () with
        | Method { owner; _ } -> Method { owner; name = "picked" }
        | path -> path
      in
      expect_paths
        ~expected:
          [
            "app.main.pick";
            method_of "Shelf" "height";
            method_of "Shelf" "raised";
            method_of "Shelf" "picked";
          ]
        (list_edges picked_of_shelf))

let () =
  let program = Fixtures.Core.range_match_on_a_constant_and_loop_over_a_ticking_countdown in
  let show_callee (callee : Mir.callee) =
    Printf.sprintf "%s uses %s"
      (match callee.target with
      | Function { path; _ } -> Path.show path
      | Trait_method { trait; name; _ } -> Path.show trait.trait ^ "." ^ name
      | Capability_method _ | Intrinsic _ | Indirect _ -> "another callee")
      (Types.show_capabilities callee.uses)
  in
  let expect_shown ~expected actual =
    if actual <> expected then
      Harness.fail "expected [%s], found [%s]" (String.concat "; " expected)
        (String.concat "; " actual)
  in
  Harness.test
    "the call of a pattern's `equal` and a pulled `next` carry the capability set of Core's callee"
    (fun () ->
      let built, _ = lower_tree_and_graph program in
      let carried = ref [] in
      Mir.iter_code
        (fun (statement : Mir.statement) ->
          match statement.kind with
          | Basic
              (Call
                 {
                   call = { callee = { target = Trait_method { name = "equal"; _ }; _ }; _ } as call;
                   _;
                 }) ->
              carried := ("a pattern carries " ^ show_callee call.callee) :: !carried
          | For { iteration = Pull { next; _ }; _ } ->
              carried := ("a loop carries " ^ show_callee next) :: !carried
          | _ -> ())
        built;
      expect_shown (List.rev !carried)
        ~expected:
          [
            "a loop carries standard.core.Cursor.next uses {Meter}";
            "a pattern carries standard.core.Equal.equal uses {}";
          ]);
  Harness.test "the callee that a statement invokes is found for a call and a pull" (fun () ->
      let built, _ = lower_tree_and_graph program in
      let invoked = ref [] in
      Mir.iter_code
        (fun statement ->
          Option.iter
            (fun callee -> invoked := show_callee callee :: !invoked)
            (Mir.find_callee statement))
        built;
      expect_shown (List.rev !invoked)
        ~expected:
          [
            "standard.core.Cursor.next uses {Meter}";
            "standard.core.Equal.equal uses {}";
            "standard.list.List.length uses {}";
          ]);
  Harness.test "a loop over a cursor is a call edge to the cursor's `next`" (fun () ->
      expect_paths
        ~expected:[ "app.main.impl standard.core.Cursor for app.main.Countdown.next" ]
        (List.filter
           (fun (path : Path.t) ->
             match path with Method { name = "next"; _ } -> true | _ -> false)
           (Call_edges.list_path_edges (make_call_edge_lookups program)
              (Support.make_top_path "app.main" "g"))));
  Harness.test
    "a `provide` whose body uses `Tasks` only through a pulled `next` can use tasks, so it locks \
     what it provides `mut`" (fun () ->
      let built, _ =
        lower_tree_and_graph
          (Fixtures.Infer.tally ^ Fixtures.Capabilities.spawning_cursor
         ^ Fixtures.Mir.provide_of_a_tally_over_a_loop_pulling_from_a_spawning_cursor)
      in
      let provides = ref [] in
      Mir.iter_code
        (fun (statement : Mir.statement) ->
          match statement.kind with
          | Provide { can_use_tasks; _ } -> provides := can_use_tasks :: !provides
          | _ -> ())
        built;
      if !provides <> [ true ] then Harness.fail "the `provide` cannot use tasks");
  Harness.test
    "a `provide mut` whose body provides an implementation that uses `Tasks` can use tasks, so it \
     locks what it provides `mut`" (fun () ->
      let built, _ =
        lower_tree_and_graph
          (Fixtures.Infer.tally
         ^ Fixtures.Mir.provide_of_a_tally_around_a_provide_of_a_relay_using_tasks)
      in
      let mut_provides = ref [] in
      Mir.iter_code
        (fun (statement : Mir.statement) ->
          match statement.kind with
          | Provide { can_use_tasks; provided; _ }
            when List.exists (fun (each : Mir.provided) -> each.mode = Mut) provided ->
              mut_provides := can_use_tasks :: !mut_provides
          | _ -> ())
        built;
      if !mut_provides <> [ true ] then Harness.fail "the `provide mut` cannot use tasks")

let () =
  let count_edges operator length =
    let chain = String.concat operator (List.init length (fun _ -> "flag")) in
    let graph = lower_graph (Printf.sprintf "fn g(flag: Bool) -> Bool {\n  %s\n}\n" chain) in
    List.fold_left
      (fun count (block, _) ->
        count + List.length (Mir.Graph.list_block_successors graph.body block))
      0 (list_terminators graph.body)
  in
  List.iter
    (fun operator ->
      Harness.test
        (Printf.sprintf "a chain of `%s` has a graph whose edges grow linearly with its length"
           (String.trim operator))
        (fun () ->
          let short = count_edges operator 40 and long = count_edges operator 80 in
          if long > (2 * short) + 8 then
            Harness.fail "40 operands make %d edges, and 80 make %d" short long))
    [ " && "; " || " ];
  Harness.test "implication with `is` bindings lowers to valid MIR across scopes and exits"
    (fun () ->
      ignore
        (lower_graph
           "fn g(a: Option[Int64], b: Option[Option[Int64]], items: mut List[Int64]) -> Bool {\n\
           \  let direct = a is Some(value) ==> value > 0\n\
           \  let nested = b is Some(inner) ==> (inner is Some(value) ==> value > 0)\n\
           \  if items.get(0) is Some(first) ==> first > 0 {\n\
           \    mut items.push(1)\n\
           \  }\n\
           \  let exited = items.get(0) is Some(first) ==> {\n\
           \    if first < 0 {\n\
           \      return false\n\
           \    }\n\
           \    first > 0\n\
           \  }\n\
           \  direct && nested && exited\n\
            }\n");
      ignore
        (lower_graph
           "fn make_text(flag: Bool) -> Option[String] {\n\
           \  if flag { Some(\"hi\") } else { None }\n\
            }\n\
            fn g(flag: Bool) -> Bool {\n\
           \  make_text(flag) is Some(text) ==> text.length() > 0\n\
            }\n"));
  Harness.test "extended temporaries in branches, collection literals, and calls lower to valid MIR"
    (fun () ->
      ignore
        (lower_graph
           "fn take(text: String) -> UInt64 {\n\
           \  text.length()\n\
            }\n\n\
            fn g(ok: Bool, flag: Bool, comment: String) -> UInt64 {\n\
           \  let direct = take(if ok { comment } else { \"${comment}!\" })\n\
           \  let matched = take(match ok {\n\
           \    true => comment\n\
           \    false => \"${comment}!\"\n\
           \  })\n\
           \  let blocked = take({\n\
           \    let count = 1\n\
           \    \"${comment}${count}\"\n\
           \  })\n\
           \  let message: view String = if ok { comment } else { \"${comment}!\" }\n\
           \  if flag {\n\
           \    return direct\n\
           \  }\n\
           \  var total = direct + matched + blocked + message.length()\n\
           \  for i in 0..3 {\n\
           \    let branch_message: view String = if i == 0 { comment } else { \"${comment}${i}\" }\n\
           \    total += branch_message.length()\n\
           \  }\n\
           \  total\n\
            }\n");
      ignore
        (lower_graph
           "fn make_text(text: String) -> String {\n\
           \  \"  ${text}  \"\n\
            }\n\n\
            fn g(name: String, other: String) -> UInt64 {\n\
           \  let xs = [\"${name}!\", name]\n\
           \  let ys = [name, \"${name}!\"]\n\
           \  let m = [\"${name}!\": other, name: \"${other}!\"]\n\
           \  let trimmed = make_text(name).trim()\n\
           \  let part = [1, 2, 3].split_at(1).first\n\
           \  xs.length() + ys.length() + m.length() + trimmed.length() + part.length()\n\
            }\n"));
  Harness.test "a value block materializes an indexed place whose index dies with the block"
    (fun () ->
      ignore
        (lower_graph
           "type Entry(depth: UInt64)\n\
            type Kind = | First | Second | Third\n\n\
            fn g(kind: Kind, entries: List[Entry]) -> UInt64 {\n\
           \  let from_temporary = match kind {\n\
           \    First => 0\n\
           \    Second | Third => {\n\
           \      if entries.is_empty() {\n\
           \        return 0\n\
           \      }\n\
           \      entries[entries.length() - 1].depth\n\
           \    }\n\
           \  }\n\
           \  let from_binding = {\n\
           \    let last = entries.length() - 1\n\
           \    entries[last].depth\n\
           \  }\n\
           \  from_temporary + from_binding\n\
            }\n"))

let () =
  let decide_termination text names =
    let lookups = make_call_edge_lookups text in
    let paths = List.map (Support.make_top_path "app.main") names in
    Size_change.decide (List.map (fun path -> (path, Size_change.summarize lookups path)) paths)
  in
  let expect_terminates text names =
    List.iter
      (fun (path, (verdict : Size_change.verdict)) ->
        if verdict.calls_without_decrease <> [] then
          Harness.fail "%s has %d calls without decrease" (Path.show path)
            (List.length verdict.calls_without_decrease))
      (decide_termination text names)
  in
  let expect_fails_termination text names =
    let failing =
      List.concat_map
        (fun (_, (verdict : Size_change.verdict)) -> verdict.calls_without_decrease)
        (decide_termination text names)
    in
    if failing = [] then Harness.fail "expected size-change termination to fail"
  in
  let expr_type =
    "type Expression =\n\
    \  | Number(value: Int64)\n\
    \  | indirect Add(left: Expression, right: Expression)\n\
    \  | Call(arguments: List[Expression])\n\n"
  in
  Harness.test "size-change propagates through Iterable.map on List and view List" (fun () ->
      expect_terminates
        (expr_type
       ^ "fn show_expression(expression: Expression) -> UInt64 {\n\
         \  match expression {\n\
         \    Number(_) => 1\n\
         \    Add(left, right) => show_expression(left).saturating_add(show_expression(right))\n\
         \    Call(arguments) => {\n\
         \      let parts = arguments.map(show_expression)\n\
         \      parts.length()\n\
         \    }\n\
         \  }\n\
          }\n")
        [ "show_expression" ];
      expect_terminates
        (expr_type
       ^ "fn show_lambda(expression: Expression) -> UInt64 {\n\
         \  match expression {\n\
         \    Number(_) => 1\n\
         \    Add(left, right) => show_lambda(left).saturating_add(show_lambda(right))\n\
         \    Call(arguments) => {\n\
         \      let parts = arguments.map(fn(child) { show_lambda(child) })\n\
         \      parts.length()\n\
         \    }\n\
         \  }\n\
          }\n")
        [ "show_lambda" ];
      expect_terminates
        (expr_type
       ^ "fn show_viewed(expression: Expression) -> UInt64 {\n\
         \  match expression {\n\
         \    Number(_) => 1\n\
         \    Add(left, right) => show_viewed(left).saturating_add(show_viewed(right))\n\
         \    Call(arguments) => show_viewed_list(arguments)\n\
         \  }\n\
          }\n\
          fn show_viewed_list(arguments: view List[Expression]) -> UInt64 {\n\
         \  let parts = arguments.map(show_viewed)\n\
         \  parts.length()\n\
          }\n")
        [ "show_viewed"; "show_viewed_list" ];
      expect_terminates
        (expr_type
       ^ "fn show_viewed_lambda(expression: Expression) -> UInt64 {\n\
         \  match expression {\n\
         \    Number(_) => 1\n\
         \    Add(left, right) => show_viewed_lambda(left).saturating_add(show_viewed_lambda(right))\n\
         \    Call(arguments) => show_viewed_lambda_list(arguments)\n\
         \  }\n\
          }\n\
          fn show_viewed_lambda_list(arguments: view List[Expression]) -> UInt64 {\n\
         \  let parts = arguments.map(fn(child) { show_viewed_lambda(child) })\n\
         \  parts.length()\n\
          }\n")
        [ "show_viewed_lambda"; "show_viewed_lambda_list" ];
      expect_terminates
        ("use standard.core\n\n" ^ expr_type
       ^ "fn map_each[Items: core.Iterable, Output](items: Items, transform: fn(Items.Element) -> \
          Output) -> List[Output] {\n\
         \  items.map(transform)\n\
          }\n\
          fn show_via_generic(expression: Expression) -> UInt64 {\n\
         \  match expression {\n\
         \    Number(_) => 1\n\
         \    Add(left, right) => show_via_generic(left).saturating_add(show_via_generic(right))\n\
         \    Call(arguments) => {\n\
         \      let parts = map_each(arguments, show_via_generic)\n\
         \      parts.length()\n\
         \    }\n\
         \  }\n\
          }\n")
        [ "show_via_generic" ];
      expect_terminates
        (expr_type
       ^ "fn has_zero(expression: Expression) -> Bool {\n\
         \  match expression {\n\
         \    Number(value) => value == 0\n\
         \    Add(left, right) => has_zero(left) || has_zero(right)\n\
         \    Call(arguments) => arguments.find(has_zero) is Some(_)\n\
         \  }\n\
          }\n\
          fn sum_values(expression: Expression) -> Int64 {\n\
         \  match expression {\n\
         \    Number(value) => value\n\
         \    Add(left, right) => sum_values(left).saturating_add(sum_values(right))\n\
         \    Call(arguments) =>\n\
         \      arguments.fold(0, fn(total, child) { total.saturating_add(sum_values(child)) })\n\
         \  }\n\
          }\n")
        [ "has_zero"; "sum_values" ]);
  Harness.test "size-change rejects Iterable.map on an impl whose element bound makes values"
    (fun () ->
      let text =
        "use standard.core\n\n\
         type Node(children: MakingBox[Node])\n\
         impl Default for Node {\n\
        \  fn default() -> Node {\n\
        \    Node(children: MakingBox(items: []))\n\
        \  }\n\
         }\n\
         type MakingBox[Element: Default](items: List[Element])\n\
         impl core.Iterable for MakingBox[Element: Default] {\n\
        \  type Element = Element\n\
        \  fn count(self) -> UInt64 { self.items.length() }\n\
        \  fn element(self, position: UInt64) -> view Element {\n\
        \    self.items[position]\n\
        \  }\n\
         }\n\
         fn walk_node(node: Node) -> UInt64 {\n\
        \  let counts = node.children.map(walk_node)\n\
        \  counts.length()\n\
         }\n"
      in
      expect_fails_termination text [ "walk_node" ]);
  Harness.test "size-change rejects a projection through a trait that can fabricate Self" (fun () ->
      let text =
        "trait Fabricating {\n\
        \  type Element\n\
        \  fn fabricate() -> Self\n\
        \  fn each(self, step: fn(Self.Element)) {\n\
        \    let _ = Self.fabricate()\n\
        \  }\n\
         }\n\
         type Tree(children: List[Tree])\n\
         impl Fabricating for List[Element] {\n\
        \  type Element = Element\n\
        \  fn fabricate() -> List[Element] { [] }\n\
         }\n\
         fn walk_generic[Items: Fabricating](items: Items, step: fn(Items.Element)) {\n\
        \  items.each(step)\n\
         }\n\
         fn walk_tree(tree: Tree) {\n\
        \  walk_generic(tree.children, walk_tree)\n\
         }\n"
      in
      expect_fails_termination text [ "walk_tree" ])
