let in_order = Fixtures.Concurrent.in_order

let expect_main ~expected text =
  let status, output, errors =
    Codegen_support.run_main (text ^ in_order ^ Fixtures.Concurrent.in_order_main)
  in
  if status <> 0 then Codegen_support.fail "ended with status %d: %s" status errors;
  Codegen_support.expect_string ~expected output

let () =
  Codegen_support.test
    "branches use the enclosing capabilities and bind lets for the code after the block" (fun () ->
      expect_main ~expected:"first\nsecond\n20 22 made 3\n"
        Fixtures.Concurrent.concurrent_branches_building_a_pair);
  Codegen_support.test "a return in a branch returns its value, and later branches are not spawned"
    (fun () ->
      expect_main ~expected:"first ran\nsecond ran\nafter the block\n1\n7\n"
        Fixtures.Concurrent.leaves_returning_from_a_branch);
  Codegen_support.test "a ? in a branch returns the error and drops the lets of the other branches"
    (fun () ->
      expect_main ~expected:"sum 5\nfailed at second\nfailed at first\n"
        Fixtures.Concurrent.question_mark_in_a_concurrent_branch);
  Codegen_support.test
    "an early exit drops what the branches that never started left, and returns beside a branch \
     that never ends" (fun () ->
      Codegen_support.expect_output
        (in_order ^ Fixtures.Concurrent.exits_beside_unstarted_branches)
        (String.concat "" (List.init 4 (Printf.sprintf "test %d passed\n"))));
  Codegen_support.test "a task returns a result that is passed through a pointer" (fun () ->
      expect_main ~expected:"early 4 late 5\n" Fixtures.Concurrent.big_result_from_a_task);
  Codegen_support.test "break and continue in a branch apply to the loop that encloses the block"
    (fun () ->
      expect_main ~expected:"round 0\nbeside round 0\nround 2\nbeside round 2\n2\n"
        Fixtures.Concurrent.rounds_with_break_and_continue_in_branches)

let () =
  Codegen_support.test
    "continue ends one iteration, break cancels the loop, and return returns a value" (fun () ->
      expect_main
        ~expected:
          "iteration 0\n\
           iteration 1\n\
           iteration 3\n\
           before the break 0\n\
           after the loop\n\
           looked at 0\n\
           looked at 1\n\
           20\n\
           looked at 0\n\
           looked at 1\n\
           looked at 2\n\
           -1\n"
        Fixtures.Concurrent.concurrent_for_skipping_and_breaking);
  Codegen_support.test "a return ends every enclosing task and carries its value through each"
    (fun () ->
      expect_main
        ~expected:
          "checked item 0\n\
           beside item 0\n\
           done item 0\n\
           found item 1\n\
           checked item 0\n\
           beside item 0\n\
           done item 0\n\
           checked item 1\n\
           beside item 1\n\
           done item 1\n\
           none\n"
        Fixtures.Concurrent.nested_concurrent_for_returning_a_string);
  Codegen_support.test "break and continue in a branch apply to the enclosing concurrent for"
    (fun () ->
      expect_main ~expected:"first 0\nbeside 0\nafter block 0\nafter the loop\n"
        Fixtures.Concurrent.search_with_break_and_continue_in_branches);
  Codegen_support.test
    "a concurrent for over a range of characters and over a range of negative Int8 values"
    (fun () ->
      expect_main ~expected:"letter a\nletter b\nletter c\nsmall -2\nsmall -1\nsmall 0\n"
        Fixtures.Concurrent.concurrent_for_over_character_and_int8_ranges);
  Codegen_support.test "tasks call a capability implementation that is provided outside the loop"
    (fun () ->
      expect_main ~expected:"total 10\n" Fixtures.Concurrent.tally_provided_outside_the_loop);
  Codegen_support.test "tasks spawned inside a provide block capture its evidence" (fun () ->
      expect_main ~expected:"total 10 then 110\n"
        Fixtures.Concurrent.tally_provided_around_the_tasks);
  Codegen_support.test "a concurrent for over mut elements gives each task its own element"
    (fun () ->
      expect_main ~expected:"2 4 6\n2 4 3 at 3\n"
        Fixtures.Concurrent.concurrent_for_doubling_mut_elements);
  Codegen_support.test
    "a concurrent for over a stored cursor and over a temporary cursor of owned values" (fun () ->
      expect_main
        ~expected:
          "stored left 3\nstored left 2\nstored left 1\ntemporary left 4\ntemporary left 3\n2\n"
        Fixtures.Concurrent.concurrent_for_over_countdown_cursors);
  Codegen_support.test "a task gets a copy of a trivial value that a collection lends read-only"
    (fun () ->
      expect_main ~expected:"saw 5\nsaw 6\nsaw 7\n"
        Fixtures.Concurrent.bag_of_integers_lent_to_tasks)

let expect_program_output ~expected program =
  let status, output, errors = Process.run program [] in
  if status <> 0 then Codegen_support.fail "ended with status %d: %s" status errors;
  Codegen_support.expect_string ~expected output

let expect_threaded ~expected text =
  expect_program_output ~expected (Codegen_support.build_main text)

let () =
  Codegen_support.test "on threads, a branch that crashes leaves the branches after it to run"
    (fun () ->
      match
        Process.run (Codegen_support.build_main Fixtures.Concurrent.crash_in_the_first_branch) []
      with
      | 0, _, _ -> Codegen_support.fail "the crash in the first branch did not end the program"
      | _, output, _ -> Codegen_support.expect_string ~expected:"the second branch ran\n" output);
  Codegen_support.test
    "on threads, calls of a mut implementation by many tasks are mutually exclusive" (fun () ->
      expect_threaded ~expected:"total 40000 after 40000 calls\n"
        Fixtures.Concurrent.tally_called_by_many_tasks);
  Codegen_support.test
    "on threads, calls of a temporary implementation by many tasks are mutually exclusive"
    (fun () ->
      expect_threaded ~expected:"total 40000 after 40000 calls\n"
        Fixtures.Concurrent.temporary_tally_called_by_many_tasks);
  Codegen_support.test
    "on threads, a task that waits on a key runs again when another task wakes the key" (fun () ->
      expect_threaded ~expected:"saw the flag\n" Fixtures.Concurrent.flag_waited_on_and_raised);
  Codegen_support.test "on threads, a return cancels a blocked task and the tasks it has spawned"
    (fun () ->
      expect_threaded ~expected:"5 cancelled true and nested true\n"
        Fixtures.Concurrent.return_cancelling_nested_tasks);
  Codegen_support.test "on threads, tasks take ownership of their items and free the blocks"
    (fun () -> expect_threaded ~expected:"total 1400\n" Fixtures.Concurrent.lengths_of_owned_items)

let expect_with_each_thread_count ~expected text =
  let program = Codegen_support.build_main text in
  List.iter
    (fun workers ->
      Unix.putenv "TRUSS_WORKERS" (string_of_int workers);
      expect_program_output ~expected program)
    (Codegen_support.list_worker_counts ())

let tally = Fixtures.Concurrent.tally

let () =
  Codegen_support.test
    "on threads, nested groups of tasks park, yield, block, and lock with any number of threads"
    (fun () ->
      expect_with_each_thread_count ~expected:"total 2000\n"
        (tally ^ Fixtures.Concurrent.nested_task_groups));
  Codegen_support.test "on threads, each run of a concurrent for has its own drop flags" (fun () ->
      expect_threaded ~expected:"total 3000\n"
        (tally ^ Fixtures.Concurrent.loops_with_drop_flags_run_repeatedly));
  Codegen_support.test
    "on threads, a task that leaves its thread in a coroutine resumes with any number of threads"
    (fun () ->
      expect_with_each_thread_count ~expected:"total 1920\n"
        Fixtures.Concurrent.coroutine_counter_on_many_threads)

let () =
  Codegen_support.test "on threads, more tasks sleep at once than the runtime has threads"
    (fun () ->
      expect_threaded ~expected:"600 woke first, before a sleep ended true\n"
        Fixtures.Concurrent.first_to_wake);
  Codegen_support.test
    "on threads, tasks connect, accept, read, and write on sockets with any number of threads"
    (fun () ->
      expect_with_each_thread_count ~expected:"echoed 16\n"
        ({|use standard.network

|} ^ tally ^ Fixtures.Concurrent.socket_echo_tasks));
  Codegen_support.test "on threads, a read in a task ends at the socket's time limit" (fun () ->
      expect_threaded ~expected:"timed out true\nthe peer closed true\n"
        Fixtures.Concurrent.socket_read_with_a_time_limit)

let child_lines = Fixtures.Concurrent.child_lines

let () =
  Codegen_support.test
    "on threads, tasks read and write the pipes of child processes with any number of threads"
    (fun () ->
      expect_with_each_thread_count
        ~expected:"captured 110890 and 110890\ncaptured from many\nechoed 262144\n"
        (child_lines ^ Fixtures.Concurrent.child_pipe_echo_tasks));
  Codegen_support.test "on one worker, both of a child's outputs are captured whole" (fun () ->
      Unix.putenv "TRUSS_WORKERS" "1";
      expect_threaded ~expected:"captured 110890 and 110890\n"
        (child_lines ^ Fixtures.Concurrent.child_outputs_captured))

let () =
  Codegen_support.test
    "on threads, a cancelled task returns from a call that blocks in the operating system"
    (fun () ->
      expect_threaded ~expected:"run: cancelled\ntimed out\n"
        Fixtures.Concurrent.discarded_sleep_with_a_time_out);
  Codegen_support.test "on threads, a cancelled task returns early from a sleep" (fun () ->
      expect_threaded ~expected:"1 early true\n" Fixtures.Concurrent.nap_with_a_cancelled_branch);
  Codegen_support.test "on threads, an accept in a cancelled task returns the cancelled error"
    (fun () ->
      expect_threaded ~expected:"accept: cancelled\ntimed out\n"
        Fixtures.Concurrent.accept_with_a_time_out);
  Codegen_support.test "on threads, a wait for signals in a cancelled task returns None" (fun () ->
      expect_threaded ~expected:"no signal\ntimed out\n"
        Fixtures.Concurrent.signal_wait_with_a_time_out);
  Codegen_support.test "on threads, a cancelled task returns from a wait for a child's output"
    (fun () ->
      expect_threaded ~expected:"run: cancelled\ntimed out\n"
        Fixtures.Concurrent.captured_sleep_with_a_time_out)

let () =
  Codegen_support.test
    "a child that a task starts has no signal blocked, and SIGPIPE at its default action" (fun () ->
      expect_with_each_thread_count
        ~expected:"ended by SIGTERM, ended by SIGTERM\nended by signal 13, ended by signal 13\n"
        Fixtures.Concurrent.children_signalling_themselves_from_tasks)

let () =
  Codegen_support.test
    "a coroutine runs when resumed, switches back when it suspends, and ends when it returns"
    (fun () ->
      let work : Ground.function_type =
        {
          parameters = [ (Read, Codegen_support.uint64) ];
          return_type = Codegen_support.unit;
          uses = [];
        }
      in
      let environment =
        [
          ( "count",
            Lowered.Pointer
              { target = Codegen_support.value Codegen_support.int32; writable = true } );
        ]
      in
      let count = Codegen_support.at ~projections:[ Deref; Field "count"; Deref ] 2 in
      let add amount = Lowered.Assign (count, Binary (Add, Copy count, amount)) in
      let coroutine =
        Codegen_support.function_ ~parameters:[ 0; 1; 4 ] ~environment
          [
            Codegen_support.local ~name:"environment" (Raw (Nullable_pointer Opaque));
            Codegen_support.local ~name:"item" (Codegen_support.value Codegen_support.uint64);
            Codegen_support.local (Pointer { target = Environment 0; writable = false });
            Codegen_support.local (Codegen_support.value Codegen_support.int32);
            Codegen_support.local ~name:"capabilities" Convention.capabilities;
          ]
          [
            Codegen_support.block
              [
                Assign (Codegen_support.at 2, Use (Codegen_support.copy 0));
                Assign (Codegen_support.at 3, Convert (Codegen_support.copy 1, Integer Int32));
                add (Codegen_support.copy 3);
                Call { target = Intrinsic Coroutine_suspend; arguments = []; result = Discarded };
                add (Codegen_support.constant_int32 10);
              ]
              (Return None);
          ]
      in
      let resume into : Lowered.statement =
        Call
          {
            target = Intrinsic Coroutine_resume;
            arguments = [ Codegen_support.copy 3 ];
            result = Returned (Codegen_support.at into);
          }
      in
      let add_amount amount =
        Lowered.Assign (Codegen_support.at 6, Binary (Add, Codegen_support.copy 6, amount))
      in
      Codegen_support.expect_status 112
        [
          Codegen_support.entry ~nested:[ coroutine ]
            [
              Codegen_support.local ~name:"count" (Codegen_support.value Codegen_support.int32);
              Codegen_support.local (Environment 0);
              Codegen_support.local (Codegen_support.value (Function work));
              Codegen_support.local (Codegen_support.value Codegen_support.uint64);
              Codegen_support.local (Raw Bool);
              Codegen_support.local (Raw Bool);
              Codegen_support.local (Codegen_support.value Codegen_support.int32);
              Codegen_support.local (Codegen_support.value Codegen_support.int32);
              Codegen_support.local (Codegen_support.value Codegen_support.int32);
            ]
            [
              Codegen_support.block
                [
                  Assign (Codegen_support.at 0, Use (Codegen_support.constant_int32 0));
                  Assign
                    ( Codegen_support.at ~projections:[ Field "count" ] 1,
                      Use (Address { place = Codegen_support.at 0; writable = true }) );
                  Assign
                    ( Codegen_support.at 2,
                      Function_value
                        {
                          code = Nested 0;
                          environment =
                            Some (Address { place = Codegen_support.at 1; writable = false });
                        } );
                  Call
                    {
                      target = Intrinsic Coroutine_start;
                      arguments =
                        [
                          Copy (Builtin_records.Function_value.project_code (Codegen_support.at 2));
                          Copy
                            (Builtin_records.Function_value.project_environment
                               (Codegen_support.at 2));
                          Constant (Integer (UInt64, Z.one));
                        ];
                      result = Returned (Codegen_support.at 3);
                    };
                  resume 4;
                  Assign (Codegen_support.at 6, Use (Codegen_support.copy 0));
                  resume 5;
                  Assign (Codegen_support.at 7, Convert (Codegen_support.copy 4, Integer Int32));
                  Assign (Codegen_support.at 8, Convert (Codegen_support.copy 5, Integer Int32));
                  Assign
                    ( Codegen_support.at 7,
                      Binary (Multiply, Codegen_support.copy 7, Codegen_support.constant_int32 100)
                    );
                  Assign
                    ( Codegen_support.at 8,
                      Binary (Multiply, Codegen_support.copy 8, Codegen_support.constant_int32 50)
                    );
                  add_amount (Codegen_support.copy 0);
                  add_amount (Codegen_support.copy 7);
                  add_amount (Codegen_support.copy 8);
                ]
                (Return (Some (Codegen_support.copy 6)));
            ];
        ])
