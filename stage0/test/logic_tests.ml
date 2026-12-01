let variable name = Logic.Symbol.Variable { label = name; numbers = [] }

let rec build_shared_sum depth leaf =
  if depth = 0 then leaf
  else
    let half = build_shared_sum (depth - 1) leaf in
    Logic.add half half

let expect_size_limit_bug query =
  match Logic.show_query query with
  | _ -> Harness.fail "expected Compiler_bug.Bug for oversized query"
  | exception Compiler_bug.Bug bug ->
      if bug.stage <> "Prover" || not (String.includes ~affix:"2097152" bug.message) then
        Harness.fail "unexpected bug: %s" (Compiler_bug.to_string bug)

let () =
  Harness.test "normal queries render cleanly" (fun () ->
      let x = variable "x" in
      let query : Logic.query =
        {
          declarations = [ Logic.Constant (x, Logic.Int) ];
          facts = [ Logic.greater_equal (Logic.Symbol x) (Logic.int 0) ];
          goal = Logic.greater_equal (Logic.add (Logic.Symbol x) (Logic.int 1)) (Logic.int 1);
        }
      in
      let rendered = Logic.show_query query in
      if
        not
          (String.includes ~affix:"(declare-fun x0 () Int)\n" rendered
          && String.includes ~affix:"(check-sat)\n" rendered)
      then Harness.fail "unexpected rendered query:\n%s" rendered);
  Harness.test "exponential DAG in goal aborts at the 2 MB query limit" (fun () ->
      let x = variable "x" in
      let huge_sum = build_shared_sum 30 (Logic.Symbol x) in
      let query : Logic.query =
        {
          declarations = [ Logic.Constant (x, Logic.Int) ];
          facts = [];
          goal = Logic.equal huge_sum (Logic.int 0);
        }
      in
      expect_size_limit_bug query);
  Harness.test "many small facts exceeding 2 MB abort at the query limit" (fun () ->
      let x = variable "x" in
      let wide_sum = build_shared_sum 8 (Logic.Symbol x) in
      let fact = Logic.greater_equal wide_sum (Logic.int 0) in
      let facts = List.init 3000 (fun _ -> fact) in
      let query : Logic.query =
        { declarations = [ Logic.Constant (x, Logic.Int) ]; facts; goal = Logic.Boolean true }
      in
      expect_size_limit_bug query)
