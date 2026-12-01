let library =
  List.map
    (fun module_ ->
      ( module_,
        List.filter (fun ((file : Path.file), _) -> file.module_ = module_) Standard_library.files
      ))
    (List.sort_uniq compare
       (List.map (fun ((file : Path.file), _) -> file.module_) Standard_library.files))

let solver =
  match Solver.find () with
  | Ok solver -> solver
  | Error message ->
      prerr_endline message;
      exit 1

let name_proving_test module_name = module_name ^ " checks cleanly and proves"

let () =
  let measured =
    List.filter_map
      (fun line ->
        match String.split_on_char '\t' line with
        | [ "" ] -> None
        | [ module_name; seconds ] -> Some (module_name, float_of_string seconds)
        | _ -> failwith ("standard_library_seconds.tsv holds the line " ^ line))
      (String.split_on_char '\n' Standard_library_seconds.text)
  in
  let median =
    match List.sort Float.compare (List.map snd measured) with
    | [] -> 0.
    | sorted -> List.nth sorted (List.length sorted / 2)
  in
  Harness.plan_shares
    (List.map
       (fun ((module_ : Path.module_), _) ->
         let name = Path.show_module module_ in
         (name_proving_test name, Option.value (List.assoc_opt name measured) ~default:median))
       library)

let run_timed label work =
  let start = Unix.gettimeofday () in
  let runs_before = Solver.For_testing.count_queries_run solver in
  let result = work () in
  Printf.printf "%6.1f s, %d queries solved: %s\n%!"
    (Unix.gettimeofday () -. start)
    (Solver.For_testing.count_queries_run solver - runs_before)
    label;
  result

let unread_test = "every fact whose kind is always read has a reader"
let test_in_source_test = "the standard library's source files declare no tests"
let name_lint_test module_name = module_name ^ "'s core forms and MIR keep their invariants"

let has_wanted_test =
  let is_selected name = Harness.is_wanted name && Harness.is_in_share name in
  is_selected unread_test || is_selected test_in_source_test
  || List.exists
       (fun ((module_ : Path.module_), _) ->
         let name = Path.show_module module_ in
         is_selected (name_proving_test name) || is_selected (name_lint_test name))
       library

let () =
  if has_wanted_test then
    let database, finish =
      run_timed "type checking" Workspace.For_testing.open_standard_library_database
    in
    Fun.protect ~finally:finish (fun () ->
        Database.commit database;
        Harness.test unread_test (fun () ->
            match Database.For_testing.list_unread database with
            | [] -> ()
            | unread -> Harness.fail "no unit reads %s" (String.concat ", " unread));
        Harness.test test_in_source_test (fun () ->
            let names = Database.make_name_lookups database in
            List.iter
              (fun ((file : Path.file), _) ->
                List.iter
                  (fun (declaration : Names.declaration) ->
                    match declaration.key.path with
                    | Test { name; _ } ->
                        Harness.fail "%s declares the test %S outside a .tests.truss file"
                          (Path.show_file file) name
                    | _ -> ())
                  (names.list_declarations_in file))
              Standard_library.files);
        let list_clean files =
          List.filter_map
            (fun (file, _) ->
              if Database.list_file_diagnostics database file = [] then Some file else None)
            files
        in
        List.iter
          (fun ((module_ : Path.module_), files) ->
            let name = Path.show_module module_ in
            Harness.test (name_proving_test name) (fun () ->
                run_timed name (fun () ->
                    Database.decide
                      (Database.prove database (In_files (list_clean files)))
                      (Lazy.from_val solver);
                    Database.commit database;
                    match
                      List.concat_map
                        (fun (file, text) ->
                          let source = Source.create ~path:(Path.show_file file) text in
                          List.map
                            (Diagnostic.render ~is_colored:false source)
                            (match Database.list_file_diagnostics database file with
                            | [] -> Database.list_proof_diagnostics database file
                            | errors -> errors))
                        files
                    with
                    | [] -> ()
                    | rendered -> Harness.fail "%s" (String.concat "" rendered)));
            Harness.test (name_lint_test name) (fun () ->
                List.iter
                  (fun file ->
                    ignore (Core_lint.check_file database file);
                    Mir_lint.check_file database file)
                  (list_clean files)))
          library)
