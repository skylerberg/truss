type unit_id = Of_definition | Of_path

type definition_stage = {
  stage : Kind.stage;
  unit_id : unit_id;
  applies : Store.definition -> bool;
  run : Tracker.t -> Store.definition -> unit;
}

let reads = Kind.encode_markers [ Reads ]
let file_stages : Kind.stage list = [ Parse; Check_imports ]
let references = Kind.encode_markers [ References ]

let read_file (database : Tracker.t) id =
  match Store.find_file database.store Main ~id with
  | Some file -> (Declarations.decode_file file.key, file.text)
  | None -> Compiler_bug.raise_bug ~stage:"Database" "a stale file has no row"

let parse (file : Path.file) text =
  Parser.parse_source (Source.create ~path:(Path.show_file file) text)

type namespace_snapshot = {
  entries : (int * string, Path.module_ * Names.entry option) Hashtbl.t;
  modules : (int, Path.module_ * bool) Hashtbl.t;
}

let create_namespace_snapshot () = { entries = Hashtbl.create 16; modules = Hashtbl.create 4 }

let snapshot_namespace (database : Tracker.t) snapshot (module_ : Path.module_) names =
  let symbols = (Lookups.make_names database Tracker.untracked).symbols in
  let module_id = Ids.of_module module_ in
  if not (Hashtbl.mem snapshot.modules module_id) then
    Hashtbl.replace snapshot.modules module_id (module_, symbols.module_exists module_);
  List.iter
    (fun name ->
      if not (Hashtbl.mem snapshot.entries (module_id, name)) then
        Hashtbl.replace snapshot.entries (module_id, name) (module_, symbols.find_entry module_ name))
    names

let mark_changed_namespace_readers (database : Tracker.t) snapshot =
  let symbols = (Lookups.make_names database Tracker.untracked).symbols in
  Hashtbl.iter
    (fun (module_id, name) (module_, entry_before) ->
      if symbols.find_entry module_ name <> entry_before then
        Tracker.mark_readers database (Lookup Entry) module_id name)
    snapshot.entries;
  Hashtbl.iter
    (fun module_id (module_, existed) ->
      if symbols.module_exists module_ <> existed then
        Tracker.mark_readers database (Lookup Module) module_id "")
    snapshot.modules

let replace_entries (database : Tracker.t) snapshot ~source (module_ : Path.module_) ~file_name
    entries =
  let entries = List.mapi (Declarations.encode_entry ~source ~module_ ~file_name) entries in
  let entries_before = Store.list_file_entries database.store ~file:source in
  let is_changed = entries_before <> entries in
  if is_changed then begin
    let list_names rows = List.map (fun (entry : Store.entry) -> entry.name) rows in
    snapshot_namespace database snapshot module_
      (List.sort_uniq String.compare (list_names entries_before @ list_names entries));
    Store.replace_file_entries database.store ~file:source entries
  end;
  is_changed

let replace_entries_now (database : Tracker.t) ~source module_ ~file_name entries =
  let snapshot = create_namespace_snapshot () in
  ignore (replace_entries database snapshot ~source module_ ~file_name entries);
  mark_changed_namespace_readers database snapshot

let replace_builtin_entries database =
  replace_entries_now database
    ~source:(Ids.of_module Well_known.intrinsic_module)
    Well_known.intrinsic_module ~file_name:"" Resolve.Namespace.builtin_entries

let run_parse snapshot (database : Tracker.t) id =
  let file, text = read_file database id in
  let tree, is_diagnosed_otherwise =
    Tracker.record_reported database Parse id (fun recorder ->
        recorder.note Reads (Lookup Source) id "";
        let tree, diagnostics = parse file text in
        List.iter
          (fun diagnostic -> recorder.report (On_file (file, Renderer.Syntax diagnostic)))
          diagnostics;
        tree)
  in
  let is_named_otherwise =
    replace_entries database snapshot ~source:id file.module_ ~file_name:file.name
      (Resolve.Namespace.list_entries tree)
  in
  Tracker.report Parse id ~is_changed:(is_diagnosed_otherwise || is_named_otherwise)

let write_file (database : Tracker.t) ~package (file : Path.file) text =
  let id = Ids.of_file file and module_id = Ids.of_module file.module_ in
  let existed =
    (Lookups.make_names database Tracker.untracked).symbols.module_exists file.module_
  in
  let is_new = Option.is_none (Store.find_file database.store Main ~id) in
  Store.replace_file database.store
    { id; package; module_ = module_id; name = file.name; key = Ids.encode file; text };
  Store.replace_module database.store ~id:module_id ~package ~name:(Path.show_module file.module_)
    ~key:(Ids.encode file.module_);
  List.iter (fun stage -> Tracker.mark_stale database stage id) file_stages;
  Tracker.mark_stale database Declare module_id;
  Tracker.mark_readers database (Lookup Source) id "";
  if is_new then Tracker.mark_readers database (Lookup Files) module_id "";
  if not existed then Tracker.mark_readers database (Lookup Module) module_id ""

let remove_file (database : Tracker.t) (file : Path.file) =
  let id = Ids.of_file file and module_id = Ids.of_module file.module_ in
  if Option.is_some (Store.find_file database.store Main ~id) then begin
    Store.remove_file database.store ~id;
    replace_entries_now database ~source:id file.module_ ~file_name:file.name [];
    Store.replace_imports database.store ~file:id [];
    List.iter (fun stage -> Tracker.forget database stage id) file_stages;
    Tracker.mark_stale database Declare module_id;
    Tracker.mark_readers database (Lookup Source) id "";
    Tracker.mark_readers database (Lookup Files) module_id "";
    if not ((Lookups.make_names database Tracker.untracked).symbols.module_exists file.module_) then
      Tracker.mark_readers database (Lookup Module) module_id ""
  end

let is_unresolved : Tracker.state option -> bool = function
  | Some (Has_failed | Is_blocked) -> true
  | Some Has_value | None -> false

let is_synthetic_definition (database : Tracker.t) (row : Store.definition) =
  match Store.find_spans database.store Main ~definition:row.id with
  | Some encoded ->
      Source.Definition_span.is_synthetic
        (Marshal.from_string encoded 0 : Source.Definition_span.t array)
  | None -> false

let show_synthesized_error (description : Catalog.description) =
  Diagnostic.Code.name description.code
  ^ ": "
  ^ String.concat ""
      (List.map
         (function Catalog.Text text -> text | Quote _ | Quote_over _ -> "_")
         description.message)

let report_on_definition database (recorder : Tracker.recorder) (row : Store.definition) diagnostics
    =
  if diagnostics <> [] then
    let key = Declarations.decode_key row.key in
    if not (is_synthetic_definition database row) then
      List.iter (fun diagnostic -> recorder.report (On_definition (key, diagnostic))) diagnostics
    else
      Option.iter
        (fun error ->
          Compiler_bug.raise_bug ~stage:"Database" "the synthesized %s has the error %s"
            (Path.show_key key)
            (show_synthesized_error (Catalog.describe error)))
        (List.find_opt Catalog.is_error diagnostics)

let run_resolve (database : Tracker.t) (row : Store.definition) =
  let key = Declarations.decode_key row.key in
  let is_trait = Declarations.decode_kind row.kind = Trait in
  let outcomes, trait_header =
    Tracker.record database Resolve row.id (fun recorder ->
        let names = Lookups.make_names database recorder in
        let outcomes =
          List.map
            (fun (section, outcome) ->
              match (outcome : (Resolve.resolution, _) result option) with
              | Some (Ok { resolved; used_imports }) ->
                  List.iter
                    (fun path ->
                      if not (Path.equal path key.path) then
                        recorder.note References (Entity Definition) (Ids.of_path path) "")
                    (Resolve.list_referenced_definitions resolved);
                  Option.iter
                    (fun file ->
                      List.iter (recorder.note References (Entity Import) file) used_imports)
                    row.file;
                  (section, Tracker.Value resolved)
              | Some (Error diagnostics) ->
                  report_on_definition database recorder row diagnostics;
                  (section, Failed)
              | None -> (section, Blocked))
            (Resolve.resolve names key)
        in
        let trait_header =
          if not is_trait then None
          else
            match List.assoc_opt Resolve.Interface outcomes with
            | Some (Tracker.Value resolved) -> (
                match Resolve.make_trait_header (names.read_definition key) resolved with
                | Some header -> Some (Tracker.Value header)
                | None -> Some Blocked)
            | Some (Failed | Blocked) | None -> Some Blocked
        in
        (outcomes, trait_header))
  in
  let states_before =
    List.map
      (fun (section, outcome) ->
        Tracker.write database (Facts.resolved section) ~id:row.id (Some outcome))
      outcomes
  in
  if is_trait then ignore (Tracker.write database Facts.trait_header ~id:row.id trait_header);
  let is_unresolved_now =
    List.exists
      (fun (_, outcome) -> match outcome with Tracker.Value _ -> false | Failed | Blocked -> true)
      outcomes
  in
  if List.exists is_unresolved states_before <> is_unresolved_now then
    Option.iter (fun file -> Tracker.mark_readers database (Selection Unresolved) file "") row.file

let drain_check_imports (database : Tracker.t) ?on_bug ids =
  if ids <> [] then begin
    let file_rows = Hashtbl.create (List.length ids) in
    List.iter
      (fun (row : Store.import_check_file) ->
        Hashtbl.replace file_rows row.id (Declarations.decode_file row.key, row.hides_unused))
      (Store.list_import_check_files database.store ~parse_stage:(Kind.rank_stage Parse) ~files:ids);
    let imports_by_file = Hashtbl.create (List.length ids) in
    List.iter
      (fun (file_id, import) ->
        Hashtbl.add imports_by_file file_id (Declarations.decode_import import))
      (Store.list_imports_by_files database.store Main ~files:ids);
    let files_with_imports =
      List.filter_map
        (fun id ->
          Option.bind (Hashtbl.find_opt file_rows id) (fun (file, hides_unused) ->
              match List.rev (Hashtbl.find_all imports_by_file id) with
              | [] -> None
              | imports -> Some (id, file, hides_unused, imports)))
        ids
    in
    let used_by_file = Hashtbl.create (max 8 (List.length files_with_imports)) in
    let files_needing_used =
      List.filter_map
        (fun (id, _, hides_unused, _) -> if hides_unused then None else Some id)
        files_with_imports
    in
    List.iter
      (fun (file_id, name) -> Hashtbl.add used_by_file file_id name)
      (Store.list_names_of_edges_into_many database.store
         ~kind:(Kind.rank_target (Entity Import))
         ~ids:files_needing_used ~markers:references);
    let dependencies_by_package = Hashtbl.create 4 in
    List.iter
      (fun (row : Store.dependency) ->
        match (Path.parse_package row.package, Path.parse_package row.dependency) with
        | Some package, Some dependency -> Hashtbl.add dependencies_by_package package dependency
        | _ -> ())
      (Store.list_dependencies_by_packages database.store Main
         ~packages:
           (List.map Path.show_package
              (List.sort_uniq Path.compare_package
                 (List.map
                    (fun (_, (file : Path.file), _, _) -> file.module_.package)
                    files_with_imports))));
    let existing_modules = Hashtbl.create 16 in
    List.iter
      (fun module_id -> Hashtbl.replace existing_modules module_id ())
      (Store.list_existing_modules database.store
         ~modules:
           (List.map
              (fun (module_ : Path.module_) -> (module_.package, Ids.of_module module_))
              (List.sort_uniq compare
                 (List.concat_map
                    (fun (_, _, _, imports) ->
                      List.map (fun (import : Resolve.Namespace.import) -> import.module_) imports)
                    files_with_imports))));
    let local_entries = Hashtbl.create 16 in
    List.iter
      (fun (entry : Store.entry) ->
        let pair = (entry.module_, entry.name) in
        let is_earlier =
          match Hashtbl.find_opt local_entries pair with
          | None -> true
          | Some (current : Store.entry) -> (
              match String.compare entry.file_name current.file_name with
              | 0 -> entry.position < current.position
              | order -> order < 0)
        in
        if is_earlier then Hashtbl.replace local_entries pair entry)
      (Store.list_entries_by_module_and_name database.store Main
         ~pairs:
           (List.sort_uniq compare
              (List.concat_map
                 (fun (_, (file : Path.file), _, imports) ->
                   let module_id = Ids.of_module file.module_ in
                   List.map
                     (fun (import : Resolve.Namespace.import) -> (module_id, import.name))
                     imports)
                 files_with_imports)));
    List.iter
      (fun (id, is_changed) -> Tracker.report Check_imports id ~is_changed)
      (Tracker.run_batch database ?on_bug Check_imports ids ~compute:(fun id recorder ->
           let file, hides_unused =
             match Hashtbl.find_opt file_rows id with
             | Some row -> row
             | None -> Compiler_bug.raise_bug ~stage:"Database" "a stale file has no row"
           in
           recorder.note Reads (Selection Unresolved) id "";
           recorder.note Reads (Selection Import_references) id "";
           let used = if hides_unused then None else Some (Hashtbl.find_all used_by_file id) in
           match List.rev (Hashtbl.find_all imports_by_file id) with
           | [] -> ()
           | imports ->
               let package = file.module_.package in
               recorder.note Reads (Lookup Dependencies) (Ids.of_package package) "";
               let dependencies = List.rev (Hashtbl.find_all dependencies_by_package package) in
               let module_id = Ids.of_module file.module_ in
               let checked_imports =
                 List.map
                   (fun (import : Resolve.Namespace.import) : Resolve.checked_import ->
                     let target_module_id = Ids.of_module import.module_ in
                     recorder.note Reads (Lookup Module) target_module_id "";
                     recorder.note Reads (Lookup Entry) module_id import.name;
                     {
                       import;
                       module_exists = Hashtbl.mem existing_modules target_module_id;
                       local_entry =
                         Option.map Declarations.decode_entry
                           (Hashtbl.find_opt local_entries (module_id, import.name));
                     })
                   imports
               in
               List.iter
                 (fun import -> recorder.report (On_file (file, Renderer.Import import)))
                 (Resolve.list_file_diagnostics ~module_:file.module_ ~dependencies ~used
                    checked_imports)))
  end

let block compute = try compute () with Tracker.Reads_failed_fact -> (Tracker.Blocked, [])

let run_fact database stage fact (row : Store.definition) ~id compute =
  let outcome =
    Tracker.record database stage id (fun recorder ->
        let outcome, diagnostics = block (fun () -> compute recorder) in
        report_on_definition database recorder row diagnostics;
        outcome)
  in
  ignore (Tracker.write database fact ~id (Some outcome))

let run_constant_value database (row : Store.definition) =
  let key = Declarations.decode_key row.key in
  run_fact database Evaluate_constant Facts.constant_value row ~id:row.path (fun recorder ->
      ( Value
          (Interface.Constants.evaluate_constant
             (Lookups.make_elaboration database recorder ~is_checked:false)
             key.path),
        [] ))

let of_interface diagnostics = List.map (fun diagnostic -> Catalog.Interface diagnostic) diagnostics

let run_header database (row : Store.definition) =
  let key = Declarations.decode_key row.key in
  run_fact database Elaborate_header Facts.header row ~id:row.id (fun recorder ->
      match
        Interface.Elaborator.elaborate_header
          (Lookups.make_elaboration database recorder ~is_checked:false)
          key
      with
      | Ok header -> (Value header, [])
      | Error [] -> (Blocked, [])
      | Error diagnostics -> (Failed, of_interface diagnostics))

let run_elaborate database (row : Store.definition) =
  let key = Declarations.decode_key row.key in
  run_fact database Elaborate Facts.elaborated row ~id:row.id (fun recorder ->
      let elaborated =
        Interface.Elaborator.elaborate_definition
          (Lookups.make_elaboration database recorder ~is_checked:false)
          key
      in
      match (elaborated.diagnostics, elaborated.interface) with
      | [], Error_interface _ -> (Blocked, [])
      | [], _ -> (Value elaborated, [])
      | diagnostics, _ -> (Failed, of_interface diagnostics))

let find_type_interface lookups path =
  try Interface.Definition.find_type_interface lookups path with Tracker.Reads_failed_fact -> None

let run_type_facts (database : Tracker.t) paths =
  let facts =
    Tracker.record_group database Compute_type_facts (List.map Ids.of_path paths)
      ~own:[ Type_facts ] (fun recorder ->
        let lookups = Lookups.make_interface database recorder ~is_checked:false in
        let interfaces = List.map (fun path -> (path, find_type_interface lookups path)) paths in
        if List.for_all (fun (_, interface) -> Option.is_some interface) interfaces then
          try
            Some
              (Interface.Properties.compute_component_facts lookups
                 (List.filter_map
                    (fun (path, interface) ->
                      Option.map (fun interface -> (path, interface)) interface)
                    interfaces))
          with Tracker.Reads_failed_fact -> None
        else None)
  in
  List.iter
    (fun path ->
      let outcome : _ Tracker.outcome =
        match facts with
        | Some facts -> (
            match List.assoc_opt path facts with
            | Some facts -> Value facts
            | None ->
                Compiler_bug.raise_bug ~stage:"Database" "the type facts of a component omit %s"
                  (Path.show path))
        | None -> Blocked
      in
      ignore (Tracker.write database Facts.type_facts ~id:(Ids.of_path path) (Some outcome)))
    paths

let run_check_signature database (row : Store.definition) =
  let key = Declarations.decode_key row.key in
  run_fact database Check_signature Facts.signature_check row ~id:row.id (fun recorder ->
      match
        Tracker.read database recorder Facts.elaborated.whole key.module_.package ~id:row.id
      with
      | Value _ -> (
          match
            Interface.Check.list_diagnostics
              (Lookups.make_elaboration database recorder ~is_checked:false)
              key
          with
          | [] -> (Value (), [])
          | diagnostics -> (Failed, of_interface diagnostics))
      | Failed | Blocked -> (Blocked, []))

let check_types check database recorder key =
  match check (Lookups.make_infer database recorder) key with
  | Ok (checked, warnings) -> (Tracker.Value checked, warnings)
  | Error [] -> (Tracker.Blocked, [])
  | Error descriptions -> (Tracker.Failed, descriptions)

let run_check_contract database (row : Store.definition) =
  let key = Declarations.decode_key row.key in
  run_fact database Check_contract Facts.contract row ~id:row.id (fun recorder ->
      match check_types Infer.check_contract database recorder key with
      | Value (contract : Infer.contract), diagnostics ->
          let form = contract.checked.form in
          let type_interface =
            match form.definition with
            | Type _ ->
                Interface.Definition.find_type_interface
                  (Lookups.make_interface database recorder ~is_checked:true)
                  key.path
            | Function _ | Trait _ | Constant _ | Test _ | Law_proof _ | Empty -> None
          in
          let mir = Mir_builder.make_contract_part ?type_interface key.path form in
          (Value { Facts.checked = contract; mir }, diagnostics)
      | Failed, diagnostics -> (Failed, diagnostics)
      | Blocked, diagnostics -> (Blocked, diagnostics))

let is_checked_for_instantiation (row : Store.definition) =
  row.is_generic && row.ordinal = 0
  && match Declarations.decode_kind row.kind with Function | Method -> true | _ -> false

let run_check_ownership database (row : Store.definition) =
  let key = Declarations.decode_key row.key in
  run_fact database Check_ownership Facts.ownership row ~id:row.id (fun recorder ->
      let result = Ownership.check (Lookups.make_ownership database recorder) key in
      if List.exists Catalog.is_error result.diagnostics then (Failed, result.diagnostics)
      else (Value result.must_be_disjoint, result.diagnostics))

let run_list_calls database (row : Store.definition) =
  let path = (Declarations.decode_key row.key).path in
  run_fact database List_calls Facts.call_node row ~id:row.path (fun recorder ->
      let lookups = Lookups.make_call_edges database recorder in
      let callees = Call_edges.list_path_edges lookups path in
      let note marker target = recorder.note marker (Entity Definition) (Ids.of_path target) "" in
      List.iter (note Calls) callees;
      List.iter (note Assumes) (Call_edges.list_assumed_paths lookups path);
      ( Value
          {
            Facts.callees;
            needs_termination_verdict =
              (try Size_change.needs_termination_verdict lookups.interface path
               with Tracker.Reads_failed_fact -> true);
          },
        [] ))

let needs_termination_verdict (database : Tracker.t) (id, path) =
  match
    Tracker.find database Tracker.untracked Facts.needs_termination_verdict
      (Path.locate_package path) ~id
  with
  | Some (Value needs_verdict) -> needs_verdict
  | Some (Failed | Blocked) | None -> true

let summarize_member (database : Tracker.t) (id, path) =
  Tracker.record database Group_recursion id (fun recorder ->
      try Size_change.summarize (Lookups.make_call_edges database recorder) path
      with Tracker.Reads_failed_fact -> { Size_change.sites = []; ranked_parameters = [] })

let decide_termination database members =
  if List.exists (needs_termination_verdict database) members then
    Size_change.decide
      (List.map (fun ((_, path) as member) -> (path, summarize_member database member)) members)
  else begin
    Tracker.record_group database Group_recursion (List.map fst members) ~own:[] ignore;
    []
  end

module Integer_node = struct
  type t = int

  let equal = Int.equal
  let hash = Hashtbl.hash
  let compare = Int.compare
end

let group_recursion (database : Tracker.t) ~is_node (rows : Store.definition list) =
  let rank = Kind.rank_stage Group_recursion in
  List.iter
    (fun package ->
      let package_name = Path.show_package package in
      let seeds =
        List.filter_map
          (fun (row : Store.definition) ->
            if row.package = package_name then Some row.path else None)
          rows
      in
      if seeds <> [] then begin
        let nodes = Store.list_cycle_nodes database.store Tracker.proof_graph ~seeds in
        let edges = Store.list_proof_edges database.store Tracker.proof_graph ~nodes in
        let group ~follows =
          let successors = Hashtbl.create 64 in
          List.iter
            (fun (edge : Store.proof_edge) ->
              if follows edge.markers then Hashtbl.add successors edge.source edge.target)
            edges;
          let members_of = Hashtbl.create 64 in
          List.iter
            (fun component ->
              match component with
              | [ single ] ->
                  if List.mem single (Hashtbl.find_all successors single) then
                    Hashtbl.replace members_of single component
              | members ->
                  List.iter (fun member -> Hashtbl.replace members_of member members) members)
            (Strongly_connected.list_components
               (module Integer_node)
               ~list_successors:(Hashtbl.find_all successors) nodes);
          members_of
        in
        let recursion_groups = group ~follows:(fun markers -> Kind.has_marker markers Calls)
        and proof_groups = group ~follows:(fun _ -> true) in
        let paths = Hashtbl.create 64 in
        List.iter
          (fun (id, key) -> Hashtbl.replace paths id (Declarations.decode_key key).path)
          (Store.list_keys_of_paths database.store
             ~paths:
               (List.sort_uniq Int.compare
                  (Hashtbl.fold (fun _ members ids -> members @ ids) proof_groups [])));
        let targets =
          List.sort_uniq Int.compare
            (seeds @ List.filter (fun node -> is_node ~package:package_name node) nodes)
        in
        let ungrouped = List.filter (fun node -> not (Hashtbl.mem recursion_groups node)) targets in
        if ungrouped <> [] then
          Tracker.record_group database Group_recursion ungrouped ~own:[] ignore;
        let write fact groups node =
          ignore
            (Tracker.write database fact ~id:node
               (Option.map
                  (fun members : Path.t list Tracker.outcome ->
                    Value
                      (List.sort Path.compare (List.filter_map (Hashtbl.find_opt paths) members)))
                  (Hashtbl.find_opt groups node)))
        in
        let verdicts = Hashtbl.create 16 in
        let decide members =
          match Hashtbl.find_opt verdicts members with
          | Some decided -> decided
          | None ->
              let decided =
                decide_termination database
                  (List.filter_map
                     (fun member ->
                       Option.map (fun path -> (member, path)) (Hashtbl.find_opt paths member))
                     members)
              in
              Hashtbl.replace verdicts members decided;
              decided
        in
        let write_termination node =
          ignore
            (Tracker.write database Facts.termination ~id:node
               (Option.bind (Hashtbl.find_opt recursion_groups node) (fun members ->
                    let verdicts = decide members in
                    Option.bind (Hashtbl.find_opt paths node) (fun path ->
                        Option.map
                          (fun (_, verdict) : Size_change.verdict Tracker.outcome -> Value verdict)
                          (List.find_opt (fun (member, _) -> Path.equal member path) verdicts)))))
        in
        List.iter
          (fun node ->
            ignore (Store.unmark_stale database.store ~stage:rank ~id:node);
            write Facts.recursion_group recursion_groups node;
            write Facts.proof_group proof_groups node;
            write_termination node)
          targets
      end)
    (Store.list_project database.store)

let check_package_units database stage ~unit checks =
  let (), is_diagnosed_otherwise =
    Tracker.record_reported database stage unit (fun recorder ->
        let lookups = Lookups.make_package_checks database recorder in
        List.iter
          (fun check ->
            List.iter
              (fun ({ key; diagnostic } : Package_checks.placed) ->
                recorder.report (On_definition (key, diagnostic)))
              (try Package_checks.run lookups check with Tracker.Reads_failed_fact -> []))
          checks)
  in
  Tracker.report stage unit ~is_changed:is_diagnosed_otherwise

let run_definition_checks stage make_checks database (row : Store.definition) =
  check_package_units database stage ~unit:row.id (make_checks (Declarations.decode_key row.key))

let run_definition_check stage make_check =
  run_definition_checks stage (fun key -> [ make_check key ])

let check_classified (database : Tracker.t) stage classified =
  List.iter
    (fun (unit, reported) ->
      match reported with
      | Some check -> check_package_units database stage ~unit [ check ]
      | None ->
          Tracker.report_computed stage [ unit ];
          if Store.has_diagnostic database.store ~stage:(Kind.rank_stage stage) ~unit then
            Tracker.forget database stage unit)
    classified

let classify_together (database : Tracker.t) classify (rows : Store.definition list) =
  classify
    (Lookups.make_package_checks database Tracker.untracked)
    (List.map Declarations.decode_declaration rows)

let classify_uses database rows =
  check_classified database Check_package_usage
    (List.map
       (fun ((declaration : Names.declaration), (use : Package_checks.use)) ->
         ( Ids.of_path declaration.key.path,
           match use with
           | Unused _ -> Some (Package_checks.Definition_use (declaration.key, use))
           | Used -> None ))
       (classify_together database Package_checks.classify_uses rows))

let find_growing_cycles database rows =
  check_classified database Check_instantiation
    (List.map
       (fun ((key : Names.key), grows_on_a_cycle) ->
         (Ids.of_key key, if grows_on_a_cycle then Some (Package_checks.Instantiation key) else None))
       (classify_together database Package_checks.find_growing_cycles rows))

let item_kind = Kind.rank_target (Entity Item)

let item_stages : Kind.stage list =
  [ Lower; Key_tests; Evaluate; Run_test; Render Development; Render Release ]

let item_graph : Store.item_graph =
  {
    lower_kind = Kind.rank_stage Lower;
    evaluate_kind = Kind.rank_stage Evaluate;
    item_kind;
    references = Kind.encode_markers [ References ];
    roots = Kind.encode_markers [ Roots; Asserts ];
    rooting_stages =
      [ (Kind.rank_stage Declare, Module_unit); (Kind.rank_stage Check_body, Definition_unit) ];
  }

let evaluation_graph =
  { item_graph with rooting_stages = [ (Kind.rank_stage Check_body, Definition_unit) ] }

let exported_evaluation_graph = { evaluation_graph with roots = Kind.encode_markers [ Roots ] }
let mark_owned_root : Lowered.Item.t -> Kind.marker = function Assertion _ -> Asserts | _ -> Roots

let ensure_item (database : Tracker.t) (item : Lowered.Item.t) =
  let id = Ids.of_item item in
  if
    Store.insert_item database.store
      {
        id;
        key = Ids.encode item;
        label = Lowered.Item.to_string item;
        definition = Option.map Ids.of_path (Lowered.Item.find_definition item);
      }
  then List.iter (fun stage -> Tracker.mark_stale database stage id) item_stages

let list_item_targets (database : Tracker.t) stage id =
  List.filter_map
    (fun (edge : Store.edge) -> if edge.target.kind = item_kind then Some edge.target.id else None)
    (Store.list_edges database.store Main ~source:(Tracker.locate_unit stage id))

let rec collect_items (database : Tracker.t) candidates =
  List.iter
    (fun id ->
      if
        Option.is_some (Store.find_item_key database.store ~id)
        && not (Store.is_item_live database.store item_graph ~item:id ~over:Every_edge)
      then begin
        let referenced = list_item_targets database Lower id in
        List.iter (fun stage -> Tracker.forget database stage id) item_stages;
        Store.remove_item database.store ~id;
        collect_items database referenced
      end)
    candidates

let follow_item_edges database ~items (changes : Store.edge_change list) =
  let items_by_id = Hashtbl.create 16 in
  List.iter (fun item -> Hashtbl.replace items_by_id (Ids.of_item item) item) items;
  collect_items database
    (List.filter_map
       (fun (change : Store.edge_change) ->
         if change.changed.kind <> item_kind then None
         else if change.after = 0 then Some change.changed.id
         else begin
           Option.iter (ensure_item database) (Hashtbl.find_opt items_by_id change.changed.id);
           None
         end)
       changes)

let list_owned_roots (database : Tracker.t) recorder (interface : Interface.Lookups.t)
    (row : Store.definition) (key : Names.key) body =
  if Result.is_error Libc.host || row.ordinal <> 0 then []
  else
    List.map Lookups.make_evaluation_item
      (Prover.list_owned_evaluations interface key.path ~body
         ~defaults:
           (match Mir.read_defaults (Lookups.make_mir database recorder) key.path with
           | Some { form = defaults; _ } -> defaults
           | None -> []))

let check_body database recorder (row : Store.definition) key =
  let package = Ids.of_package key.Names.module_.package in
  let contract =
    Tracker.read_value database recorder Facts.checked_contract key.module_.package ~id:row.id
  in
  let outcome, diagnostics =
    check_types (fun lookups key -> Infer.check_body lookups key contract) database recorder key
  in
  match outcome with
  | Value (checked : Infer.checked) ->
      let elaboration = Lookups.make_elaboration database recorder ~is_checked:true in
      let definition = elaboration.names.read_definition key in
      List.iter
        (fun used -> recorder.note References (Entity Package) package (Path.show_package used))
        checked.used_packages;
      List.iter
        (fun path -> recorder.note References (Entity Definition) (Ids.of_path path) "")
        (Package_checks.list_uses checked.form
        @ Inspect.References.list_named_members checked.tables definition);
      List.iter
        (fun path -> recorder.note Names_as_value (Entity Definition) (Ids.of_path path) "")
        (Package_checks.list_function_values checked.form);
      if is_checked_for_instantiation row then
        List.iter
          (fun (callee, grows) ->
            let note marker = recorder.note marker (Entity Definition) (Ids.of_path callee) "" in
            note Instantiates;
            if grows then note Grows)
          (Package_checks.list_instantiations key checked.form);
      let interface = elaboration.interface.read_interface key in
      let mir = Mir_builder.make_body_part ~interface checked.form in
      let usage_diagnostics =
        try
          let resolved =
            Resolve.merge
              (List.map (fun section -> elaboration.read_resolved section key) Resolve.sections)
          in
          Usage.check elaboration.interface ~elaboration ~names:elaboration.names key ~definition
            ~resolved ~tables:checked.tables ~capability_uses:checked.capability_uses
        with Tracker.Reads_failed_fact -> []
      in
      ( Tracker.Value ({ checked; mir } : Facts.checked_body),
        list_owned_roots database recorder elaboration.interface row key mir,
        diagnostics @ usage_diagnostics )
  | Failed -> (Failed, [], diagnostics)
  | Blocked -> (Blocked, [], diagnostics)

let run_check_body (database : Tracker.t) (row : Store.definition) =
  let key = Declarations.decode_key row.key in
  let (outcome, roots), changes =
    Tracker.record_observed database Check_body row.id (fun recorder ->
        let outcome, roots, diagnostics =
          try check_body database recorder row key
          with Tracker.Reads_failed_fact -> (Blocked, [], [])
        in
        report_on_definition database recorder row diagnostics;
        List.iter
          (fun root -> recorder.note (mark_owned_root root) (Entity Item) (Ids.of_item root) "")
          roots;
        (outcome, roots))
  in
  ignore (Tracker.write database Facts.body ~id:row.id (Some outcome));
  follow_item_edges database ~items:roots changes

type note = Kind.marker * Kind.target * int * string
type translated = { proof : Prover.proof option; notes : note list }

let translate_row (database : Tracker.t) (row : Store.definition) =
  let notes = ref [] in
  let recorder : Tracker.recorder =
    {
      Tracker.untracked with
      note = (fun marker target id name -> notes := (marker, target, id, name) :: !notes);
    }
  in
  match Prover.prove (Lookups.make_proof database recorder) (Declarations.decode_key row.key) with
  | proof -> Ok { proof = Some proof; notes = List.rev !notes }
  | exception Tracker.Reads_failed_fact -> Ok { proof = None; notes = List.rev !notes }
  | exception ((Compiler_bug.Bug _ | Interface.Properties.Recursion_limit _) as raised) ->
      Error raised

let list_distinct_solver_runs (solved : Solver.solved list) =
  let listed = Hashtbl.create 16 in
  List.concat_map
    (fun (solved : Solver.solved) ->
      List.filter_map
        (fun (run : Solver.run) : Store.solver_run option ->
          if Hashtbl.mem listed run.input_hash then None
          else begin
            Hashtbl.replace listed run.input_hash ();
            Some { input_hash = run.input_hash; output = run.output }
          end)
        solved.runs)
    solved

let split_by_counts counts values =
  let remaining = ref values in
  List.map
    (fun count ->
      let own = List.take count !remaining in
      remaining := List.drop count !remaining;
      own)
    counts

type solved = {
  answers : Solver.answer list;
  refutations : Solver.answer list;
  solver_runs : Store.solver_run list;
}

let max_cached_solver_outputs = 100_000
let prove_batch_definitions = 32
let prove_batch_obligations = 64

let solve_batch (database : Tracker.t) solver outputs
    (batch : (Store.definition * (translated, exn) result) list) =
  if Hashtbl.length outputs > max_cached_solver_outputs then Hashtbl.reset outputs;
  List.iter
    (fun ((row : Store.definition), _) ->
      List.iter
        (fun (run : Store.solver_run) -> Hashtbl.replace outputs run.input_hash run.output)
        (Store.list_solver_runs database.store ~definition:row.id))
    batch;
  let find_output input_hash = Hashtbl.find_opt outputs input_hash in
  let proofs =
    List.map
      (fun (_, translated) -> match translated with Ok { proof; _ } -> proof | Error _ -> None)
      batch
  in
  let solve_each requests =
    split_by_counts (List.map List.length requests)
      (Solver.solve_all ~find_output solver (List.concat requests))
  in
  let list_answers = List.map (fun (solved : Solver.solved) -> solved.answer) in
  let solved_requests =
    solve_each (List.map (function Some proof -> Prover.list_requests proof | None -> []) proofs)
  in
  let solved_refutations =
    solve_each
      (List.map2
         (fun proof solved ->
           match proof with
           | Some proof -> Prover.list_refutation_requests proof (list_answers solved)
           | None -> [])
         proofs solved_requests)
  in
  List.map2
    (fun requests refutations ->
      let solver_runs = list_distinct_solver_runs (requests @ refutations) in
      List.iter
        (fun (run : Store.solver_run) -> Hashtbl.replace outputs run.input_hash run.output)
        solver_runs;
      { answers = list_answers requests; refutations = list_answers refutations; solver_runs })
    solved_requests solved_refutations

let encode_verdict ({ site; is_proven; trusts_compiled_code; failure } : Prover.proof_state) :
    Store.verdict =
  {
    code = Diagnostic.Code.name (Catalog.describe (Prover site)).code;
    site = Marshal.to_string site [];
    is_proven;
    trusts_compiled_code;
    failure = Option.map (fun failure -> Marshal.to_string failure []) failure;
  }

let list_holes : Prover.proof option -> Store.hole list = function
  | Some (Obligations outcome) ->
      List.map
        (fun ((home : Names.key), location) : Store.hole ->
          { home = Ids.of_key home; location = Marshal.to_string location [] })
        outcome.holes
  | Some (Unsupported _ | Not_proven_here) | None -> []

let record_proof (database : Tracker.t) (row : Store.definition) translated solved =
  match translated with
  | Error raised -> raise raised
  | Ok { proof; notes } ->
      let states =
        Tracker.record database Prove row.id (fun recorder ->
            List.iter (fun (marker, target, id, name) -> recorder.note marker target id name) notes;
            match proof with
            | Some proof ->
                Prover.list_proof_states proof ~answers:solved.answers
                  ~refutations:solved.refutations
            | None -> [])
      in
      ignore
        (Tracker.write database Facts.proof ~id:row.id
           (Some (if Option.is_some proof then Tracker.Value () else Blocked)));
      Store.replace_holes database.store ~definition:row.id (list_holes proof);
      Store.replace_solver_runs database.store ~definition:row.id solved.solver_runs;
      ignore
        (Store.replace_verdicts database.store ~definition:row.id (List.map encode_verdict states))

let read_item (database : Tracker.t) id : Lowered.Item.t =
  match Store.find_item_key database.store ~id with
  | Some key -> Marshal.from_string key 0
  | None -> Compiler_bug.raise_bug ~stage:"Database" "a stale item has no row"

let find_call_edges (database : Tracker.t) (recorder : Tracker.recorder) path =
  let node = Ids.of_path path in
  match Tracker.find database recorder Facts.callees (Path.locate_package path) ~id:node with
  | Some (Value callees) -> Some callees
  | Some (Failed | Blocked) -> Some []
  | None -> None

let run_find_aborts database (row : Store.definition) =
  let path = (Declarations.decode_key row.key).path in
  run_fact database Find_aborts Facts.aborts_outside_group row ~id:row.path (fun recorder ->
      let lookups = Lookups.make_call_edges database recorder in
      ignore
        (Tracker.find_value database recorder Facts.callees (Path.locate_package path) ~id:row.path);
      let has_aborting_callee () =
        let members =
          Option.value ~default:[]
            (Tracker.find_value database recorder Facts.recursion_group.whole
               (Path.locate_package path) ~id:row.path)
        in
        List.exists
          (fun callee ->
            (not (List.exists (Path.equal callee) members))
            && (not (Path.equal callee path))
            && Lookups.may_abort database recorder callee)
          (Call_edges.list_callees_that_run lookups path)
      in
      ( Value
          ((not (Call_edges.is_specification_only lookups path))
          && (Call_edges.has_abort_site lookups path || has_aborting_callee ())),
        [] ))

let write_lowered (database : Tracker.t) ~id outcome =
  if snd (Tracker.write_observed database Facts.lowered ~id (Some outcome)) then
    Tracker.mark_stale database Key_tests id

let supply_lowered (database : Tracker.t) item lowered =
  let id = Ids.of_item item and references = Lowering.list_references lowered in
  ensure_item database item;
  ignore (Store.unmark_stale database.store ~stage:(Kind.rank_stage Lower) ~id);
  let (), changes =
    Tracker.record_observed database Lower id (fun recorder ->
        List.iter
          (fun referenced -> recorder.note References (Entity Item) (Ids.of_item referenced) "")
          references)
  in
  write_lowered database ~id (Value (Ok lowered));
  follow_item_edges database ~items:references changes

let run_lower (database : Tracker.t) id =
  let item = read_item database id in
  let (outcome, references), changes =
    Tracker.record_observed database Lower id (fun recorder ->
        let lookups = Lookups.make_lowering database recorder in
        match Lowering.lower (Lookups.read_host_system ()) lookups item with
        | Ok lowered as code ->
            Lowering.check_calls lookups.interface
              ~find_call_edges:(find_call_edges database recorder)
              item lowered;
            let references = Lowering.list_references lowered in
            List.iter
              (fun referenced -> recorder.note References (Entity Item) (Ids.of_item referenced) "")
              references;
            (Tracker.Value code, references)
        | Error _ as code -> (Value code, [])
        | exception Tracker.Reads_failed_fact -> (Blocked, [])
        | exception Lowering.Infinite_size _ -> (Failed, []))
  in
  write_lowered database ~id outcome;
  follow_item_edges database ~items:references changes;
  references

let run_key_tests (database : Tracker.t) ids =
  let items = List.map (fun id -> (id, read_item database id)) ids in
  let project = Lookups.locate_items database in
  let read view item =
    Tracker.read_value database Tracker.untracked view project ~id:(Ids.of_item item)
  in
  let outcome : _ Tracker.outcome =
    match
      Lowering.derive_test_keys ~read_lowered:(read Facts.lowered.whole)
        ~read_known_key:(read Facts.test_key.whole) (List.map snd items)
    with
    | keys -> Value keys
    | exception Tracker.Reads_failed_fact -> Blocked
  in
  Tracker.report_computed Key_tests ids;
  let rank = Kind.rank_stage Key_tests in
  let changed =
    List.filter
      (fun (id, item) ->
        let key : _ Tracker.outcome =
          match outcome with
          | Value (Ok keys) -> Value (Ok (List.assoc item keys))
          | Value (Error unbuildable) -> Value (Error unbuildable)
          | Failed | Blocked -> Blocked
        in
        snd (Tracker.write_observed database Facts.test_key ~id (Some key)))
      items
  in
  List.iter
    (fun (id, _) ->
      Store.mark_stage_of_sources_stale database.store
        ~target:(Tracker.locate (Entity Item) id "")
        ~source_kind:(Kind.rank_stage Lower) ~markers:references ~stage:rank)
    changed;
  if changed <> [] then
    List.iter (fun id -> ignore (Store.unmark_stale database.store ~stage:rank ~id)) ids

let render_unit (database : Tracker.t) recorder profile item =
  let project = Lookups.locate_items database in
  let find_lowered read =
    match Tracker.find database recorder Facts.lowered.whole project ~id:(Ids.of_item read) with
    | Some (Value (Ok lowered)) -> Some lowered
    | Some (Value (Error _) | Failed | Blocked) | None -> None
  in
  let interface = Lookups.make_interface database recorder ~is_checked:true in
  Option.map
    (Lowering.render_unit (Lookups.read_host_system ()) interface
       ~source:(Lookups.make_source database recorder)
       profile
       ~read_source:(Lookups.read_source database recorder)
       ~is_worked_on:(Lookups.is_worked_on database) ~find_lowered)
    (match find_lowered item with
    | Some (Compiled fragment | Folded (_, fragment)) -> Some fragment
    | Some (Evaluate (_, ty)) -> (
        match
          Tracker.find database recorder Facts.evaluation.whole project ~id:(Ids.of_item item)
        with
        | Some (Value (Ran encoded)) ->
            Some
              (Lowering.make_data
                 (Lowering.make_env (Lookups.read_host_system ()) interface)
                 item ty encoded)
        | Some (Value Computed_at_start) ->
            Some
              (Lowering.make_computed_at_start
                 (Lowering.make_env (Lookups.read_host_system ()) interface)
                 item ty)
        | Some (Value (Unfinished _ | Stopped _) | Failed | Blocked) | None -> None)
    | None -> None)

let record_test_run (database : Tracker.t) item (pass : Lowering.test_pass option) =
  let id = Ids.of_item item in
  match pass with
  | None -> Tracker.forget database Run_test id
  | Some pass ->
      Tracker.record database Run_test id (fun recorder ->
          recorder.note Reads (Fact Test_key) id "");
      ignore (Tracker.write database Facts.test_run ~id (Some (Value pass)));
      ignore (Store.unmark_stale database.store ~stage:(Kind.rank_stage Run_test) ~id)

let run_render profile (database : Tracker.t) id =
  let item = read_item database id in
  let text =
    Tracker.record database (Render profile) id (fun recorder ->
        match render_unit database recorder profile item with
        | text -> Option.map (fun text -> Tracker.Value text) text
        | exception Tracker.Reads_failed_fact -> Some Blocked)
  in
  let text_hash =
    Option.map
      (function
        | Tracker.Value text -> Tracker.Value (C_compiler.hash_text text)
        | (Failed | Blocked) as outcome -> outcome)
      text
  in
  ignore (Tracker.write database (Facts.unit profile) ~id text_hash);
  ignore (Tracker.write database (Facts.unit_text profile) ~id text)

let list_linked (database : Tracker.t) profile ~roots =
  Store.list_linked database.store item_graph ~profile:(Facts.rank_profile profile)
    ~unit_kind:(Kind.rank_stage (Render profile))
    ~roots:(List.map Ids.of_item roots)

let decode_kind (row : Store.definition) = Declarations.decode_kind row.kind
let is_written (row : Store.definition) = row.origin = Declarations.written_origin
let is_first (row : Store.definition) = row.ordinal = 0

let has_call_node (row : Store.definition) =
  (is_written row && is_first row) || row.origin = Declarations.inherited_method_origin

let definition_stages =
  [
    { stage = Resolve; unit_id = Of_definition; applies = is_written; run = run_resolve };
    {
      stage = Evaluate_constant;
      unit_id = Of_path;
      applies =
        (fun row ->
          is_written row && is_first row
          && match decode_kind row with Constant | Member_constant -> true | _ -> false);
      run = run_constant_value;
    };
    {
      stage = Elaborate_header;
      unit_id = Of_definition;
      applies =
        (fun row ->
          is_written row
          && match decode_kind row with Trait | Impl | Capability -> true | _ -> false);
      run = run_header;
    };
    { stage = Elaborate; unit_id = Of_definition; applies = is_written; run = run_elaborate };
    {
      stage = Compute_type_facts;
      unit_id = Of_path;
      applies = (fun row -> is_written row && is_first row && decode_kind row = Type);
      run = (fun database row -> run_type_facts database [ (Declarations.decode_key row.key).path ]);
    };
    {
      stage = Check_signature;
      unit_id = Of_definition;
      applies = is_written;
      run = run_check_signature;
    };
    {
      stage = Check_contract;
      unit_id = Of_definition;
      applies = is_written;
      run = run_check_contract;
    };
    { stage = Check_body; unit_id = Of_definition; applies = is_written; run = run_check_body };
    { stage = List_calls; unit_id = Of_path; applies = has_call_node; run = run_list_calls };
    {
      stage = Group_recursion;
      unit_id = Of_path;
      applies = has_call_node;
      run =
        (fun database row -> group_recursion database ~is_node:(fun ~package:_ _ -> false) [ row ]);
    };
    { stage = Find_aborts; unit_id = Of_path; applies = has_call_node; run = run_find_aborts };
    {
      stage = Check_ownership;
      unit_id = Of_definition;
      applies = is_written;
      run = run_check_ownership;
    };
    {
      stage = Check_impl;
      unit_id = Of_definition;
      applies = (fun row -> is_written row && is_first row && decode_kind row = Impl);
      run = run_definition_checks Check_impl (fun key -> [ Sealed key; Impl key ]);
    };
    {
      stage = Check_type;
      unit_id = Of_definition;
      applies = (fun row -> is_written row && is_first row && decode_kind row = Type);
      run = run_definition_check Check_type (fun key -> Type key);
    };
    {
      stage = Check_instantiation;
      unit_id = Of_definition;
      applies = (fun row -> is_written row && is_checked_for_instantiation row);
      run = (fun database row -> find_growing_cycles database [ row ]);
    };
    {
      stage = Check_test;
      unit_id = Of_definition;
      applies = (fun row -> is_written row && is_first row && decode_kind row = Test);
      run = run_definition_check Check_test (fun key -> Test key);
    };
    {
      stage = Check_parameters;
      unit_id = Of_definition;
      applies =
        (fun row ->
          is_written row && is_first row
          && match decode_kind row with Function | Method -> true | _ -> false);
      run = run_definition_check Check_parameters (fun key -> Parameters key);
    };
    {
      stage = Check_package_usage;
      unit_id = Of_path;
      applies =
        (fun row ->
          is_written row && is_first row
          &&
          match decode_kind row with
          | Function | Method | Constant | Member_constant -> true
          | _ -> false);
      run = (fun database row -> classify_uses database [ row ]);
    };
  ]

let identify_unit recipe (row : Store.definition) =
  match recipe.unit_id with Of_definition -> row.id | Of_path -> row.path

let is_impl (row : Store.definition) = is_written row && is_first row && decode_kind row = Impl

let is_synthesized_method (row : Store.definition) =
  row.origin = Declarations.inherited_method_origin

let list_synthesized_methods (database : Tracker.t) (impl : Store.definition) =
  List.filter is_synthesized_method
    (Store.list_definitions database.store Main (Of_container impl.id))

let rec forget_definition (database : Tracker.t) (row : Store.definition) =
  let evaluations = list_item_targets database Check_body row.id in
  List.iter
    (fun recipe ->
      if recipe.applies row then Tracker.forget database recipe.stage (identify_unit recipe row))
    definition_stages;
  if is_written row then begin
    Tracker.forget database Prove row.id;
    Store.replace_holes database.store ~definition:row.id [];
    ignore (Store.replace_verdicts database.store ~definition:row.id []);
    Store.replace_solver_runs database.store ~definition:row.id []
  end;
  collect_items database evaluations;
  if is_impl row then begin
    List.iter
      (fun (synthesized : Store.definition) ->
        Store.remove_definition database.store ~id:synthesized.id;
        forget_definition database synthesized)
      (list_synthesized_methods database row);
    Tracker.forget database Synthesize row.id
  end

let create_units database (row : Store.definition) =
  List.iter
    (fun recipe ->
      if recipe.applies row then Tracker.mark_stale database recipe.stage (identify_unit recipe row))
    definition_stages;
  if is_written row then Tracker.mark_stale database Prove row.id;
  if is_impl row then Tracker.mark_stale database Synthesize row.id

let run_synthesize (database : Tracker.t) (impl : Store.definition) =
  let key = Declarations.decode_key impl.key in
  let trait =
    match key.path with
    | Impl { trait; _ } -> Some trait.path
    | Top _ | Method _ | Member_constant _ | Default _ | Test _ | Law_proof _ | Unresolved _ -> None
  in
  let synthesized =
    Tracker.record database Synthesize impl.id (fun recorder ->
        let names = Lookups.make_names database recorder in
        match Option.bind trait names.find_key with
        | Some trait_key ->
            List.map
              (Declarations.encode_inherited_method ~container:impl.id)
              (Resolve.Namespace.list_inherited_methods ~impl:key
                 ~impl_members:(names.list_contained key)
                 ~trait:(names.read_declaration trait_key)
                 ~trait_members:(names.list_contained trait_key))
        | None -> [])
  in
  let synthesized_before = list_synthesized_methods database impl in
  let has_row rows (row : Store.definition) =
    List.exists (fun (candidate : Store.definition) -> candidate.id = row.id) rows
  in
  List.iter
    (fun (row : Store.definition) ->
      if not (has_row synthesized row) then begin
        Store.remove_definition database.store ~id:row.id;
        forget_definition database row
      end)
    synthesized_before;
  List.iter
    (fun (row : Store.definition) ->
      if not (List.mem row synthesized_before) then Store.replace_definition database.store row;
      if not (has_row synthesized_before row) then create_units database row)
    synthesized

let list_roots (declarations : Resolve.Namespace.module_declarations) =
  if Result.is_error Libc.host then []
  else
    let list_paths is_root =
      List.filter_map
        (fun ({ declaration; _ } : Resolve.Namespace.declared_definition) ->
          if is_root declaration then Some declaration.key.path else None)
        declarations.definitions
    in
    Lowering.list_roots
      ~tests:(list_paths (fun declaration -> declaration.kind = Test))
      ~mains:
        (list_paths (fun declaration ->
             declaration.kind = Function && Path.is_entry_point declaration.key.path))

let run_declare (database : Tracker.t) id =
  let module_ : Path.module_ =
    match Store.find_module_key database.store Main ~id with
    | Some bytes -> Marshal.from_string bytes 0
    | None -> Compiler_bug.raise_bug ~stage:"Database" "a stale module has no row"
  in
  let files =
    List.map
      (fun (file : Store.file) -> (Declarations.decode_file file.key, file.text))
      (Store.list_files database.store Main (Of_module id))
  in
  let (declarations, roots), changes =
    Tracker.record_observed database Declare id (fun recorder ->
        recorder.note Reads (Lookup Files) id "";
        List.iter
          (fun ((file : Path.file), _) -> recorder.note Reads (Lookup Source) (Ids.of_file file) "")
          files;
        let names = Lookups.make_names database recorder in
        let declarations =
          Resolve.Namespace.declare_module names.symbols
            ~visible_packages:(Names.list_visible_packages names module_.package)
            (List.map
               (fun ((file : Path.file), text) : Resolve.Namespace.parsed_file ->
                 { file; text; syntax = fst (parse file text) })
               files)
        in
        List.iter
          (fun (key, diagnostic) -> recorder.report (On_definition (key, diagnostic)))
          declarations.diagnostics;
        let roots = list_roots declarations in
        List.iter (fun root -> recorder.note Roots (Entity Item) (Ids.of_item root) "") roots;
        (declarations, roots))
  in
  follow_item_edges database ~items:roots changes;
  let written = Declarations.write_module database.store module_ ~files declarations in
  let is_added id = List.exists (fun (row : Store.definition) -> row.id = id) written.added in
  List.iter
    (fun ({ lookup; scope; name; is_spans_only } : Declarations.change) ->
      if is_spans_only then Tracker.mark_position_holders database (Lookup lookup) scope name
      else begin
        Tracker.mark_readers database (Lookup lookup) scope name;
        match lookup with
        | (Declaration | Container) when not (is_added scope) ->
            Option.iter
              (fun (row : Store.definition) ->
                Tracker.mark_stale database Check_package_usage row.path)
              (Store.find_definition database.store Main ~id:scope)
        | _ -> ()
      end)
    written.changes;
  List.iter (Tracker.mark_stale database Check_imports) written.files_with_changed_imports;
  List.iter (forget_definition database) written.removed;
  List.iter (create_units database) written.added;
  Tracker.report Declare id
    ~is_changed:(written.changes <> [] || written.added <> [] || written.removed <> []);
  if files = [] then begin
    Store.remove_module database.store ~id;
    Tracker.forget database Declare id
  end

let read_dependency (database : Tracker.t) id =
  let dependency =
    match Store.find_dependency database.store ~id with
    | Some dependency -> dependency
    | None -> Compiler_bug.raise_bug ~stage:"Database" "a stale dependency has no row"
  in
  let parse name =
    match Path.parse_package name with
    | Some package -> package
    | None -> Compiler_bug.raise_bug ~stage:"Database" "a dependency names no package"
  in
  (dependency, parse dependency.package, parse dependency.dependency)

let run_grant (database : Tracker.t) id =
  let dependency, package, _ = read_dependency database id in
  let grant =
    Tracker.record database Resolve_grant id (fun recorder ->
        recorder.note Reads (Lookup Dependencies) (Ids.of_package package) "";
        Interface.Grants.resolve_grant
          (Lookups.make_names database recorder)
          ~package
          (Marshal.from_string dependency.capabilities 0))
  in
  ignore (Tracker.write database Facts.grant ~id (Some (Value grant)))

let dependency_stages : Kind.stage list = [ Resolve_grant ]

let forget_dependency database id =
  List.iter (fun stage -> Tracker.forget database stage id) dependency_stages

let read_first_definition (database : Tracker.t) recipe id =
  let row =
    match recipe.unit_id with
    | Of_definition -> Store.find_definition database.store Main ~id
    | Of_path ->
        List.find_opt recipe.applies (Store.list_definitions database.store Main (Of_path id))
  in
  match row with
  | Some row -> row
  | None -> Compiler_bug.raise_bug ~stage:"Database" "a stale definition has no row"

let find_recipe stage = List.find (fun recipe -> recipe.stage = stage) definition_stages

let drain_type_facts (database : Tracker.t) ~guard stale =
  let recipe = find_recipe Compute_type_facts in
  let rank = Kind.rank_stage Compute_type_facts in
  let closure = Hashtbl.create 64 in
  let rec close id =
    if not (Hashtbl.mem closure id) then begin
      Hashtbl.replace closure id ();
      List.iter
        (fun (reader : Store.endpoint) -> if reader.kind = rank then close reader.id)
        (Store.list_sources database.store
           ~target:(Tracker.locate (Fact Type_facts) id "")
           ~markers:reads)
    end
  in
  List.iter close stale;
  let paths =
    Hashtbl.fold
      (fun id () paths ->
        (Declarations.decode_key (read_first_definition database recipe id).key).path :: paths)
      closure []
  in
  let lookups = Lookups.make_interface database Tracker.untracked ~is_checked:false in
  List.iter
    (fun package ->
      let is_in_closure path = Hashtbl.mem closure (Ids.of_path path) in
      List.iter
        (fun component ->
          let was_stale =
            List.map
              (fun path -> Store.unmark_stale database.store ~stage:rank ~id:(Ids.of_path path))
              component
          in
          if List.exists Fun.id was_stale then
            guard (List.map Ids.of_path component) (fun () -> run_type_facts database component))
        (Strongly_connected.list_components
           (module Path)
           ~list_successors:(fun path ->
             match find_type_interface lookups path with
             | Some interface ->
                 List.filter is_in_closure
                   (Interface.Properties.list_field_type_paths ~package interface)
             | None -> [])
           (List.sort Path.compare
              (List.filter (fun path -> Path.locate_package path = package) paths))))
    (Lookups.sort_in_dependency_order database
       (List.sort_uniq Path.compare_package (List.map Path.locate_package paths)))

let list_definition_facts () =
  List.concat_map
    (fun recipe -> List.map Tracker.describe (Tracker.list_facts recipe.stage))
    definition_stages

let locate_entity (stage : Kind.stage) : Store.unit_entity =
  match stage with
  | Lower | Key_tests | Evaluate | Run_test | Render _ -> Item_unit
  | Parse | Check_imports -> File_unit
  | Declare -> Module_unit
  | Resolve_grant -> Dependency_unit
  | Synthesize | Prove -> Definition_unit
  | Resolve | Evaluate_constant | Elaborate_header | Elaborate | Compute_type_facts
  | Check_signature | Check_contract | Check_body | List_calls | Group_recursion | Find_aborts
  | Check_ownership | Check_impl | Check_type | Check_instantiation | Check_test | Check_parameters
  | Check_package_usage -> (
      match (find_recipe stage).unit_id with
      | Of_definition -> Definition_unit
      | Of_path -> Path_unit)

let list_stale_units (database : Tracker.t) (stage : Kind.stage) ~scope =
  List.filter
    (fun id -> not (Tracker.is_broken database stage id))
    (Store.list_stale database.store ~stage:(Kind.rank_stage stage) ~entity:(locate_entity stage)
       ~scope)

let guard_units (database : Tracker.t) ?on_bug (stage : Kind.stage) ids run =
  let mark_stale () = List.iter (Tracker.mark_stale database stage) ids in
  let fail bug =
    mark_stale ();
    Tracker.record_bug database stage ids bug;
    match on_bug with Some on_bug -> on_bug bug | None -> raise (Compiler_bug.Bug bug)
  in
  match
    Tracker.fail_for_test stage ids;
    run ()
  with
  | () -> ()
  | exception Compiler_bug.Bug bug -> fail bug
  | exception Interface.Properties.Recursion_limit _ ->
      fail
        {
          stage = "Database";
          message = "a stage after the checks reached a recursion limit";
          doing = [];
        }
  | exception raised ->
      let backtrace = Printexc.get_raw_backtrace () in
      mark_stale ();
      Printexc.raise_with_backtrace raised backtrace

let run_units (database : Tracker.t) ?on_bug (stage : Kind.stage) ids run =
  List.iter
    (fun id ->
      Tracker.check_cancelled ();
      if
        (not (Tracker.is_broken database stage id))
        && Store.unmark_stale database.store ~stage:(Kind.rank_stage stage) ~id
      then guard_units database ?on_bug stage [ id ] (fun () -> run database id))
    ids

let drain_prove (database : Tracker.t) ?on_bug ~scope solver =
  match
    List.filter_map
      (fun id -> Store.find_definition database.store Main ~id)
      (list_stale_units database Prove ~scope)
  with
  | [] -> ()
  | rows ->
      Tracker.track_progress Prove ~total:(List.length rows) @@ fun () ->
      let solver = Lazy.force solver in
      let outputs = Hashtbl.create 64 in
      let flush_batch batch =
        Tracker.check_cancelled ();
        List.iter2
          (fun ((row : Store.definition), translated) solved ->
            if Store.unmark_stale database.store ~stage:(Kind.rank_stage Prove) ~id:row.id then
              guard_units database ?on_bug Prove [ row.id ] (fun () ->
                  record_proof database row translated solved))
          batch
          (solve_batch database solver outputs batch)
      in
      let rec translate_batch batch ~definitions ~obligations = function
        | [] -> (List.rev batch, [])
        | row :: rest ->
            Tracker.check_cancelled ();
            let translated = translate_row database row in
            let added_obligations =
              match translated with
              | Ok { proof = Some proof; _ } -> List.length (Prover.list_requests proof)
              | Ok { proof = None; _ } | Error _ -> 0
            in
            let batch = (row, translated) :: batch in
            let definitions = definitions + 1 in
            let obligations = obligations + added_obligations in
            if definitions >= prove_batch_definitions || obligations >= prove_batch_obligations then
              (List.rev batch, rest)
            else translate_batch batch ~definitions ~obligations rest
      in
      let rec drain_rows = function
        | [] -> ()
        | rows ->
            let batch, rest =
              Tracker.memoize_reads database (fun () ->
                  translate_batch [] ~definitions:0 ~obligations:0 rows)
            in
            flush_batch batch;
            drain_rows rest
      in
      drain_rows rows

let run_stale_units (database : Tracker.t) ?on_bug (stage : Kind.stage) stale =
  let rank = Kind.rank_stage stage in
  let guard = guard_units database ?on_bug stage in
  let run_each = run_units database ?on_bug stage stale in
  match stage with
  | Parse ->
      let snapshot = create_namespace_snapshot () in
      Fun.protect
        ~finally:(fun () -> mark_changed_namespace_readers database snapshot)
        (fun () -> run_each (run_parse snapshot))
  | Declare -> run_each run_declare
  | Resolve_grant -> run_each run_grant
  | Check_imports -> drain_check_imports database ?on_bug stale
  | Compute_type_facts -> if stale <> [] then drain_type_facts database ~guard stale
  | Check_contract ->
      let recipe = find_recipe stage in
      let constants, others =
        List.partition
          (fun row -> Names.is_constant (decode_kind row))
          (List.map (read_first_definition database recipe) stale)
      in
      List.iter
        (fun (row : Store.definition) ->
          if Store.unmark_stale database.store ~stage:rank ~id:row.id then
            guard [ row.id ] (fun () -> run_check_contract database row))
        (constants @ others)
  | Group_recursion ->
      let recipe = find_recipe stage in
      let find_node id =
        List.find_opt recipe.applies (Store.list_definitions database.store Main (Of_path id))
      in
      let rows = List.filter_map find_node stale in
      List.iter
        (fun id ->
          if Option.is_none (find_node id) then
            ignore (Store.unmark_stale database.store ~stage:rank ~id))
        stale;
      if rows <> [] then
        guard
          (List.map (fun (row : Store.definition) -> row.path) rows)
          (fun () ->
            group_recursion database
              ~is_node:(fun ~package id ->
                match find_node id with Some row -> row.package = package | None -> false)
              rows)
  | Synthesize ->
      run_each (fun database id ->
          match Store.find_definition database.store Main ~id with
          | Some impl -> run_synthesize database impl
          | None -> Compiler_bug.raise_bug ~stage:"Database" "a stale impl has no row")
  | Check_instantiation | Check_package_usage ->
      let recipe = find_recipe stage in
      let find_unit id =
        match recipe.unit_id with
        | Of_definition ->
            Option.bind (Store.find_definition database.store Main ~id) (fun row ->
                if recipe.applies row then Some row else None)
        | Of_path ->
            List.find_opt recipe.applies (Store.list_definitions database.store Main (Of_path id))
      in
      let rows =
        List.filter_map
          (fun id ->
            if Store.unmark_stale database.store ~stage:rank ~id then begin
              let row = find_unit id in
              if Option.is_none row then Tracker.forget database stage id;
              row
            end
            else None)
          stale
      in
      Tracker.resize_progress (List.length rows - List.length stale);
      if rows <> [] then
        guard
          (List.map (identify_unit recipe) rows)
          (fun () ->
            if stage = Check_package_usage then classify_uses database rows
            else find_growing_cycles database rows)
  | Lower | Key_tests ->
      Compiler_bug.raise_bug ~stage:"Database"
        "an item is lowered and keyed from the roots that reach it"
  | Render _ ->
      Compiler_bug.raise_bug ~stage:"Database" "a unit is rendered when its item is linked"
  | Evaluate ->
      Compiler_bug.raise_bug ~stage:"Database"
        "an evaluation is recorded by the command that runs it"
  | Run_test ->
      Compiler_bug.raise_bug ~stage:"Database" "a test run is recorded by the command that runs it"
  | Prove -> Compiler_bug.raise_bug ~stage:"Database" "Prove is drained with a solver"
  | Find_aborts ->
      let recipe = find_recipe stage in
      let visiting = Hashtbl.create 64 in
      let read_untracked (view : Path.t list Tracker.view) path =
        match
          Tracker.find database Tracker.untracked view (Path.locate_package path)
            ~id:(Ids.of_path path)
        with
        | Some (Value paths) -> paths
        | Some (Failed | Blocked) | None -> []
      in
      let rec run_after_callees id =
        if Store.is_stale database.store ~stage:rank ~id && not (Hashtbl.mem visiting id) then begin
          let path =
            (Declarations.decode_key (read_first_definition database recipe id).key).path
          in
          let members =
            match read_untracked Facts.recursion_group.whole path with
            | [] -> [ path ]
            | members -> members
          in
          let member_ids = List.map Ids.of_path members in
          List.iter (fun member -> Hashtbl.replace visiting member ()) member_ids;
          let callee_ids =
            List.concat_map
              (fun member -> List.map Ids.of_path (read_untracked Facts.callees member))
              members
          in
          let rec run_stale_callees () =
            let stale_callees =
              List.filter
                (fun callee ->
                  Store.is_stale database.store ~stage:rank ~id:callee
                  && (not (Hashtbl.mem visiting callee))
                  && not (Tracker.is_broken database stage callee))
                callee_ids
            in
            if stale_callees <> [] then begin
              List.iter run_after_callees stale_callees;
              run_stale_callees ()
            end
          in
          run_stale_callees ();
          List.iter (Hashtbl.remove visiting) member_ids;
          run_units database ?on_bug stage member_ids (fun database id ->
              run_find_aborts database (read_first_definition database recipe id));
          let aborts_outside member =
            match
              Tracker.find database Tracker.untracked Facts.aborts_outside_group.whole
                (Path.locate_package member) ~id:(Ids.of_path member)
            with
            | Some (Value aborts) -> aborts
            | Some (Failed | Blocked) -> true
            | None -> false
          in
          let may_abort : bool Tracker.outcome = Value (List.exists aborts_outside members) in
          List.iter
            (fun member ->
              ignore
                (Tracker.write database Facts.may_abort ~id:(Ids.of_path member) (Some may_abort)))
            members
        end
      in
      List.iter run_after_callees stale
  | Resolve | Evaluate_constant | Elaborate_header | Elaborate | Check_signature | Check_body
  | List_calls | Check_ownership | Check_impl | Check_type | Check_test | Check_parameters ->
      let recipe = find_recipe stage in
      run_each (fun database id -> recipe.run database (read_first_definition database recipe id))

let drain_stage (database : Tracker.t) ?on_bug (stage : Kind.stage) ~scope =
  let stale = list_stale_units database stage ~scope in
  Tracker.track_progress stage ~total:(List.length stale) (fun () ->
      run_stale_units database ?on_bug stage stale);
  stale <> []

let drain_test_keys (database : Tracker.t) ?on_bug ~graph packages =
  let rank = Kind.rank_stage Key_tests in
  let candidates = Hashtbl.create 64 in
  let lower_rank = Kind.rank_stage Lower in
  let rec add_referrers id =
    if not (Hashtbl.mem candidates id) then begin
      Hashtbl.replace candidates id ();
      List.iter
        (fun (referrer : Store.endpoint) ->
          if referrer.kind = lower_rank then add_referrers referrer.id)
        (Store.list_sources database.store
           ~target:(Tracker.locate (Entity Item) id "")
           ~markers:references)
    end
  in
  List.iter add_referrers (list_stale_units database Key_tests ~scope:Everything);
  let list_sorted_ids table =
    List.sort Int.compare (Hashtbl.fold (fun id _ ids -> id :: ids) table [])
  in
  if Hashtbl.length candidates > 0 then begin
    let targets = Hashtbl.create 64 in
    let list_candidate_targets id =
      match Hashtbl.find_opt targets id with
      | Some candidate_targets -> candidate_targets
      | None ->
          let candidate_targets =
            List.filter (Hashtbl.mem candidates) (list_item_targets database Lower id)
          in
          Hashtbl.replace targets id candidate_targets;
          candidate_targets
    in
    let unsettled = Hashtbl.create 16 in
    List.iter
      (fun id -> Hashtbl.replace unsettled id ())
      (Store.list_stale database.store ~stage:(Kind.rank_stage Lower) ~entity:Item_unit
         ~scope:Everything);
    let reached = Hashtbl.create 64 in
    let rec reach id =
      if not (Hashtbl.mem reached id || Hashtbl.mem unsettled id) then begin
        Hashtbl.replace reached id ();
        List.iter reach (list_candidate_targets id)
      end
    in
    List.iter reach
      (Store.list_roots_among database.store graph ~items:(list_sorted_ids candidates) ~packages);
    List.iter
      (fun component ->
        let was_stale =
          List.map (fun id -> Store.unmark_stale database.store ~stage:rank ~id) component
        in
        if List.exists Fun.id was_stale then
          guard_units database ?on_bug Key_tests component (fun () ->
              run_key_tests database component))
      (Strongly_connected.list_components
         (module Integer_node)
         ~list_successors:(fun id -> List.filter (Hashtbl.mem reached) (list_candidate_targets id))
         (list_sorted_ids reached))
  end

let rec lower_reached_items (database : Tracker.t) ?on_bug = function
  | [] -> ()
  | id :: pending -> (
      let referenced = ref None in
      run_units database ?on_bug Lower [ id ] (fun database id ->
          referenced := Some (List.map Ids.of_item (run_lower database id)));
      match !referenced with
      | Some referenced ->
          Tracker.resize_progress (List.length referenced);
          lower_reached_items database ?on_bug (referenced @ pending)
      | None ->
          Tracker.resize_progress (-1);
          lower_reached_items database ?on_bug pending)

let record_evaluation (database : Tracker.t) item (result : Lowering.evaluation) =
  let id = Ids.of_item item in
  (match result with
  | Computed_at_start -> ensure_item database (Initializer item)
  | Ran _ | Unfinished _ | Stopped _ -> ());
  Tracker.record database Evaluate id (fun recorder ->
      match
        ( Tracker.read database recorder Facts.lowered.whole (Lookups.locate_items database) ~id,
          result )
      with
      | Value (Ok (Evaluate (evaluator, ty))), Ran encoded ->
          recorder.note Reads (Fact Test_key) (Ids.of_item evaluator) "";
          let env =
            Lowering.make_env (Lookups.read_host_system ())
              (Lookups.make_interface database recorder ~is_checked:true)
          in
          List.iter
            (fun referenced -> recorder.note References (Entity Item) (Ids.of_item referenced) "")
            (Lowering.list_references (Compiled (Lowering.make_data env item ty encoded)))
      | Value (Ok (Evaluate (evaluator, ty))), Computed_at_start ->
          recorder.note Reads (Fact Test_key) (Ids.of_item evaluator) "";
          let env =
            Lowering.make_env (Lookups.read_host_system ())
              (Lookups.make_interface database recorder ~is_checked:true)
          in
          List.iter
            (fun referenced -> recorder.note References (Entity Item) (Ids.of_item referenced) "")
            (Lowering.list_references (Compiled (Lowering.make_computed_at_start env item ty)))
      | Value (Ok (Evaluate (evaluator, _))), (Unfinished _ | Stopped _) ->
          recorder.note Reads (Fact Test_key) (Ids.of_item evaluator) ""
      | (Value (Ok (Compiled _ | Folded _) | Error _) | Failed | Blocked), _ -> ());
  ignore (Tracker.write database Facts.evaluation ~id (Some (Value result)));
  ignore (Store.unmark_stale database.store ~stage:(Kind.rank_stage Evaluate) ~id);
  match result with
  | Computed_at_start -> lower_reached_items database [ Ids.of_item (Initializer item) ]
  | Ran _ | Unfinished _ | Stopped _ -> ()

let drain_items_live_in (database : Tracker.t) ?on_bug ~graph packages =
  let lower_each = lower_reached_items database ?on_bug in
  let rec lower_live () =
    match
      List.filter
        (fun item ->
          Store.is_item_live database.store graph ~item ~over:(Settled_edges { packages }))
        (list_stale_units database Lower ~scope:Everything)
    with
    | [] -> ()
    | live ->
        Tracker.track_progress Lower ~total:(List.length live) (fun () -> lower_each live);
        lower_live ()
  in
  lower_live ();
  drain_test_keys database ?on_bug ~graph packages

let drain_live_items database ?on_bug packages =
  drain_items_live_in database ?on_bug ~graph:item_graph packages

let drain_evaluated_items database ?on_bug packages =
  drain_items_live_in database ?on_bug ~graph:evaluation_graph packages

let list_evaluation_roots (database : Tracker.t) ~packages =
  List.map (read_item database) (Store.list_roots database.store evaluation_graph ~packages)

let list_loaded_roots (database : Tracker.t) =
  List.map fst (Store.list_loaded_roots database.store evaluation_graph)

let follow_loaded_roots (database : Tracker.t) ~rooted_before =
  let rooted = Store.list_loaded_roots database.store evaluation_graph in
  List.iter (fun (_, key) -> ensure_item database (Marshal.from_string key 0)) rooted;
  collect_items database (List.filter (fun id -> not (List.mem_assoc id rooted)) rooted_before)

let render_units (database : Tracker.t) ?on_bug profile items =
  Tracker.track_progress (Render profile) ~total:(List.length items) (fun () ->
      run_units database ?on_bug (Render profile) items (run_render profile))
