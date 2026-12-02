module Type_set = Set.Make (struct
  type t = Ground.ty

  let compare = Ground.compare
end)

let usage = "usage: type_sizes PACKAGE_DIRECTORY, where the package has a `main`"

let exit_with_error format =
  Printf.ksprintf
    (fun message ->
      prerr_endline message;
      exit 2)
    format

let find_program database packages =
  match
    List.filter_map
      (fun (_, package) ->
        Option.map (fun main -> (package, main)) (Database.find_main database package))
      packages
  with
  | [ program ] -> program
  | [] -> exit_with_error "No package in the directory has a `main`.\n%s" usage
  | _ :: _ :: _ -> exit_with_error "Several packages in the directory have a `main`.\n%s" usage

let require_lowered (lookups : Lowering.lowered_lookups) item =
  match lookups.find_lowered item with
  | Some (Ok lowered) -> lowered
  | Some (Error _) | None ->
      exit_with_error "%s cannot be lowered, so the program cannot be built."
        (Lowered.Item.to_string item)

let create_recording_env (lookups : Lowering.lowered_lookups) laid_out =
  let base_env = Lowering.make_env lookups.system lookups.interface in
  Memory_layout.create lookups.system ~compute_shape:(fun _ ty ->
      laid_out := Type_set.add ty !laid_out;
      Memory_layout.compute_shape base_env ty)

let omit_position _ : Emit_c.position = { file = ""; line = 0; column = 0 }

let declare_c_types env fragment =
  ignore
    (Emit_c.render_file env Profile.Development ~resolve_position:omit_position
       [ (fragment, Emit_c.External) ])

let lay_out_program_types lookups main =
  let laid_out = ref Type_set.empty in
  let env = create_recording_env lookups laid_out in
  let lookup item : Emit_c.fragment option =
    match require_lowered lookups item with
    | Compiled fragment | Folded (_, fragment) -> Some fragment
    | Evaluate (_, ty) ->
        ignore (Memory_layout.of_type env ty);
        None
  in
  List.iter
    (fun (fragment, _) -> declare_c_types env fragment)
    (Emit_c.trace_reachable ~lookup [ Lowering.make_root main ]);
  List.map (fun ty -> (ty, Memory_layout.of_type env ty)) (Type_set.elements !laid_out)

let compare_rows (left_name, (left : Memory_layout.t)) (right_name, (right : Memory_layout.t)) =
  match Int.compare right.size left.size with
  | 0 -> String.compare left_name right_name
  | order -> order

let print_rows rows =
  let size_width =
    List.fold_left
      (fun width (_, (layout : Memory_layout.t)) ->
        max width (String.length (string_of_int layout.size)))
      (String.length "bytes") rows
  in
  Printf.printf "%*s  alignment  type\n" size_width "bytes";
  List.iter
    (fun (name, (layout : Memory_layout.t)) ->
      Printf.printf "%*d  %9d  %s\n" size_width layout.size layout.alignment name)
    rows

let () =
  let directory =
    match Sys.argv with [| _; directory |] -> directory | _ -> exit_with_error "%s" usage
  in
  match Workspace.take_snapshot directory with
  | Error message -> exit_with_error "%s" message
  | Ok (snapshot, packages) ->
      let database = Workspace.open_database snapshot in
      let package, main = find_program database packages in
      let lookups =
        match Database.find_lowered_lookups database [ package ] with
        | Ok lookups -> lookups
        | Error message -> exit_with_error "%s" message
      in
      let layouts = lay_out_program_types lookups main in
      Workspace.flush ();
      print_rows
        (List.sort compare_rows
           (List.map (fun (ty, layout) -> (Ground.to_string ~show_path:Path.show ty, layout)) layouts))
