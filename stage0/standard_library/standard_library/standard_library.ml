let files =
  List.map
    (fun (modules, name, text) : (Path.file * string) ->
      ({ module_ = Path.make_standard_module modules; name }, text))
    Files.files

let modules = List.sort_uniq compare (List.map (fun ((file : Path.file), _) -> file.module_) files)
