let is_checked (interface : Interface.Lookups.t) (key : Names.key) =
  key.ordinal = 0 && Option.is_none (interface.find_container key)

let list_bases capabilities = List.map Types.find_base (Types.list_capabilities capabilities)

let report_unused interface (key : Names.key) ~capability_uses entries =
  let used = list_bases capability_uses in
  let list_bounds =
    Interface.Properties.Bounds.of_known (Interface.Impls.read_scope interface key).bounds
  in
  let list_declared_bases (entry : Interface.Environment.uses_entry) =
    list_bases
      (Interface.Impls.normalize_capabilities interface ~list_bounds
         (Types.make_capability_set entry.capabilities))
  in
  List.filter_map
    (fun (entry : Interface.Environment.uses_entry) ->
      let declared = list_declared_bases entry in
      let is_broken =
        List.exists (function Types.Capability_error _ -> true | _ -> false) declared
      in
      if is_broken || List.exists (fun base -> List.mem base used) declared then None
      else Some (Catalog.Usage (Unused_capability { definition = key.path; entry = entry.range })))
    entries

let find (interface : Interface.Lookups.t) ~(elaboration : Interface.Lookups.elaboration)
    (key : Names.key) ~(definition : Syntax.definition) ~capability_uses =
  match definition.kind with
  | (Function _ | Test _) when is_checked interface key -> (
      match (elaboration.read_elaborated_interface key).clause_entries.uses_entries with
      | [] -> []
      | entries -> report_unused interface key ~capability_uses entries)
  | _ -> []
