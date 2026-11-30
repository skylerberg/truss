module Namespace = Namespace
module Scope = Scope

type specification_function = Walk.specification_function =
  | Log
  | Power
  | Call_cost of Language.Metric.t
  | Calls

type module_path = Walk.module_path = {
  module_ : Path.module_;
  imported : Path.module_ option;
  last_name : Syntax.name;
}

type target = Walk.target =
  | Binding
  | Local of Syntax.id
  | Law_parameter of int
  | Type_parameter of Path.parameter
  | Capability_parameter of Path.parameter
  | Value_parameter of Path.parameter
  | Definition of Names.named * Path.t
  | Variant of Path.t * string
  | Module of module_path
  | Field of string
  | Result_value
  | Old
  | Identical
  | Visited
  | Final
  | Specification_function of specification_function

type bracket = Walk.bracket = Index | Type_arguments | Method_bracket
type section = Walk.section = Interface | Contract | Body

type value = Walk.value =
  | Value_local of Syntax.id
  | Value_generic of Path.parameter
  | Value_field of string
  | Value_law_parameter of int

type resolved = {
  names : target option array;
  brackets : bracket option array;
  holes : (Syntax.id * (string * value) list) list;
}

type resolution = { resolved : resolved; used_imports : string list }

let sections = [ Interface; Contract; Body ]

let merge = function
  | [] -> { names = [||]; brackets = [||]; holes = [] }
  | first :: _ as parts ->
      let pick select index = List.find_map (fun part -> (select part).(index)) parts in
      {
        names = Array.init (Array.length first.names) (pick (fun part -> part.names));
        brackets = Array.init (Array.length first.brackets) (pick (fun part -> part.brackets));
        holes = List.concat_map (fun part -> part.holes) parts;
      }

let list_referenced_definitions resolved =
  List.sort_uniq Path.compare
    (List.filter_map
       (function Some (Definition (_, path) | Variant (path, _)) -> Some path | _ -> None)
       (Array.to_list resolved.names))

type head = {
  name : Syntax.name;
  target : target;
  type_arguments : Syntax.bracket_item list option;
}

let rec find_head resolved (value : Syntax.expression) =
  match value.kind with
  | Name name | Member (_, name) | Resolved { name; _ } ->
      Option.map (fun target -> { name; target; type_arguments = None }) resolved.names.(name.id)
  | Parenthesized inner -> find_head resolved inner
  | Bracket (base, items) when resolved.brackets.(value.id) = Some Type_arguments ->
      Option.map
        (fun resolved_head -> { resolved_head with type_arguments = Some items })
        (find_head resolved base)
  | _ -> None

let find_declared_name (definition : Syntax.definition) : Syntax.name option =
  match definition.kind with
  | Function { signature = { name = Plain_name name | Member_name (_, name); _ }; _ }
  | Method_declaration { name = Plain_name name | Member_name (_, name); _ }
  | Constant { name = Plain_name name | Member_name (_, name); _ }
  | Type_definition { name; _ }
  | Trait { name; _ }
  | Capability { name; _ }
  | Theorem { name; _ }
  | Law_proof { law = name; _ } ->
      Some name
  | Impl _ | Test _ | Definition_error _ -> None

let find_value_name (definition : Syntax.definition) : Syntax.name option =
  match definition.kind with
  | Function { signature = { name = Plain_name name; _ }; _ }
  | Method_declaration { name = Plain_name name; _ }
  | Constant { name = Plain_name name; _ }
  | Theorem { name; _ } ->
      Some name
  | _ -> None

let resolve (lookups : Names.lookups) (key : Names.key) =
  let definition = lookups.read_definition key and broken_parts = lookups.list_broken_parts key in
  let is_broken part = List.mem part broken_parts in
  let module_ = key.module_ in
  let state = Walk.create lookups key in
  let container_key = lookups.find_container key in
  let container =
    Option.map
      (fun (container : Names.key) -> (container.path, lookups.read_definition container))
      container_key
  in
  let is_walked =
    (not (is_broken Header))
    &&
    match container_key with
    | Some container -> not (Names.is_broken lookups container Header)
    | None -> true
  in
  if is_walked then Walk.resolve_definition state ~path:key.path ?container definition;
  (match key.path with
  | Top { name; _ } when List.mem name Prelude.names -> (
      match find_declared_name definition with
      | Some declared when not (Prelude.is_prelude_path key.path) ->
          Walk.report state (Prelude_definition { name = Written declared.id; written = name })
      | _ -> ())
  | _ -> ());
  if key.ordinal > 0 && Path.is_resolved key.path then begin
    let first = lookups.read_file_order { key with ordinal = 0 } in
    Walk.report state
      (Redefined
         {
           name =
             Option.map
               (fun (name : Syntax.name) -> Source.Written name.id)
               (find_declared_name definition);
           path = key.path;
           first =
             (if first.file <> (lookups.read_file_order key).file then Some first.file else None);
         })
  end;
  (match find_value_name definition with
  | Some name when key.ordinal = 0 ->
      let submodule : Path.module_ = { module_ with modules = module_.modules @ [ name.text ] } in
      if lookups.symbols.module_exists submodule then
        Walk.report state
          (Module_name_clash { name = Written name.id; written = name.text; submodule; module_ })
  | Some _ | None -> ());
  let compute_outcome section =
    let walked = Walk.lookup_section_names state section in
    let resolved =
      { names = walked.names; brackets = walked.brackets; holes = List.rev walked.holes }
    in
    match (walked.diagnostics, walked.unresolved) with
    | [], [] -> Ok { resolved; used_imports = List.sort compare walked.used_imports }
    | diagnostics, _ -> Error (List.rev diagnostics)
  in
  List.map
    (fun section ->
      let is_parsed =
        match section with
        | Interface | Contract -> is_walked
        | Body -> is_walked && not (is_broken Body)
      in
      ( section,
        if is_parsed || (Walk.lookup_section_names state section).diagnostics <> [] then
          Some (compute_outcome section)
        else None ))
    sections

type checked_import = {
  import : Namespace.import;
  module_exists : bool;
  local_entry : Names.entry option;
}

let list_file_diagnostics ~module_ ~dependencies ~used imports =
  let diagnostics = ref [] in
  let report (import : Catalog.Resolve.import) = diagnostics := import :: !diagnostics in
  ignore
    (List.fold_left
       (fun seen ({ import; module_exists; local_entry } : checked_import) ->
         let span = Source.make_span import.base import.stop and last = import.name in
         let is_package_visible =
           Names.is_package_visible ~from:module_ ~dependencies import.module_.package
         in
         if Scope.is_restricted_module ~from:module_ import.module_ then
           report (Intrinsic_module { item = span })
         else if not (is_package_visible && module_exists) then
           report
             (Missing_module
                {
                  item = span;
                  module_ = import.module_;
                  path_start = (if is_package_visible then None else Some module_);
                })
         else if List.mem last seen then report (Imported_twice { item = span; last })
         else if
           match local_entry with Some entry -> Names.is_value_kind entry.kind | None -> false
         then report (Definition_named_like { item = span; last; module_ })
         else
           begin match used with
           | Some used when not (List.mem last used) ->
               report (Unused_import { item = span; module_ = import.module_ })
           | Some _ | None -> ()
           end;
         last :: seen)
       [] imports);
  List.rev !diagnostics

type trait_header = {
  associated : string list;
  capabilities : string list;
  required : Path.t list;
  laws : string list;
}

let make_trait_header (definition : Syntax.definition) (resolved : resolved) =
  match definition.kind with
  | Trait { requires; members; _ } ->
      let list_member_names select =
        List.filter_map (fun (line : Syntax.trait_member Syntax.node) -> select line.kind) members
      in
      Some
        {
          associated =
            list_member_names (function Associated_type (name, _) -> Some name.text | _ -> None);
          capabilities =
            list_member_names (function Associated_capability name -> Some name.text | _ -> None);
          required =
            List.filter_map
              (fun (bound : Syntax.path_type) ->
                match resolved.names.(bound.path.last.id) with
                | Some (Definition (_, path)) -> Some path
                | _ -> None)
              requires;
          laws = list_member_names (function Law law -> Some law.name.text | _ -> None);
        }
  | _ -> None
