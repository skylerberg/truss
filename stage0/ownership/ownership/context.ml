module Local_table = Hashtbl.Make (Structural_key.Make (struct
  type t = Mir.source_local
end))

module Type_table = Hashtbl.Make (Structural_key.Make (struct
  type t = Types.ty
end))

type owned_scrutinee = { scrutinee : Mir.source_local; is_part : bool }

type decided_type = {
  plain : bool Lazy.t;
  view : bool Lazy.t;
  holds_function : bool Lazy.t;
  holds_array : bool Lazy.t;
}

type context = {
  lookups : Lookups.t;
  module_ : Path.module_;
  list_bounds : Interface.Impls.bounds;
  mode_keywords : (Source.node_id, Source.node_id) Hashtbl.t;
  places_without_keyword : (Mir.node, Language.Mode.t) Hashtbl.t;
  names : string Local_table.t;
  origins : Source.origin Local_table.t;
  binding_modes : Language.Mode.t Local_table.t;
  literal_views : unit Local_table.t;
  owned_scrutinees : owned_scrutinee Local_table.t;
  types : Types.ty Local_table.t;
  decided_types : decided_type Type_table.t;
  mutable parameters : Mir.source_local list;
  implements_capability : bool;
  is_constant : bool;
  mutable mutable_locals : Mir.source_local list;
  mutable diagnostics : Catalog.diagnostic list;
  mutable must_be_disjoint : (Mir.node list * Mir.node list) list;
}

let decide context (type_ : Types.ty) =
  match Type_table.find_opt context.decided_types type_ with
  | Some decided -> decided
  | None ->
      let interface = context.lookups.interface and list_bounds = context.list_bounds in
      let decided =
        {
          plain = lazy (Interface.Impls.is_plain interface ~list_bounds type_);
          view = lazy (Interface.Impls.is_view interface ~list_bounds type_);
          holds_function = lazy (Interface.Impls.holds_function interface ~list_bounds type_);
          holds_array = lazy (Interface.Impls.holds_array interface type_);
        }
      in
      Type_table.replace context.decided_types type_ decided;
      decided

let holds_array context type_ = Lazy.force (decide context type_).holds_array
let is_plain context type_ = Lazy.force (decide context type_).plain
let is_view context type_ = Lazy.force (decide context type_).view
let holds_function context type_ = Lazy.force (decide context type_).holds_function

let holds_function_accepting context stored type_ =
  holds_function context type_
  && Interface.Impls.holds_function_accepting context.lookups.interface stored type_

let lends_nothing context type_ = is_plain context type_ && not (holds_array context type_)

let find_callee_signature context (callee : Mir.callee) : Types.signature option =
  let read_signature path = Interface.Impls.read_signature context.lookups.interface path in
  match callee.target with
  | Function { path; _ } -> read_signature path
  | Trait_method { trait; name; _ } -> read_signature (Method { owner = trait.trait; name })
  | Capability_method { capability; name } -> read_signature (Method { owner = capability; name })
  | Intrinsic _ | Indirect _ -> None

let stores_function context (callee : Mir.callee) position =
  let is_declared (signature : Types.signature) =
    let parameter =
      match signature.receiver with
      | None -> List.nth_opt signature.parameters position
      | Some _ when position = 0 -> None
      | Some _ -> List.nth_opt signature.parameters (position - 1)
    in
    match parameter with
    | Some parameter -> List.mem parameter.name signature.capture_free_parameters
    | None -> false
  in
  match callee.target with
  | Indirect _ -> true
  | _ -> Option.fold ~none:false ~some:is_declared (find_callee_signature context callee)

let list_modified_parts context (callee : Mir.callee) position (argument_type : Types.ty)
    (place : Place.t) =
  let interface = context.lookups.interface in
  match
    Call_edges.list_callee_modified_parts
      ~read_signature:(Interface.Impls.read_signature interface)
      interface Types.no_substitution callee position
  with
  | None -> None
  | Some parts ->
      if List.exists (fun (part : Types.modified) -> part.field_path = []) parts then None
      else
        let argument_type =
          Interface.Impls.normalize interface ~list_bounds:context.list_bounds argument_type
        in
        let rec resolve_parts resolved = function
          | [] -> Some (List.rev resolved)
          | (part : Types.modified) :: rest -> (
              match
                Interface.Definition.find_field_path_type interface ~from:context.module_
                  argument_type part.field_path
              with
              | Ok part_type ->
                  let part_place : Place.t =
                    {
                      place with
                      steps =
                        place.steps @ List.map (fun field -> Place.Field field) part.field_path;
                    }
                  in
                  resolve_parts ((part_place, part_type) :: resolved) rest
              | Error _ -> None)
        in
        resolve_parts [] parts

let find_mode_keyword context (place : Source.origin) =
  Hashtbl.find_opt context.mode_keywords (Source.locate_origin place)

let find_place_without_keyword context (place : Source.origin) =
  Hashtbl.find_opt context.places_without_keyword (Source.locate_origin place)

let report context diagnostic =
  let description = Catalog.Ownership_description.describe diagnostic in
  let is_reported =
    List.exists
      (fun reported ->
        let (reported : Catalog.description) = Catalog.describe reported in
        reported.location = description.location && reported.message = description.message)
      context.diagnostics
  in
  if not is_reported then context.diagnostics <- Catalog.Ownership diagnostic :: context.diagnostics

let classify_binding_mode context (root : Place.root) : Language.Mode.t =
  match root with
  | Constant _ -> Read
  | Environment | Temporary _ -> Own
  | Local local ->
      Option.value ~default:Language.Mode.Own (Local_table.find_opt context.binding_modes local)

let views_literal context (root : Place.root) =
  match root with
  | Local local -> Local_table.mem context.literal_views local
  | Temporary _ | Constant _ | Environment -> false

let find_root context (root : Place.root) : Catalog.Ownership.root =
  match root with
  | Local Self -> Self
  | Local local -> (
      match
        (Local_table.find_opt context.names local, Local_table.find_opt context.origins local)
      with
      | Some name, _ -> Named name
      | None, Some origin -> Unnamed origin
      | None, None -> Compiler_bug.raise_bug ~stage:"Ownership" "a local that no body holds")
  | Temporary _ -> Temporary
  | Constant path -> Constant path
  | Environment -> Environment

let find_place context (place : Place.t) : Catalog.Ownership.place =
  {
    root = find_root context place.root;
    steps =
      List.map
        (function
          | Place.Field name -> Catalog.Ownership.Field name | Element _ | Range _ -> Indexed)
        place.steps;
  }

let note_owned_scrutinee context (body : Mir.Graph.body) ~bound ~(viewed : Mir.place) =
  match (body.locals.(bound), viewed.root) with
  | ( {
        kind = Source { local = binding; mode = Read; is_binding = true; _ };
        is_bound_from_a_local = true;
        _;
      },
      Local scrutinee_local )
    when not (List.mem scrutinee_local body.captures) -> (
      match body.locals.(scrutinee_local).kind with
      | Source { local = scrutinee; _ }
        when classify_binding_mode context (Local scrutinee) = Own
             && List.for_all
                  (function Mir.Field _ | Variant_field _ -> true | Element _ | Range _ -> false)
                  viewed.projections ->
          Local_table.replace context.owned_scrutinees binding
            { scrutinee; is_part = viewed.projections <> [] }
      | Source _ | Temporary | Lent _ -> ())
  | _ -> ()

let find_owned_scrutinee context (root : Place.root) : Catalog.Ownership.scrutinee option =
  match root with
  | Local local -> (
      match Local_table.find_opt context.owned_scrutinees local with
      | Some owned ->
          Some { scrutinee = find_root context (Local owned.scrutinee); is_part = owned.is_part }
      | None -> None)
  | Temporary _ | Constant _ | Environment -> None

let collect context (mir : Mir.Graph.t) ~mode_keywords =
  List.iter
    (fun (place, written) -> Hashtbl.replace context.mode_keywords place written)
    mode_keywords;
  let visit_body (body : Mir.Graph.body) =
    Array.iteri
      (fun local (info : Mir.local_info) ->
        (match info.kind with
        | Source { local = core; _ } ->
            Local_table.replace context.origins core info.origin;
            Option.iter (Local_table.replace context.names core) (Mir.find_local_name core)
        | Temporary | Lent _ -> ());
        match info.kind with
        | Source { local = core; mode; is_var; is_binding = true }
          when not (List.mem local body.captures) ->
            Local_table.replace context.binding_modes core mode;
            Local_table.replace context.types core info.type_;
            if is_var then context.mutable_locals <- core :: context.mutable_locals
        | Source _ | Temporary | Lent _ -> ())
      body.locals;
    Array.iter
      (fun (basic : Mir.Graph.basic_block) ->
        List.iter
          (fun (statement : Mir.Graph.statement) ->
            match statement.kind with
            | Basic
                (Assign
                   {
                     target = { root = Local local; projections = [] };
                     value = Operand (Borrow { place = { root = Literal _; _ }; _ });
                   }) -> (
                match body.locals.(local).kind with
                | Source { local = core; is_binding = true; _ } ->
                    Local_table.replace context.literal_views core ()
                | Source { is_binding = false; _ } | Temporary | Lent _ -> ())
            | Basic
                (Assign
                   {
                     target = { root = Local bound; projections = [] };
                     value = Operand (Borrow { place = viewed; mode = Read; _ });
                   }) ->
                note_owned_scrutinee context body ~bound ~viewed
            | Basic _ | Provide_start _ | Provide_end -> ())
          basic.statements)
      body.blocks
  in
  visit_body mir.body;
  Array.iter visit_body mir.lambdas;
  context.parameters <-
    List.rev
      (List.filter_map
         (fun local ->
           match mir.body.locals.(local).kind with
           | Source { local = core; _ } -> Some core
           | Temporary | Lent _ -> None)
         mir.body.parameters)

let cover_with_mode_keyword context (place : Source.origin) : Source.origin Catalog.range =
  match find_mode_keyword context place with
  | Some written -> { covering = [ Written written; place ] }
  | None -> { covering = [ place ] }
