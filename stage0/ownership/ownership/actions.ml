type view = Borrow_of of Place.t | Copy_of_view_in of Place.t | Capture_of of Mir.source_local

let extract_viewed_place = function
  | Borrow_of place | Copy_of_view_in place -> place
  | Capture_of local -> { root = Local local; steps = [] }

type loan = { borrowed : Place.t; mode : Language.Mode.t; duration : Mir.loan_duration }

type borrowed_argument = {
  place : Place.t;
  modified : Place.t list;
  access : Catalog.Ownership.argument_access;
  origin : Source.origin;
  position : int;
}

let modifies_through_captures (argument : borrowed_argument) =
  match argument.access with Listed_by_lambda | Modifying_function -> true | Passed _ -> false

type view_argument = { position : int; views : view list; origin : Source.origin }
type scope_end = { root : Place.root; origin : Source.origin }
type escaping_root = Owned_by_method of Place.root | Other_parameter of Place.root

type action =
  | Read of Place.t
  | Move of { place : Place.t; type_ : Types.ty; is_returned : bool; is_captured : bool }
  | Move_out_of_lent
  | Mutate of { place : Place.t; modified : Place.t list }
  | Call_modifying_function of Place.t
  | Assign of Place.t
  | Bind of Mir.source_local list
  | Yield_point of { views : view list; escaping : escaping_root option }
  | Bind_views of { locals : Mir.source_local list; views : view list }
  | Store of { place : Place.t; views : view list; replaces_root : bool }
  | Return_view of view list
  | End_scopes of scope_end list
  | Bind_lent_part
  | Pass_owned_function of view list
  | Start_loan of { loan : int; loans : loan list }
  | End_loans of int list
  | Arguments of {
      borrowed_arguments : borrowed_argument list;
      view_arguments : view_argument list;
    }

type position = { block : Mir.Graph.block; index : int }
type step = { action : action; origin : Source.origin }
type fork_join_block = { schedule : Language.Loop_mode.t; branches : position list list }

type fork_join_loop = {
  schedule : Language.Loop_mode.t;
  body : position list;
  pattern_locals : Mir.source_local list;
  temporaries : Mir.local list;
}

type t = {
  body : Mir.Graph.body;
  steps : step list array array;
  fork_join_blocks : fork_join_block list;
  fork_join_loops : fork_join_loop list;
}

type held =
  | Alias of Mir.place
  | Value of { views : view list; lent : Place.t list }
  | Lent_part of { views : view list; is_loop_part : bool }

let make_value views = Value { views; lent = [] }

type reach = Place_of of view | Views of view list

let list_reach_views = function Place_of view -> [ view ] | Views views -> views

type lent_part_binding = { binding : Mir.local; part : Mir.local; origin : Source.origin }

type builder = {
  context : Context.context;
  moves : Moves.t;
  body : Mir.Graph.body;
  captured : Mir.source_local list;
  modifying_functions : Mir.source_local list;
  held : (Mir.local, held) Hashtbl.t;
  returned_temporaries : Mir.local list;
  loop_elements : Mir.local list;
  loop_body_starts : (Mir.Graph.block, int) Hashtbl.t;
  mutable unassigned_locals : Mir.local list;
  mutable lent_part_bindings : lent_part_binding list;
  mutable pending_lend_loan : (Mir.operand * Place.t list) option;
  mutable position : position;
  mutable written : step list;
}

let raise_bug message = Compiler_bug.raise_bug ~stage:"Ownership" message
let emit builder action origin = builder.written <- { action; origin } :: builder.written
let lookup_local_info (builder : builder) local = builder.body.locals.(local)

let find_core_local builder (local : Mir.local) =
  match (lookup_local_info builder local).kind with
  | Source { local; _ } -> Some local
  | Temporary | Lent _ -> None

let union known added = known @ List.filter (fun item -> not (List.mem item known)) added

let list_held_views (held : held) =
  match held with
  | Value { views; _ } | Lent_part { views; _ } -> views
  | Alias _ -> raise_bug "the views of a local that stands for a place"

let merge_held (known : held) (value : held) : held =
  if known = value then value
  else
    match (known, value) with
    | Value known, Value value ->
        Value { views = union known.views value.views; lent = union known.lent value.lent }
    | Lent_part part, Value value -> Lent_part { part with views = union part.views value.views }
    | (Alias _ | Value _ | Lent_part _), _ -> raise_bug "a local assigned values of two kinds"

let hold builder (place : Mir.place) (value : held) =
  match place with
  | { root = Local local; projections = [] } ->
      Hashtbl.replace builder.held local
        (match Hashtbl.find_opt builder.held local with
        | Some known -> merge_held known value
        | None -> value)
  | _ -> ()

let rec resolve_alias builder (place : Mir.place) : Mir.place =
  match place.root with
  | Local local -> (
      match Hashtbl.find_opt builder.held local with
      | Some (Alias aliased) ->
          let aliased = resolve_alias builder aliased in
          { aliased with projections = aliased.projections @ place.projections }
      | _ -> place)
  | Constant _ | Literal _ -> place

let is_alias builder local =
  match Hashtbl.find_opt builder.held local with Some (Alias _) -> true | _ -> false

let find_held_root builder (place : Mir.place) =
  match (resolve_alias builder place).root with
  | Local local -> Option.map (fun held -> (local, held)) (Hashtbl.find_opt builder.held local)
  | Constant _ | Literal _ -> None

let track_place builder (place : Mir.place) : Place.t option =
  let place = resolve_alias builder place in
  let base =
    match place.root with
    | Constant { path; _ } -> Some { Place.root = Constant path; steps = [] }
    | Literal _ -> None
    | Local local -> (
        match (find_core_local builder local, Hashtbl.find_opt builder.held local) with
        | Some local, _ -> Some { Place.root = Local local; steps = [] }
        | None, _
          when Mir.is_in_sequence place && (lookup_local_info builder local).kind = Temporary ->
            Some { Place.root = Temporary local; steps = [] }
        | None, _ -> None)
  in
  Option.map
    (fun (base : Place.t) ->
      List.fold_left
        (fun (place : Place.t) (projection : Mir.projection) ->
          match projection with
          | Field field -> { place with steps = place.steps @ [ Field field ] }
          | Variant_field _ -> place
          | Element { node; _ } -> { place with steps = place.steps @ [ Element node ] }
          | Range { node; _ } -> { place with steps = place.steps @ [ Range node ] })
        base place.projections)
    base

let find_untracked_lent_part builder (place : Mir.place) =
  match find_held_root builder place with Some (local, Lent_part _) -> Some local | _ -> None

let is_loop_part builder (place : Mir.place) =
  match find_held_root builder place with
  | Some (_, Lent_part { is_loop_part; _ }) -> is_loop_part
  | _ -> false

let is_temporary builder (place : Mir.place) =
  match (resolve_alias builder place).root with
  | Local local -> (lookup_local_info builder local).kind = Temporary
  | Constant _ | Literal _ -> false

let is_inside_view builder (place : Mir.place) =
  let interface = builder.context.lookups.interface in
  let normalize type_ =
    Interface.Impls.normalize interface ~list_bounds:builder.context.list_bounds type_
  in
  let find_field_type type_ ~variant field =
    match Types.strip_view (normalize type_) with
    | Types.Named { path; arguments } -> (
        match Interface.Definition.find_type_interface interface path with
        | Some type_interface ->
            let fields =
              match variant with
              | None -> Types.instantiate_fields type_interface arguments
              | Some variant ->
                  Option.bind (Types.instantiate_variants type_interface arguments) (fun variants ->
                      Option.bind
                        (List.find_opt
                           (fun (declared : Types.variant) -> declared.variant_name = variant)
                           variants)
                        (fun (declared : Types.variant) -> declared.fields))
            in
            Option.bind fields (fun fields ->
                Option.map
                  (fun (declared : Types.field) -> declared.field_type)
                  (List.find_opt
                     (fun (declared : Types.field) -> declared.field_name = field)
                     fields))
        | None -> None)
    | _ -> None
  in
  let rec walk type_ (projections : Mir.projection list) =
    match projections with
    | _ when Types.is_view (normalize type_) -> true
    | [] -> false
    | Field field :: rest -> (
        match find_field_type type_ ~variant:None field with
        | Some field_type -> walk field_type rest
        | None -> false)
    | Variant_field { variant; field } :: rest -> (
        match find_field_type type_ ~variant:(Some variant) field with
        | Some field_type -> walk field_type rest
        | None -> false)
    | Element { sequence; _ } :: rest -> (
        Types.is_view sequence
        ||
        match Types.find_sequence_element (Types.strip_view (normalize sequence)) with
        | Some element -> walk element rest
        | None -> false)
    | Range { sequence; _ } :: rest -> Types.is_view sequence || walk sequence rest
  in
  match place.root with
  | Local local -> walk (lookup_local_info builder local).type_ place.projections
  | Constant _ | Literal _ -> false

let access_place builder (place : Mir.place) ~(borrowed_as : Types.ty option) =
  let place = resolve_alias builder place in
  let ranges_an_owner =
    match List.rev place.projections with
    | Range { sequence; _ } :: _ -> not (Types.is_view sequence)
    | (Element _ | Field _ | Variant_field _) :: _ | [] -> false
  in
  match (track_place builder place, borrowed_as) with
  | Some tracked, None when ranges_an_owner -> Views [ Borrow_of tracked ]
  | Some tracked, None -> Views [ Copy_of_view_in tracked ]
  | Some tracked, Some type_ ->
      Place_of
        (if
           is_inside_view builder place
           || (Context.lends_nothing builder.context type_ && not ranges_an_owner)
         then Copy_of_view_in tracked
         else Borrow_of tracked)
  | None, _ -> (
      match place.root with
      | Constant _ | Literal _ -> Views []
      | Local local -> (
          let info = lookup_local_info builder local in
          let is_owned_temporary =
            info.kind = Temporary
            && (not (is_inside_view builder place))
            &&
            match borrowed_as with
            | Some type_ ->
                (not (Context.lends_nothing builder.context type_))
                && not (Context.is_view builder.context type_)
            | None -> false
          in
          match Hashtbl.find_opt builder.held local with
          | (Some (Value _) | None) when is_owned_temporary ->
              Views [ Borrow_of { root = Temporary local; steps = [] } ]
          | Some (Value { views; _ } | Lent_part { views; _ }) -> Views views
          | None -> Views []
          | Some (Alias _) -> raise_bug "an untracked local that names a place"))

let list_copy_views builder place = list_reach_views (access_place builder place ~borrowed_as:None)

let access_operand builder ~is_use_by_reference (operand : Mir.operand) =
  match operand with
  | Borrow { place; type_; _ } -> access_place builder place ~borrowed_as:(Some type_)
  | Use { place; type_; _ } ->
      access_place builder place ~borrowed_as:(if is_use_by_reference then Some type_ else None)
  | Take { place; _ } -> access_place builder place ~borrowed_as:None
  | Immediate _ -> Views []

let access_value builder operand = access_operand builder ~is_use_by_reference:false operand

let access_argument builder (mode : Language.Mode.t) operand =
  access_operand builder ~is_use_by_reference:(mode <> Own) operand

let find_reached_place = function
  | Place_of view -> Some (extract_viewed_place view)
  | Views _ -> None

let find_operand_type : Mir.operand -> Types.ty option = function
  | Use { type_; _ } | Borrow { type_; _ } | Take { type_; _ } -> Some type_
  | Immediate _ -> None

let find_operand_origin : Mir.operand -> Source.origin option = function
  | Use { origin; _ } | Borrow { origin; _ } | Take { origin; _ } -> Some origin
  | Immediate _ -> None

let is_view_operand builder operand =
  match find_operand_type operand with
  | Some type_ -> Context.is_view builder.context type_
  | None -> false

let list_operand_views builder operand = list_reach_views (access_value builder operand)

let list_argument_views builder mode operand =
  list_reach_views (access_argument builder mode operand)

let list_given_views builder (operand : Mir.operand) =
  match operand with
  | (Use _ | Take _) when not (is_view_operand builder operand) -> []
  | Use _ | Take _ | Borrow _ | Immediate _ -> list_operand_views builder operand

let find_lent_place builder (mode : Language.Mode.t) operand =
  match access_argument builder mode operand with
  | Place_of view -> Some (extract_viewed_place view)
  | Views _ -> None

let find_stored_type builder (mode : Language.Mode.t) operand =
  match access_argument builder mode operand with
  | Place_of _ -> find_operand_type operand
  | Views _ -> None

let list_lent_places builder (operand : Mir.operand) =
  match (access_value builder operand, operand) with
  | Place_of view, _ -> [ extract_viewed_place view ]
  | Views _, Use { place = { root = Local local; projections = [] }; _ } -> (
      match Hashtbl.find_opt builder.held local with Some (Value { lent; _ }) -> lent | _ -> [])
  | Views _, (Use _ | Borrow _ | Take _ | Immediate _) -> []

let result_may_view builder (mode : Language.Mode.t) type_ =
  (mode <> Own && not (Context.lends_nothing builder.context type_))
  || Context.is_view builder.context type_

let find_viewable_argument builder ({ mode; value; _ } : Mir.argument) =
  match find_operand_type value with
  | Some type_ when result_may_view builder mode type_ -> Some (mode, value)
  | _ -> None

let list_viewable_arguments builder (call : Mir.call) =
  List.filter_map (find_viewable_argument builder) (Mir.list_parameter_arguments call)

let is_captured builder (place : Place.t) =
  match place.root with
  | Local local -> List.mem local builder.captured
  | Temporary _ | Constant _ | Environment -> false

let evaluate builder ~is_returned (use : Moves.use) =
  let read place origin =
    Option.iter (fun tracked -> emit builder (Read tracked) origin) (track_place builder place)
  in
  match use.operand with
  | Some (Use { place; type_; origin; _ } | Borrow { place; type_; origin; _ }) when use.moves -> (
      match track_place builder place with
      | Some ({ root = Constant _; _ } as tracked)
        when builder.context.is_constant && Option.is_none use.passed ->
          emit builder (Read tracked) origin
      | Some tracked ->
          emit builder
            (Move { place = tracked; type_; is_returned; is_captured = is_captured builder tracked })
            origin
      | None ->
          if Option.is_some (find_untracked_lent_part builder place) then
            emit builder Move_out_of_lent origin)
  | Some (Use { place; origin; _ } | Take { place; origin; _ }) -> read place origin
  | Some (Borrow { place; mode = Read | Own; origin; _ }) -> (
      match place.root with Local local when is_alias builder local -> () | _ -> read place origin)
  | None -> read use.place use.origin
  | Some (Borrow { mode = Mut; _ } | Immediate _) -> ()

let find_modified_parts builder (callee : Mir.callee) position (operand : Mir.operand)
    (place : Place.t) =
  Option.bind (find_operand_type operand) (fun argument_type ->
      Context.list_modified_parts builder.context callee position argument_type place)

let find_place_type builder (place : Mir.place) =
  let place = resolve_alias builder place in
  let base_type =
    match place.root with
    | Local local -> Some (lookup_local_info builder local).type_
    | Constant _ | Literal _ -> None
  in
  let rec collect_fields = function
    | [] -> Some []
    | Mir.Field field :: rest -> Option.map (fun fields -> field :: fields) (collect_fields rest)
    | (Variant_field _ | Element _ | Range _) :: _ -> None
  in
  match (base_type, collect_fields place.projections) with
  | Some base_type, Some field_path -> (
      let interface = builder.context.lookups.interface in
      let base_type =
        Interface.Impls.normalize interface ~list_bounds:builder.context.list_bounds base_type
      in
      match
        Interface.Definition.find_field_path_type interface ~from:builder.context.module_ base_type
          field_path
      with
      | Ok ty -> Some ty
      | Error _ -> None)
  | _ -> None

let borrow_mut builder (operand : Mir.operand) =
  Option.iter
    (fun origin ->
      Option.iter
        (fun place -> emit builder (Mutate { place; modified = [ place ] }) origin)
        (find_reached_place (access_argument builder Mut operand)))
    (find_operand_origin operand)

let is_modifying_function builder (place : Place.t) =
  match place with
  | { root = Local local; steps = [] } -> List.mem local builder.modifying_functions
  | _ -> false

let list_modifying_functions builder mode operand =
  match builder.modifying_functions with
  | [] -> []
  | _ :: _ ->
      List.sort_uniq compare
        (List.filter (is_modifying_function builder)
           (List.map extract_viewed_place (list_argument_views builder mode operand)))

let list_argument_modified builder (call : Mir.call) position (argument : Mir.argument) place =
  if argument.is_lent_capture then [ place ]
  else
    match find_modified_parts builder call.callee position argument.value place with
    | Some parts -> List.map fst parts
    | None -> [ place ]

let emit_call builder (call : Mir.call) origin =
  let emit_calls_of mode operand =
    Option.iter
      (fun operand_origin ->
        List.iter
          (fun place -> emit builder (Call_modifying_function place) operand_origin)
          (list_modifying_functions builder mode operand))
      (find_operand_origin operand)
  in
  (match call.callee.target with
  | Indirect callee -> emit_calls_of Read callee
  | Function _ | Trait_method _ | Capability_method _ | Intrinsic _ -> ());
  List.iteri
    (fun position ({ mode; value; _ } as argument : Mir.argument) ->
      emit_calls_of mode value;
      if mode = Mut then
        Option.iter
          (fun argument_origin ->
            Option.iter
              (fun place ->
                emit builder
                  (Mutate
                     {
                       place;
                       modified = list_argument_modified builder call position argument place;
                     })
                  argument_origin)
              (find_reached_place (access_argument builder Mut value)))
          (find_operand_origin value))
    call.arguments;
  let borrowed_arguments =
    List.concat
      (List.mapi
         (fun position ({ mode; value; is_lent_capture; _ } as argument : Mir.argument) ->
           match find_operand_origin value with
           | None -> []
           | Some origin ->
               let modifying_functions = list_modifying_functions builder mode value in
               let passed =
                 match find_lent_place builder mode value with
                 | Some place when not (List.mem place modifying_functions) ->
                     let modified =
                       if mode = Mut then
                         list_argument_modified builder call position argument place
                       else []
                     and access : Catalog.Ownership.argument_access =
                       if is_lent_capture then Listed_by_lambda else Passed mode
                     in
                     [ { place; modified; access; origin; position } ]
                 | Some _ | None -> []
               in
               passed
               @ List.map
                   (fun place ->
                     { place; modified = [ place ]; access = Modifying_function; origin; position })
                   modifying_functions)
         call.arguments)
  in
  let view_arguments =
    List.concat
      (List.mapi
         (fun position ({ mode; value; _ } : Mir.argument) ->
           if is_view_operand builder value then
             let lent = find_lent_place builder mode value in
             match
               ( find_operand_origin value,
                 List.filter
                   (fun view ->
                     Some view <> Option.map (fun place -> Borrow_of place) lent
                     && not (is_modifying_function builder (extract_viewed_place view)))
                   (list_argument_views builder mode value) )
             with
             | Some _, [] | None, _ -> []
             | Some origin, views -> [ { position; views; origin } ]
           else [])
         call.arguments)
  in
  if List.length borrowed_arguments > 1 || (borrowed_arguments <> [] && view_arguments <> []) then
    emit builder (Arguments { borrowed_arguments; view_arguments }) origin;
  let can_store_in target (other : Mir.operand) =
    match find_operand_type other with
    | Some (Types.Function stored) when not (Context.is_view builder.context stored.output) ->
        Context.holds_function_accepting builder.context stored target
    | _ -> true
  in
  List.iteri
    (fun position (argument : Mir.argument) ->
      match argument with
      | { mode = Mut; value = target; _ } -> (
          match (find_lent_place builder Mut target, find_stored_type builder Mut target) with
          | Some place, Some stored_type ->
              let targets =
                match find_modified_parts builder call.callee position target place with
                | Some parts -> parts
                | None -> [ (place, stored_type) ]
              in
              List.iter
                (fun (target_place, target_type) ->
                  if Context.is_view builder.context target_type then
                    let others =
                      List.filter
                        (fun (_, other) ->
                          other != target && is_view_operand builder other
                          && can_store_in target_type other)
                        (list_viewable_arguments builder call)
                    in
                    emit builder
                      (Store
                         {
                           place = target_place;
                           views =
                             List.concat_map
                               (fun (mode, other) -> list_argument_views builder mode other)
                               others;
                           replaces_root = false;
                         })
                      origin)
                targets
          | _ -> ())
      | _ -> ())
    (Mir.list_parameter_arguments call);
  List.iteri
    (fun position (argument : Mir.argument) ->
      match argument with
      | { mode = Own; value = Use { type_ = Types.Function _; origin; _ } as value; _ }
        when Context.stores_function builder.context call.callee position ->
          emit builder (Pass_owned_function (list_argument_views builder Own value)) origin
      | _ -> ())
    call.arguments

let list_result_views builder (call : Mir.call) =
  List.concat_map
    (fun (mode, value) -> list_argument_views builder mode value)
    (list_viewable_arguments builder call)

let make_lent_part builder (call : Mir.call) ~part_type ~is_loop_part =
  let views =
    if Context.is_view builder.context part_type then list_result_views builder call
    else
      match call.arguments with
      | first :: _ -> (
          match find_viewable_argument builder first with
          | Some (mode, receiver) -> list_argument_views builder mode receiver
          | None -> [])
      | [] -> []
  in
  Lent_part { views; is_loop_part }

let compute_rvalue_held builder (value : Mir.rvalue) : held =
  match value with
  | Operand (Use { place = { root = Local local; projections } as place; _ })
    when (lookup_local_info builder local).kind = Temporary && not (Mir.is_in_sequence place) -> (
      match (Hashtbl.find_opt builder.held local, projections) with
      | Some (Value value), _ :: _ -> Value { value with lent = [] }
      | Some copied, _ -> copied
      | None, _ -> make_value [])
  | Operand operand -> make_value (list_operand_views builder operand)
  | Operation _ | Compare _ | Is_variant _ | Function_value _ | Value_parameter _ | Specification _
    ->
      make_value []
  | Not operand | Convert { value = operand; _ } | Copy operand ->
      make_value (list_operand_views builder operand)
  | Construct { fields; _ } ->
      let supplied = List.map snd fields in
      Value
        {
          views = List.concat_map (list_given_views builder) supplied;
          lent = List.concat_map (list_lent_places builder) supplied;
        }
  | Array elements -> make_value (List.concat_map (list_given_views builder) elements)
  | Lambda { captures = []; _ } -> make_value []
  | Lambda { captures; _ } ->
      make_value
        (Borrow_of { root = Environment; steps = [] }
        :: List.filter_map
             (fun (capture : Mir.capture) ->
               if capture.is_modified then None else Some (Capture_of capture.local))
             captures)

let emit_bound_value builder (local : Mir.local) (source_local : Mir.source_local)
    (value : Mir.rvalue) origin ~is_var =
  let type_ = (lookup_local_info builder local).type_ in
  let holds_views = Context.is_view builder.context type_ in
  let views =
    match value with
    | Operand (Borrow { place; type_ = part_type; _ } as borrowed) ->
        let is_loop_part = is_loop_part builder place in
        (match find_untracked_lent_part builder place with
        | Some part
          when (not is_var) && (not is_loop_part)
               && ((not (Context.is_plain builder.context part_type))
                  || Context.is_view builder.context part_type) ->
            builder.lent_part_bindings <-
              { binding = local; part; origin } :: builder.lent_part_bindings
        | _ -> ());
        if
          holds_views || is_temporary builder place || is_loop_part
          || Option.is_some (track_place builder place)
             && not (Context.is_plain builder.context part_type)
        then list_operand_views builder borrowed
        else []
    | _ when holds_views -> list_held_views (compute_rvalue_held builder value)
    | _ -> []
  in
  let is_copy_of_loop_part =
    Context.is_plain builder.context type_
    &&
    match value with
    | Operand (Use { place; _ } | Borrow { place; _ }) -> is_loop_part builder place
    | _ -> false
  in
  let views =
    if is_copy_of_loop_part then
      List.map (fun view -> Copy_of_view_in (extract_viewed_place view)) views
    else views
  in
  let aliases_literal =
    match value with Operand (Borrow { place = { root = Literal _; _ }; _ }) -> true | _ -> false
  in
  if holds_views || aliases_literal || views <> [] then
    emit builder (Bind_views { locals = [ source_local ]; views }) origin

let list_returned_temporaries (body : Mir.Graph.body) =
  let returned = ref [] in
  Array.iter
    (fun (block : Mir.Graph.basic_block) ->
      match block.terminator with
      | Return (Some (Use { place = { root = Local local; projections = [] }; _ }))
      | Cancel
          { returned = Some (Use { place = { root = Local local; projections = [] }; _ }, _); _ }
        when body.locals.(local).kind = Temporary ->
          returned := local :: !returned
      | _ -> ())
    body.blocks;
  let changed = ref true in
  while !changed do
    changed := false;
    Array.iter
      (fun (block : Mir.Graph.basic_block) ->
        List.iter
          (fun (statement : Mir.Graph.statement) ->
            match statement.kind with
            | Basic
                (Assign
                   {
                     target = { root = Local target; projections = [] };
                     value = Operand (Use { place = { root = Local source; projections = [] }; _ });
                     _;
                   })
              when List.mem target !returned
                   && body.locals.(source).kind = Temporary
                   && not (List.mem source !returned) ->
                returned := source :: !returned;
                changed := true
            | Basic _ | Provide_start _ | Provide_end -> ())
          block.statements)
      body.blocks
  done;
  !returned

let list_loans builder (borrowed : Mir.operand) mode duration : loan list =
  List.map
    (fun view : loan -> { borrowed = extract_viewed_place view; mode; duration })
    (list_given_views builder borrowed)

let read_uses builder ?(is_returned = fun _ -> false) ?(skip = fun _ -> false) uses =
  List.iter
    (fun (use : Moves.use) ->
      if not (skip use) then evaluate builder ~is_returned:(is_returned use) use)
    uses

let record_temporary_views builder (place : Mir.place) (held : held) origin =
  match place with
  | { root = Local local; projections = [] }
    when (lookup_local_info builder local).kind = Temporary
         && (not (List.mem local builder.returned_temporaries))
         && Context.is_view builder.context (lookup_local_info builder local).type_ ->
      let views = list_held_views held in
      if views <> [] then
        emit builder
          (Store
             { place = { root = Place.Temporary local; steps = [] }; views; replaces_root = true })
          origin
  | _ -> ()

let emit_statement builder (statement : Mir.Graph.statement) =
  let origin = statement.origin in
  let uses = Moves.list_statement_uses builder.moves statement in
  let pending_lend_loan = builder.pending_lend_loan in
  builder.pending_lend_loan <- None;
  match statement.kind with
  | Provide_start { provided; _ } ->
      read_uses builder uses;
      List.iter
        (fun (provided : Mir.provided) ->
          if provided.mode = Mut then borrow_mut builder provided.value)
        provided
  | Provide_end -> ()
  | Basic basic -> (
      match basic with
      | Live locals ->
          builder.unassigned_locals <- locals @ builder.unassigned_locals;
          let core = List.filter_map (find_core_local builder) locals in
          if core <> [] then emit builder (Bind core) origin
      | Dead locals ->
          List.iter
            (fun (bound : lent_part_binding) ->
              if List.mem bound.part locals && not (List.mem bound.binding locals) then
                emit builder Bind_lent_part bound.origin)
            builder.lent_part_bindings;
          let ended =
            List.filter_map
              (fun local ->
                let info = lookup_local_info builder local in
                match info.kind with
                | Temporary -> Some { root = Place.Temporary local; origin = info.origin }
                | Source { local = core; _ } ->
                    Some { root = Place.Local core; origin = info.origin }
                | Lent _ -> None)
              locals
          in
          if ended <> [] then emit builder (End_scopes ended) origin;
          builder.lent_part_bindings <-
            List.filter
              (fun (bound : lent_part_binding) ->
                not (List.mem bound.binding locals || List.mem bound.part locals))
              builder.lent_part_bindings
      | Assign { target = { root = Local local; projections = [] } as target; value; _ }
        when List.mem local builder.unassigned_locals
             ||
             match (lookup_local_info builder local).kind with
             | Temporary -> true
             | Lent _ -> not (Hashtbl.mem builder.held local)
             | Source _ -> false -> (
          builder.unassigned_locals <-
            List.filter (fun unassigned -> unassigned <> local) builder.unassigned_locals;
          match (lookup_local_info builder local).kind with
          | Temporary -> (
              match value with
              | Operand (Use { place; _ })
                when List.mem local builder.returned_temporaries
                     && Option.is_some (track_place builder place) ->
                  read_uses builder ~is_returned:(fun _ -> true) uses;
                  let held = make_value (list_copy_views builder place) in
                  hold builder target held;
                  record_temporary_views builder target held origin
              | Operand (Borrow _) -> raise_bug "a temporary assigned a borrow"
              | _ ->
                  read_uses builder uses;
                  let held = compute_rvalue_held builder value in
                  hold builder target held;
                  record_temporary_views builder target held origin)
          | Lent _ -> (
              read_uses builder uses;
              match value with
              | Operand (Borrow { place; _ }) -> hold builder target (Alias place)
              | _ -> raise_bug "a lent local that holds no borrow")
          | Source { local = core; _ } ->
              read_uses builder uses;
              emit_bound_value builder local core value origin
                ~is_var:(List.mem core builder.context.mutable_locals))
      | Assign { target; value; _ } -> (
          read_uses builder uses;
          let target = resolve_alias builder target in
          let result = compute_rvalue_held builder value in
          match track_place builder target with
          | Some place -> (
              emit builder (Assign place) origin;
              match value with
              | Operand operand when is_view_operand builder operand ->
                  emit builder
                    (Store
                       { place; views = list_held_views result; replaces_root = place.steps = [] })
                    origin
              | _ -> ())
          | None -> hold builder { target with projections = [] } result)
      | Call { destination; call = called } ->
          read_uses builder uses;
          emit_call builder called origin;
          Option.iter
            (fun destination ->
              let held = make_value (list_result_views builder called) in
              hold builder destination held;
              record_temporary_views builder destination held origin)
            destination
      | Lend { part; call = called } ->
          read_uses builder uses;
          emit_call builder called origin;
          (match called.arguments with
          | { mode = Mut; value = (Borrow _ | Use _) as receiver; _ } :: _ -> (
              match
                Option.bind
                  (find_lent_place builder Mut receiver)
                  (find_modified_parts builder called.callee 0 receiver)
              with
              | Some parts -> builder.pending_lend_loan <- Some (receiver, List.map fst parts)
              | None -> ())
          | _ -> ());
          hold builder
            { Mir.root = Local part; projections = [] }
            (make_lent_part builder called ~part_type:(lookup_local_info builder part).type_
               ~is_loop_part:(List.mem part builder.loop_elements))
      | Assert _ | Echo _ -> read_uses builder uses
      | Loan_start { loan; borrowed; mode; duration } ->
          let loans =
            match (mode, pending_lend_loan) with
            | Mut, Some (receiver, modified) when borrowed = receiver ->
                list_loans builder borrowed Read duration
                @ List.map (fun part : loan -> { borrowed = part; mode = Mut; duration }) modified
            | _ -> list_loans builder borrowed mode duration
          in
          emit builder (Start_loan { loan; loans }) origin;
          if duration = Loop_body then
            Hashtbl.replace builder.loop_body_starts builder.position.block
              (builder.position.index + 1)
      | Loan_end loans -> emit builder (End_loans loans) origin
      | Ghost_assert _ | Ghost_assign _ | Ghost_choose _ | Proof _ | Evaluated_assert _ -> ())

let pull builder (iteration : Mir.iteration) origin =
  match iteration with
  | Pull { cursor; next; _ } ->
      Option.iter
        (fun tracked ->
          let modified =
            match
              Option.bind (find_place_type builder cursor) (fun cursor_type ->
                  Context.list_modified_parts builder.context next 0 cursor_type tracked)
            with
            | Some parts -> List.map fst parts
            | None -> [ tracked ]
          in
          emit builder (Mutate { place = tracked; modified }) origin)
        (track_place builder cursor)
  | Range _ -> ()

let emit_terminator builder ~returns_to_caller (basic : Mir.Graph.basic_block) =
  let origin = basic.terminator_origin in
  let uses = Moves.list_terminator_uses builder.moves basic in
  let return_value value =
    read_uses builder
      ~is_returned:(fun (use : Moves.use) ->
        match use.operand with
        | Some (Use { place; _ }) -> not (is_temporary builder place)
        | _ -> false)
      uses;
    match value with
    | Some value -> (
        match find_operand_type value with
        | Some type_ when returns_to_caller && Context.is_view builder.context type_ ->
            emit builder (Return_view (list_operand_views builder value)) origin
        | _ -> ())
    | None -> ()
  in
  match basic.terminator with
  | Branch _ -> read_uses builder uses
  | For { iteration; part; _ } -> (
      let part_place = { Mir.root = Local part; projections = [] } in
      match iteration with
      | Range _ -> read_uses builder uses
      | Pull { cursor; _ } ->
          pull builder iteration origin;
          hold builder part_place (make_value (list_copy_views builder cursor)))
  | Yield { part; _ } ->
      let is_temporary_part =
        match part with
        | Use { place = { root = Local local; projections = [] }; _ } ->
            (lookup_local_info builder local).kind = Temporary
        | Borrow _ | Use _ | Take _ | Immediate _ -> false
      in
      read_uses builder ~skip:(fun _ -> is_temporary_part) uses;
      List.iter
        (fun place -> emit builder (Mutate { place; modified = [ place ] }) origin)
        (list_lent_places builder part);
      let find_escaping_root (root : Mir.Lent_roots.root) =
        let find_root local : Place.root =
          match find_core_local builder local with
          | Some core -> Local core
          | None -> Temporary local
        in
        match root with
        | Ends_at_return local -> Some (Owned_by_method (find_root local))
        | Part_of_parameter local when Some local <> List.nth_opt builder.body.parameters 0 ->
            Some (Other_parameter (find_root local))
        | Part_of_parameter _ | Outside_call -> None
      in
      let lent_roots =
        match part with
        | Borrow { place = { root = Local local; projections = [] }; _ }
          when Moves.owns builder.moves local ->
            []
        | Borrow { place; type_; _ } when not (Context.is_plain builder.context type_) ->
            Mir.Lent_roots.list_roots ~owns:(Moves.owns builder.moves)
              ~is_view:(Context.is_view builder.context) builder.body place
        | Borrow _ | Use _ | Take _ | Immediate _ -> []
      in
      let escaping = List.find_map find_escaping_root lent_roots in
      let views = if is_view_operand builder part then list_operand_views builder part else [] in
      emit builder (Yield_point { views; escaping }) origin
  | Return value -> return_value value
  | Cancel { returned; _ } -> return_value (Option.map fst returned)
  | Iteration_end { loop } ->
      pull builder (Mir.Graph.read_loop_head builder.body loop).iteration origin
  | Join _ | Goto _ | Fork _ | Unreachable | Written_unreachable | Todo -> ()

let of_body context moves (body : Mir.Graph.body) ~returns_to_caller : t =
  let builder =
    {
      context;
      moves;
      body;
      captured =
        List.filter_map
          (fun local ->
            match body.locals.(local).kind with
            | Source { local = core; mode = Read | Own; _ } -> Some core
            | Source { mode = Mut; _ } | Temporary | Lent _ -> None)
          body.captures;
      modifying_functions =
        List.filter_map
          (fun (info : Mir.local_info) ->
            match info.kind with
            | Source { local; _ } when Types.may_modify_captures info.type_ -> Some local
            | Source _ | Temporary | Lent _ -> None)
          (Array.to_list body.locals);
      held = Hashtbl.create 32;
      returned_temporaries = list_returned_temporaries body;
      loop_elements =
        Array.to_list body.blocks
        |> List.filter_map (fun (basic : Mir.Graph.basic_block) ->
            match basic.terminator with
            | For { elements = Some { element = From_call part; _ }; _ } -> Some part
            | _ -> None);
      loop_body_starts = Hashtbl.create 4;
      unassigned_locals = [];
      lent_part_bindings = [];
      pending_lend_loan = None;
      position = { block = 0; index = 0 };
      written = [];
    }
  in
  let shape =
    Array.map (fun (basic : Mir.Graph.basic_block) -> List.length basic.statements + 1) body.blocks
  in
  let steps = Array.map (fun count -> Array.make count []) shape in
  let write position body =
    builder.position <- position;
    body ();
    steps.(position.block).(position.index) <- List.rev builder.written;
    builder.written <- []
  in
  Array.iteri
    (fun block (basic : Mir.Graph.basic_block) ->
      List.iteri
        (fun index statement' ->
          write { block; index } (fun () -> emit_statement builder statement'))
        basic.statements;
      write
        { block; index = List.length basic.statements }
        (fun () -> emit_terminator builder ~returns_to_caller basic))
    body.blocks;
  let is_terminator { block; index } = index = List.length body.blocks.(block).statements in
  let list_positions ?(find_start = fun _ -> None) blocks =
    List.concat_map
      (fun block ->
        let first = Option.value ~default:0 (find_start block) in
        List.init (max 0 (shape.(block) - first)) (fun offset -> { block; index = first + offset }))
      (List.sort_uniq compare blocks)
  in
  let fork_join_blocks =
    Array.to_list body.blocks
    |> List.filter_map (fun (basic : Mir.Graph.basic_block) ->
        match basic.terminator with
        | Fork { concurrent; branches; _ } ->
            Some
              {
                schedule = (if concurrent then Concurrent else Parallel);
                branches =
                  List.map
                    (fun (branch : Mir.Graph.branch) -> list_positions branch.blocks)
                    branches;
              }
        | _ -> None)
  in
  let fork_join_loops =
    Array.to_list (Array.mapi (fun block basic -> (block, basic)) body.blocks)
    |> List.filter_map (fun (loop_block, (basic : Mir.Graph.basic_block)) ->
        match basic.terminator with
        | For { body = inside; blocks; loop = { schedule = Parallel | Concurrent; _ } as loop; _ }
          ->
            Some
              {
                schedule = loop.schedule;
                body =
                  List.filter
                    (fun position ->
                      (not (is_terminator position))
                      || Mir.Graph.find_iteration_loop body.blocks.(position.block).terminator
                         <> Some loop_block)
                    (list_positions
                       ~find_start:(fun block ->
                         if block = inside then Hashtbl.find_opt builder.loop_body_starts inside
                         else None)
                       blocks);
                pattern_locals =
                  List.concat_map
                    (fun (statement : Mir.Graph.statement) ->
                      match statement.kind with
                      | Basic (Live locals) -> List.filter_map (find_core_local builder) locals
                      | Basic _ | Provide_start _ | Provide_end -> [])
                    body.blocks.(inside).statements;
                temporaries =
                  List.concat_map
                    (fun block ->
                      List.concat_map
                        (fun statement ->
                          List.filter_map
                            (fun (path : Moves.path) ->
                              if (lookup_local_info builder path.local).kind = Temporary then
                                Some path.local
                              else None)
                            (Moves.list_given_by statement))
                        body.blocks.(block).statements)
                    blocks;
              }
        | _ -> None)
  in
  { body; steps; fork_join_blocks; fork_join_loops }
