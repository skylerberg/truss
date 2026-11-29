let regions_disjoint (first : Store.access_region) (second : Store.access_region) =
  match (first, second) with
  | Single i1, Single i2 -> Logic.not_ (Logic.equal i1 i2)
  | Single i, Slice { start; stop } | Slice { start; stop }, Single i ->
      Logic.(less i start ||| less_equal stop i)
  | Slice { start = s1; stop = e1 }, Slice { start = s2; stop = e2 } ->
      Logic.(less_equal e1 s1 ||| less_equal e2 s2 ||| less_equal e1 s2 ||| less_equal e2 s1)

let combine_guards left right =
  if left == right || left = right then Some left
  else
    let left_parts = Logic.list_conjuncts left and right_parts = Logic.list_conjuncts right in
    if
      List.mem (Logic.Boolean false) right_parts
      || List.exists
           (fun part -> part = Logic.Boolean false || List.mem (Logic.not_ part) right_parts)
           left_parts
    then None
    else Some (Logic.( &&& ) left right)

let shift_region offset : Store.access_region -> Store.access_region = function
  | Single index -> Single (Logic.add offset index)
  | Slice { start; stop } -> Slice { start = Logic.add offset start; stop = Logic.add offset stop }

let read_innermost_node selection =
  match List.rev selection with
  | innermost :: _ -> innermost
  | [] -> Env.raise_bug "a selection of no range or element"

let list_selected_places (accesses : Store.element_access list) ?innermost_entry selection =
  let list_entries node =
    List.filter (fun (access : Store.element_access) -> access.node = node) accesses
  in
  let rec walk offset guard = function
    | [] -> Env.raise_bug "a selection of no range or element"
    | [ innermost ] ->
        let entries =
          match innermost_entry with Some entry -> [ entry ] | None -> list_entries innermost
        in
        List.filter_map
          (fun (entry : Store.element_access) ->
            Option.map
              (fun guard -> { entry with guard; region = shift_region offset entry.region })
              (combine_guards guard entry.guard))
          entries
    | range :: inner ->
        List.concat_map
          (fun (entry : Store.element_access) ->
            match (combine_guards guard entry.guard, entry.region) with
            | None, _ -> []
            | Some guard, Slice { start; _ } -> walk (Logic.add offset start) guard inner
            | Some _, Single _ -> Env.raise_bug "a selection that selects inside an element")
          (list_entries range)
  in
  walk (Logic.int 0) (Logic.Boolean true) selection

let note_access (env : Env.t) ~source ~is_ghost (store : Store.t) ~(node : Core.id)
    ~(origin : Core.origin) ?(guard = Logic.Boolean true) (region : Store.access_region) :
    Vc.block * Store.t =
  if is_ghost || not (Env.is_home env source) then ([], store)
  else
    let pairs = env.lookups.list_must_be_disjoint source.key in
    let mentions (first, second) = List.mem node first || List.mem node second in
    if not (List.exists mentions pairs) then ([], store)
    else
      let entry : Store.element_access = { node; region; guard; origin } in
      if List.mem entry store.element_accesses then ([], store)
      else
        let existing = store.element_accesses in
        let store = Store.record_element_access store entry in
        let location = Env.locate env source origin in
        let checks =
          List.concat_map
            (fun (first, second) ->
              let left_places, right_places =
                if read_innermost_node first = node then
                  ( list_selected_places existing ~innermost_entry:entry first,
                    list_selected_places existing second )
                else if read_innermost_node second = node then
                  ( list_selected_places existing first,
                    list_selected_places existing ~innermost_entry:entry second )
                else ([], [])
              in
              List.concat_map
                (fun (left : Store.element_access) ->
                  List.concat_map
                    (fun (right : Store.element_access) ->
                      match combine_guards left.guard right.guard with
                      | None -> []
                      | Some both_run ->
                          Vc.assert_check
                            (Vc.make_check location
                               (May_alias
                                  {
                                    first = Env.quote source left.origin;
                                    second = Env.quote source right.origin;
                                  })
                               (Logic.( ==> ) both_run (regions_disjoint left.region right.region))))
                    right_places)
                left_places)
            pairs
        in
        (checks, store)
