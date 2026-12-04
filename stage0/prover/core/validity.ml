type place_value = One of Logic.term | Run of Logic.term * Logic.term
type noted_place = { origin : Source.origin; condition : Logic.term; value : place_value }

type private_state = {
  valid_values : (Types.ty * Logic.term) list Tables.Term_table.t;
  mutable noted_places : (Mir.node * noted_place) list;
  has_predicate : bool Tables.Type_table.t;
}

let private_state =
  Private_state.make_key (fun () ->
      {
        valid_values = Tables.Term_table.create 16;
        noted_places = [];
        has_predicate = Tables.Type_table.create 16;
      })

let type_declarations :
    (State.source * Mir.type_clauses option Lazy.t) option Tables.Path_table.t Private_state.key =
  Private_state.make_key (fun () -> Tables.Path_table.create 16)

let list_valid_at (query : Query.t) term =
  Option.value
    (Tables.Term_table.find_opt (Query.read_private_state query private_state).valid_values term)
    ~default:[]

let is_known_valid (symbolic_state : State.symbolic_state) ty term =
  List.exists
    (fun (valid_type, condition) ->
      Types.equal valid_type ty
      && (condition = Logic.Boolean true
         || Fact_list.encloses condition ~inner:symbolic_state.condition))
    (list_valid_at symbolic_state.query term)

let is_among (ty : Types.ty) types = List.exists (Types.equal ty) types

let note_valid (symbolic_state : State.symbolic_state) ty term =
  if
    not
      (Logic.mentions symbolic_state.bound term
      || Logic.mentions symbolic_state.bound symbolic_state.condition
      || is_among ty symbolic_state.validating)
  then
    Tables.Term_table.replace
      (Query.read_private_state symbolic_state.query private_state).valid_values term
      ((ty, symbolic_state.condition) :: list_valid_at symbolic_state.query term)

let combine_conditions left right =
  if left == right || left = right then Some left
  else if Fact_list.encloses left ~inner:right then Some right
  else if Fact_list.encloses right ~inner:left then Some left
  else
    let left_parts = Logic.list_conjuncts left and right_parts = Logic.list_conjuncts right in
    if
      List.mem (Logic.Boolean false) right_parts
      || List.exists
           (fun part -> part = Logic.Boolean false || List.mem (Logic.not_ part) right_parts)
           left_parts
    then None
    else Some (Logic.( &&& ) left right)

let list_selected_places noted_places ?innermost_entry selection =
  let shift offset = function
    | One index -> One (Logic.add offset index)
    | Run (start, stop) -> Run (Logic.add offset start, Logic.add offset stop)
  in
  let list_entries node =
    List.filter_map
      (fun (recorded, entry) -> if recorded = node then Some entry else None)
      noted_places
  in
  let rec list_from offset condition = function
    | [] -> Facts.raise_bug "a selection of no range or element"
    | [ innermost ] ->
        List.filter_map
          (fun entry ->
            Option.map
              (fun condition -> { entry with condition; value = shift offset entry.value })
              (combine_conditions condition entry.condition))
          (match innermost_entry with Some entry -> [ entry ] | None -> list_entries innermost)
    | range :: inner ->
        List.concat_map
          (fun entry ->
            match (combine_conditions condition entry.condition, entry.value) with
            | None, _ -> []
            | Some condition, Run (start, _) -> list_from (Logic.add offset start) condition inner
            | Some _, One _ -> Facts.raise_bug "a selection that selects inside an element")
          (list_entries range)
  in
  list_from (Logic.int 0) (Logic.Boolean true) selection

let read_innermost selection =
  match List.rev selection with
  | innermost :: _ -> innermost
  | [] -> Facts.raise_bug "a selection of no range or element"

let mentions_bound_in_place bound = function
  | One index -> Logic.mentions bound index
  | Run (start, stop) -> Logic.mentions bound start || Logic.mentions bound stop

let make_apart left right =
  match (left, right) with
  | One left, One right -> Logic.not_ (Logic.equal left right)
  | One index, Run (start, stop) | Run (start, stop), One index ->
      Logic.(less index start ||| less_equal stop index)
  | Run (start, stop), Run (other_start, other_stop) ->
      Logic.disjunction
        [
          Logic.less_equal stop other_start;
          Logic.less_equal other_stop start;
          Logic.less_equal stop start;
          Logic.less_equal other_stop other_start;
        ]

let note_place (symbolic_state : State.symbolic_state) ~node ~origin value =
  let mentions (first, second) = List.mem node first || List.mem node second in
  if
    symbolic_state.makes_obligations && Facts.is_home symbolic_state
    && (not (mentions_bound_in_place symbolic_state.bound value))
    && (not (Logic.mentions symbolic_state.bound symbolic_state.condition))
    && List.exists mentions symbolic_state.environment.disjoint
  then begin
    let private_state = Query.read_private_state symbolic_state.query private_state in
    let entry = { origin; condition = symbolic_state.condition; value } in
    if not (List.mem (node, entry) private_state.noted_places) then begin
      let existing = private_state.noted_places in
      private_state.noted_places <- (node, entry) :: existing;
      List.iter
        (fun (first, second) ->
          let left_places, right_places =
            if read_innermost first = node then
              ( list_selected_places existing ~innermost_entry:entry first,
                list_selected_places existing second )
            else if read_innermost second = node then
              ( list_selected_places existing first,
                list_selected_places existing ~innermost_entry:entry second )
            else ([], [])
          in
          List.iter
            (fun left ->
              List.iter
                (fun right ->
                  Option.iter
                    (fun condition ->
                      Obligations.oblige ~under:condition symbolic_state
                        (Facts.locate symbolic_state origin)
                        (May_alias
                           {
                             first = Facts.quote symbolic_state.source left.origin;
                             second = Facts.quote symbolic_state.source right.origin;
                           })
                        (make_apart left.value right.value))
                    (combine_conditions left.condition right.condition))
                right_places)
            left_places)
        symbolic_state.environment.disjoint
    end
  end

let read_specification ?holds_when (symbolic_state : State.symbolic_state) (formula : Mir.formula) =
  State.run_as_specification ?holds_when symbolic_state (fun specification ->
      symbolic_state.environment.read_formula specification formula ~arguments:[])

let check_defined (symbolic_state : State.symbolic_state) ~holds_when (formula : Mir.formula) =
  ignore (read_specification ~holds_when symbolic_state formula)

let make_type_state (symbolic_state : State.symbolic_state) source (ty : Types.ty) self =
  let substitution =
    match Encoding.find_visible_type symbolic_state.environment ty with
    | Some (_, substitution) -> substitution
    | None -> Types.no_substitution
  in
  let key = Locals.Core_local Self in
  State.make_clause_state symbolic_state source ~locals:(Locals.singleton key self)
    ~types:(Locals.singleton key ty) ~substitution

let find_type_declaration (environment : State.environment) (ty : Types.ty) =
  let type_declarations = Private_state.read environment.memos type_declarations in
  match ty with
  | Types.Named { path; _ } -> (
      match Tables.Path_table.find_opt type_declarations path with
      | Some declaration -> declaration
      | None ->
          let declaration =
            match environment.lookups.interface.find_interface path with
            | Some (Type_interface _) ->
                Option.map
                  (fun (source, _, _) ->
                    ( source,
                      lazy
                        (Option.map
                           (fun ({ form; _ } : Mir.type_clauses Mir.sourced) -> form)
                           (Mir.read_type_clauses environment.lookups.mir path)) ))
                  (Contracts.find_source environment.lookups path)
            | _ -> None
          in
          Tables.Path_table.replace type_declarations path declaration;
          declaration)
  | _ -> None

let find_type_clauses (environment : State.environment) ty =
  Option.bind (find_type_declaration environment ty) (fun (source, clauses) ->
      Option.map (fun clauses -> (source, clauses)) (Lazy.force clauses))

let list_invariants (clauses : Mir.loop_clause list) =
  List.filter_map
    (function Mir.Invariant { clause; _ } -> Some clause | Decreases _ | Cost _ -> None)
    clauses

let find_invariants (environment : State.environment) (ty : Types.ty) =
  match find_type_clauses environment ty with
  | Some (source, { invariants = _ :: _ as invariants; _ }) ->
      Some (source, List.map (fun (invariant : Mir.requirement) -> invariant.clause) invariants)
  | _ -> None

let list_parts (environment : State.environment) ty =
  Option.value (Encoding.find_constructors environment ty) ~default:[]

type reach = {
  component : int;
  has_invariants : bool;
  has_bounded_scalar : bool;
  needs_predicate : bool;
  reaches_predicate : bool;
}

type components = { reaches : reach Tables.Type_table.t; mutable count : int }

let components =
  Private_state.make_key (fun () -> { reaches = Tables.Type_table.create 16; count = 0 })

let is_unplaced components ty = not (Tables.Type_table.mem components.reaches ty)

let list_part_types (environment : State.environment) ty =
  List.concat_map (fun (_, fields) -> List.map snd fields) (list_parts environment ty)

let add_component (environment : State.environment) components members =
  let is_in_component = is_unplaced components in
  let part_types = List.concat_map (list_part_types environment) members in
  let reached_outside =
    List.filter_map (Tables.Type_table.find_opt components.reaches) part_types
  in
  let is_recursive = List.exists is_in_component part_types in
  let has_invariants =
    List.exists (fun (reached : reach) -> reached.has_invariants) reached_outside
    || List.exists
         (fun member ->
           Option.is_some (Encoding.find_constructors environment member)
           && Option.is_some (find_invariants environment member))
         members
  in
  let has_bounded_scalar =
    List.exists (fun (reached : reach) -> reached.has_bounded_scalar) reached_outside
    || List.exists (fun part -> Option.is_some (Encoding.find_bounds part)) part_types
  in
  let needs_predicate = has_invariants || (is_recursive && has_bounded_scalar) in
  let reach =
    {
      component = components.count;
      has_invariants;
      has_bounded_scalar;
      needs_predicate;
      reaches_predicate =
        needs_predicate
        || List.exists (fun (reached : reach) -> reached.reaches_predicate) reached_outside;
    }
  in
  components.count <- components.count + 1;
  List.iter (fun member -> Tables.Type_table.replace components.reaches member reach) members

let find_reach (environment : State.environment) ty =
  let components = Private_state.read environment.memos components in
  match Tables.Type_table.find_opt components.reaches ty with
  | Some reach -> reach
  | None ->
      List.iter
        (add_component environment components)
        (Strongly_connected.list_components
           (module Tables.Type_key)
           ~list_successors:(fun ty ->
             List.filter (is_unplaced components) (list_part_types environment ty))
           [ ty ]);
      Tables.Type_table.find components.reaches ty

let is_recursive_part (environment : State.environment) ~whole field_type =
  (find_reach environment field_type).component = (find_reach environment whole).component

let has_invariants (environment : State.environment) ty = (find_reach environment ty).has_invariants

let has_bounded_scalar (environment : State.environment) ty =
  (find_reach environment ty).has_bounded_scalar

let needs_predicate (environment : State.environment) ty =
  (find_reach environment ty).needs_predicate

let reaches_predicate (environment : State.environment) ty =
  (find_reach environment ty).reaches_predicate

let read_invariants (symbolic_state : State.symbolic_state) ty term =
  match find_invariants symbolic_state.environment ty with
  | None -> Logic.Boolean true
  | Some (source, written) ->
      let hidden, shown =
        List.partition (Contracts.names_hidden_definition symbolic_state.environment) written
      in
      let inner = make_type_state (State.guard_validating symbolic_state ty) source ty term in
      Logic.conjunction
        ((if hidden = [] then [] else [ Logic.Apply (Logic.Symbol.Hidden_invariants ty, [ term ]) ])
        @ List.map (fun invariant -> snd (read_specification inner invariant)) shown)

let guard_variant ty variant term part =
  match (variant, part) with
  | _, Logic.Boolean true -> part
  | Some _, _ ->
      Logic.( ==> ) (Logic.test_constructor (Encoding.make_constructor_symbol ty variant) term) part
  | None, _ -> part

let map_parts (environment : State.environment) ty term make =
  let is_possible variant =
    Logic.test_constructor (Encoding.make_constructor_symbol ty variant) term <> Logic.Boolean false
  in
  List.concat_map
    (fun (variant, fields) ->
      if not (is_possible variant) then []
      else
        List.map
          (fun (field, field_type) ->
            guard_variant ty variant term
              (make field_type (Encoding.select_field environment ty variant field term)))
          fields)
    (list_parts environment ty)

let rec is_built_in_place ty = function
  | Logic.Apply (Logic.Symbol.Constructor { type_; _ }, _) -> Types.equal type_ ty
  | Logic.Operation (Ite, [ _; chosen; other ]) ->
      is_built_in_place ty chosen || is_built_in_place ty other
  | _ -> false

let rec make_typed_validity ?(includes_part_predicates = false)
    (symbolic_state : State.symbolic_state) ~includes_ranges ty term =
  let make_part_validity = make_typed_validity ~includes_part_predicates in
  let environment = symbolic_state.environment in
  match (Encoding.find_constructors environment ty, term) with
  | None, _ -> if includes_ranges then Encoding.make_in_range ty term else Logic.Boolean true
  | Some _, _ when is_among ty symbolic_state.validating -> Logic.Boolean true
  | Some _, Logic.Operation (Ite, [ condition; chosen; other ]) when is_built_in_place ty term -> (
      match
        ( make_part_validity symbolic_state ~includes_ranges ty chosen,
          make_part_validity symbolic_state ~includes_ranges ty other )
      with
      | Logic.Boolean true, Logic.Boolean true -> Logic.Boolean true
      | valid_chosen, valid_other -> Logic.ite condition valid_chosen valid_other)
  | Some _, Logic.Apply (Logic.Symbol.Constructor _, _)
    when is_built_in_place ty term && has_predicate symbolic_state ty -> (
      match read_invariants symbolic_state ty term with
      | invariants when Query.mentions_hidden_field symbolic_state.query invariants ->
          Logic.Apply (Logic.Symbol.Valid ty, [ term ])
      | invariants ->
          Logic.( &&& ) invariants
            (Logic.conjunction
               (map_parts environment ty term (make_part_validity symbolic_state ~includes_ranges)))
      )
  | Some _, _ when has_predicate symbolic_state ty -> Logic.Apply (Logic.Symbol.Valid ty, [ term ])
  | Some _, _
    when (includes_ranges && has_bounded_scalar environment ty)
         || (includes_part_predicates && reaches_predicate environment ty) ->
      Logic.conjunction
        (map_parts environment ty term
           (make_part_validity (State.guard_validating symbolic_state ty) ~includes_ranges))
  | Some _, _ -> Logic.Boolean true

and has_predicate (symbolic_state : State.symbolic_state) ty =
  let predicates = (Query.read_private_state symbolic_state.query private_state).has_predicate in
  match Tables.Type_table.find_opt predicates ty with
  | Some has -> has
  | None ->
      let has = needs_predicate symbolic_state.environment ty in
      Tables.Type_table.replace predicates ty has;
      if has then state_predicate symbolic_state ty;
      has

and state_predicate (symbolic_state : State.symbolic_state) ty =
  let query = symbolic_state.query and environment = symbolic_state.environment in
  let symbol = Query.make_fresh_name query "valid" in
  let value = Logic.Symbol symbol in
  let sort = Encoding.sort_of ty in
  let holds term = Logic.Apply (Logic.Symbol.Valid ty, [ term ]) in
  let outside =
    State.guard_validating (State.enter_top_level ~bound:[ symbol ] symbolic_state) ty
  in
  let is_recursive_predicate field_type =
    is_recursive_part environment ~whole:ty field_type && has_predicate outside field_type
  in
  let mark = Query.mark query in
  let invariants, facts =
    Facts.run_in_axiom_scope symbolic_state [ symbol ] (fun scope ->
        match read_invariants (State.guard_validating scope ty) ty value with
        | invariants
          when (not (Query.mentions_fresh_since query mark invariants))
               && not (Query.mentions_hidden_field query invariants) ->
            Some invariants
        | _ -> None)
  in
  let facts = List.filter (fun fact -> not (Query.mentions_fresh_since query mark fact)) facts in
  (match Logic.nest_under_conditions (Option.to_list invariants @ facts) with
  | Logic.Boolean true -> ()
  | consequences ->
      Query.add_theorem query ~because:Lemma
        (Logic.forall
           ~trigger:[ holds value ]
           ([ (symbol, sort) ], Logic.( ==> ) (holds value) consequences)));
  List.iter
    (fun (variant, fields) ->
      List.iter
        (fun (field, field_type) ->
          let selection = Encoding.select_field environment ty variant field value in
          let state_selected valid ~trigger =
            Query.add_theorem query ~because:Lemma
              (Logic.forall ~trigger
                 ( [ (symbol, sort) ],
                   Logic.( ==> ) (holds value) (guard_variant ty variant value valid) ))
          in
          if is_recursive_predicate field_type then
            let valid = Logic.Apply (Logic.Symbol.Valid field_type, [ selection ]) in
            state_selected valid ~trigger:[ valid ]
          else
            match make_typed_validity outside ~includes_ranges:false field_type selection with
            | Logic.Boolean true -> ()
            | valid -> state_selected valid ~trigger:[ holds value; selection ])
        fields;
      let parts =
        List.mapi
          (fun index (_, field_type) ->
            ( Logic.Symbol.Variable
                { label = "part"; numbers = [ Query.take_fresh_number query; index ] },
              Encoding.sort_of field_type ))
          fields
      in
      let constructed =
        Logic.Apply
          ( Encoding.make_constructor_symbol ty variant,
            List.map (fun (name, _) -> Logic.Symbol name) parts )
      in
      let list_part_validity ~includes_ranges =
        List.map2
          (fun (_, field_type) (name, _) ->
            if is_recursive_predicate field_type then
              Logic.Apply (Logic.Symbol.Valid field_type, [ Logic.Symbol name ])
            else make_typed_validity outside ~includes_ranges field_type (Logic.Symbol name))
          fields parts
      in
      let has_recursive_predicate =
        List.exists (fun (_, field_type) -> is_recursive_predicate field_type) fields
      in
      let stated =
        match invariants with
        | Some invariants ->
            (if has_recursive_predicate then Logic.( ==> ) else Logic.equal)
              (holds constructed)
              (Logic.conjunction
                 (Logic.substitute [ (symbol, constructed) ] invariants
                 :: list_part_validity ~includes_ranges:true))
        | None ->
            Logic.( ==> ) (holds constructed)
              (Logic.conjunction (list_part_validity ~includes_ranges:false))
      in
      if stated <> Logic.Boolean true then
        Query.add_theorem query ~because:Lemma
          (match parts with
          | [] -> stated
          | _ -> Logic.forall ~trigger:[ holds constructed ] (parts, stated)))
    (list_parts environment ty)

let rec make_checked_validity (symbolic_state : State.symbolic_state) ~deep ty term =
  match (Encoding.find_constructors symbolic_state.environment ty, term) with
  | None, _ -> Logic.Boolean true
  | Some _, _ when is_among ty symbolic_state.validating -> Logic.Boolean true
  | Some _, Logic.Operation (Ite, [ condition; chosen; other ]) ->
      Logic.ite condition
        (make_checked_validity symbolic_state ~deep ty chosen)
        (make_checked_validity symbolic_state ~deep ty other)
  | Some _, _ ->
      let invariants = read_invariants symbolic_state ty term in
      let check_part field_type part =
        if not (has_invariants symbolic_state.environment field_type) then Logic.Boolean true
        else if is_built_in_place field_type part then
          make_checked_validity symbolic_state ~deep field_type part
        else make_typed_validity symbolic_state ~includes_ranges:false field_type part
      in
      Logic.( &&& ) invariants
        (if deep then Logic.conjunction (map_parts symbolic_state.environment ty term check_part)
         else Logic.Boolean true)

let make_validity (symbolic_state : State.symbolic_state) ~assuming ?(deep = true)
    ?(includes_ranges = false) ?includes_part_predicates ty term =
  if assuming then
    make_typed_validity ?includes_part_predicates symbolic_state ~includes_ranges ty term
  else make_checked_validity symbolic_state ~deep ty term

let assume_valid ?includes_part_predicates (symbolic_state : State.symbolic_state) ty term =
  Facts.assume symbolic_state
    (make_validity symbolic_state ~assuming:true ?includes_part_predicates ty term);
  note_valid symbolic_state ty term

let assume_valid_part (symbolic_state : State.symbolic_state) ~whole_type ~variant ~whole part_type
    part =
  let environment = symbolic_state.environment in
  let is_variant_tested () =
    match variant with
    | None -> true
    | Some name -> (
        match Encoding.test_variant environment symbolic_state.query whole_type name whole with
        | Logic.Boolean holds -> holds
        | test -> List.mem test (Logic.list_conjuncts symbolic_state.condition))
  in
  if
    has_invariants environment part_type
    && is_known_valid symbolic_state whole_type whole
    && is_variant_tested ()
  then assume_valid symbolic_state part_type part

let assume_parts_valid (symbolic_state : State.symbolic_state) ty term =
  Facts.assume symbolic_state
    (Logic.conjunction
       (map_parts symbolic_state.environment ty term (fun field_type part ->
            make_typed_validity symbolic_state ~includes_ranges:false field_type part)))

let check_valid (symbolic_state : State.symbolic_state) location ty term ~deep ~moment =
  if symbolic_state.makes_obligations && not (is_known_valid symbolic_state ty term) then begin
    (match make_validity symbolic_state ~assuming:false ~deep ty term with
    | Logic.Boolean true -> ()
    | valid ->
        Obligations.oblige symbolic_state location (Invariant_may_fail { type_ = ty; moment }) valid);
    if deep then begin
      Facts.assume symbolic_state
        (make_typed_validity symbolic_state ~includes_ranges:false ty term);
      note_valid symbolic_state ty term
    end
  end
