type element_write = {
  term : Logic.term;
  bounds_checks : Vc.check list;
  frame_assumptions : Logic.term list;
  commit_assumptions : Logic.term list;
  invariant_checks : Vc.check list;
}

let make_length (element : Types.ty) seq =
  Logic.Apply (Encoding.make_sequence_length_symbol element, [ seq ])

let make_at (element : Types.ty) seq index =
  Logic.Apply (Encoding.make_sequence_at_symbol element, [ seq; index ])

let make_range (element : Types.ty) seq start stop =
  Logic.Apply (Logic.Symbol.Sequence_range (Types.erase_views element), [ seq; start; stop ])

let make_method_sym method_ type_arguments =
  Logic.Symbol.Function { callee = Well_known.make_method_path method_; type_arguments }

let make_each_sum (symbols : Symbols.t) element relation =
  let element = Types.erase_views element in
  let measure_var = Symbols.fresh_name symbols "measure" in
  let measure = Logic.Symbol measure_var in
  let sum_sym = make_method_sym Sequence_sum [ Types.Type element ] in
  let apply_sym = Logic.Symbol.Apply [ Encoding.sort_of element; Logic.Int ] in
  Logic.forall
    ( [ (measure_var, Logic.Function_sort 1) ],
      relation
        (fun sequence -> Logic.Apply (sum_sym, [ sequence; measure ]))
        (fun value -> Logic.Apply (apply_sym, [ measure; value ])) )

let make_storage_type element =
  Types.Named
    { path = Well_known.make_builtin_type_path Storage; arguments = [ Types.Type element ] }

let model_of (env : Env.t) (ty : Types.ty) term =
  let ty = Types.erase_views ty in
  let storage_or_trait_model element =
    if Option.is_some (Encoding.find_constructors env ty) then
      let storage_ty = make_storage_type element in
      let storage = Encoding.select_field env ty None "storage" term in
      Some (element, Logic.Apply (Logic.Symbol.Model storage_ty, [ storage ]))
    else
      Option.map
        (fun (sym, _, _) -> (element, Logic.Apply (sym, [ term ])))
        (Sequence_theory.find_model_symbol env ty ~model:(Encoding.make_sequence_type element))
  in
  match
    ( Encoding.find_sequence_type_element ty,
      Encoding.find_array_shape ty,
      Encoding.find_storage_element ty,
      ty )
  with
  | Some element, _, _, _ -> Some (element, term)
  | None, Some (element, _), _, _ | None, None, Some element, _ ->
      Some (element, Logic.Apply (Logic.Symbol.Model ty, [ term ]))
  | None, None, None, Types.Named { path; arguments = [ Types.Type element ] }
    when Well_known.is List path ->
      storage_or_trait_model element
  | None, None, None, Types.Named { path; arguments = [] } when Well_known.is String path ->
      storage_or_trait_model (Types.make_builtin UInt8)
  | _ -> None

let preserve_capacity_or_slack (env : Env.t) seq_ty ~before ~after =
  if Option.is_some (Encoding.find_storage_element seq_ty) then
    Logic.equal
      (Logic.Apply (Logic.Symbol.Capacity seq_ty, [ after ]))
      (Logic.Apply (Logic.Symbol.Capacity seq_ty, [ before ]))
  else
    match Encoding.find_constructors env seq_ty with
    | Some [ (None, [ (field, storage_ty) ]) ]
      when Option.is_some (Encoding.find_storage_element storage_ty) ->
        let select term = Encoding.select_field env seq_ty None field term in
        Logic.equal
          (Logic.Apply (Logic.Symbol.Capacity storage_ty, [ select after ]))
          (Logic.Apply (Logic.Symbol.Capacity storage_ty, [ select before ]))
    | _ ->
        Logic.equal
          (Logic.Apply (Logic.Symbol.Slack seq_ty, [ after ]))
          (Logic.Apply (Logic.Symbol.Slack seq_ty, [ before ]))

let make_updated_sequence env symbols label seq_ty =
  let updated_term = Symbols.fresh symbols label (Encoding.sort_of seq_ty) in
  match model_of env seq_ty updated_term with
  | Some (_, model) -> (updated_term, model)
  | None -> Env.raise_bug "updated sequence has no model"

let check_value_invariant env location moment ty value =
  if Contracts.has_invariants env ty then
    match Validity_theory.make_valid_term env ty value with
    | Logic.Boolean true -> []
    | goal -> [ Vc.make_check location (Invariant_may_fail { type_ = ty; moment }) goal ]
  else []

let is_whole_range start_term stop_term_opt =
  match (start_term, stop_term_opt) with
  | Logic.Integer start, None -> Z.equal start Z.zero
  | _ -> false

let make_range_check location source origin len start_term stop_term_opt =
  let is_whole = is_whole_range start_term stop_term_opt in
  let stop_term = Option.value stop_term_opt ~default:len in
  let checks =
    if is_whole then []
    else
      let in_bounds =
        Logic.(
          less_equal (int 0) start_term
          &&& less_equal start_term stop_term &&& less_equal stop_term len)
      in
      [ Vc.make_check location (Out_of_bounds { at = Env.quote source origin }) in_bounds ]
  in
  (is_whole, stop_term, checks)

let read_element_checked (env : Env.t) ~source ~origin ~is_ghost ~assume_valid ~make_check seq_ty
    seq_term index_term : Vc.evaluated =
  let location = Env.locate env source origin in
  match model_of env seq_ty seq_term with
  | None -> Env.raise_unsupported location (Elements_of seq_ty)
  | Some (element, model) ->
      let len = make_length element model in
      let in_bounds = Logic.(less_equal (int 0) index_term &&& less index_term len) in
      let checks = if is_ghost then [] else [ make_check location in_bounds ] in
      let elem = make_at element model index_term in
      let range_assumptions =
        match Encoding.make_in_range element elem with
        | Logic.Boolean true -> []
        | range -> [ range ]
      and valid_assumptions =
        if not assume_valid then []
        else
          match Validity_theory.make_valid_term env element elem with
          | Logic.Boolean true -> []
          | valid -> [ Logic.( ==> ) in_bounds valid ]
      in
      let assumptions = range_assumptions @ valid_assumptions in
      Vc.make_evaluated ~assumptions ~checks ~notes:[ Register_sequence_elements element ] elem

let read_element (env : Env.t) ~source ~origin ~is_ghost ?(assume_valid = not is_ghost) seq_ty
    seq_term index_term : Vc.evaluated =
  read_element_checked env ~source ~origin ~is_ghost ~assume_valid
    ~make_check:(fun location in_bounds ->
      Vc.make_check location (Out_of_bounds { at = Env.quote source origin }) in_bounds)
    seq_ty seq_term index_term

let read_storage_element (env : Env.t) ~source ~origin ~is_ghost seq_ty seq_term index_term :
    Vc.evaluated =
  read_element_checked env ~source ~origin ~is_ghost ~assume_valid:(not is_ghost)
    ~make_check:(fun location in_bounds ->
      Vc.make_check location
        (Intrinsic_requirement { at = Env.quote source origin; requirement = Element_at_index })
        in_bounds)
    seq_ty seq_term index_term

let write_element (env : Env.t) (symbols : Symbols.t) ~source ~origin seq_ty seq_term index_term
    new_value =
  let location = Env.locate env source origin in
  let seq_ty = Types.erase_views seq_ty in
  match model_of env seq_ty seq_term with
  | None -> Env.raise_unsupported location (Elements_of seq_ty)
  | Some (element, old_model) ->
      let len = make_length element old_model in
      let bounds_check =
        Vc.make_check location
          (Out_of_bounds { at = Env.quote source origin })
          Logic.(less_equal (int 0) index_term &&& less index_term len)
      in
      let updated_term, new_model = make_updated_sequence env symbols "updated" seq_ty in
      let other_var = Symbols.make_variable "seq.other" in
      let other = Logic.Symbol other_var in
      let frame_assumptions =
        [
          Logic.equal (make_length element new_model) len;
          Logic.forall
            ~trigger:[ make_at element new_model other ]
            ( [ (other_var, Logic.Int) ],
              Logic.(
                less_equal (int 0) other
                &&& less other len
                &&& not_ (equal other index_term)
                ==> equal (make_at element new_model other) (make_at element old_model other)) );
          preserve_capacity_or_slack env seq_ty ~before:seq_term ~after:updated_term;
        ]
      in
      let commit_assumptions =
        [
          Logic.equal (make_at element new_model index_term) new_value;
          make_each_sum symbols element (fun sum measure ->
              Logic.equal
                (Logic.add (sum new_model) (measure (make_at element old_model index_term)))
                (Logic.add (sum old_model) (measure new_value)));
          Validity_theory.make_valid_term env seq_ty updated_term;
        ]
      in
      {
        term = updated_term;
        bounds_checks = [ bounds_check ];
        frame_assumptions;
        commit_assumptions;
        invariant_checks = check_value_invariant env location Element_changed element new_value;
      }

let read_range (env : Env.t) (symbols : Symbols.t) ~source ~origin ~is_ghost seq_ty seq_term
    start_term stop_term_opt : Vc.evaluated =
  let location = Env.locate env source origin in
  let seq_ty = Types.erase_views seq_ty in
  match model_of env seq_ty seq_term with
  | None -> Env.raise_unsupported location (Elements_of seq_ty)
  | Some (element, model) ->
      let len = make_length element model in
      let is_whole, stop_term, bounds_checks =
        make_range_check location source origin len start_term stop_term_opt
      in
      let checks = if is_ghost then [] else bounds_checks in
      let len_nonneg =
        if Option.is_none stop_term_opt then [ Logic.less_equal (Logic.int 0) len ] else []
      in
      let sliced_model =
        if is_whole then model else make_range element model start_term stop_term
      in
      if Encoding.find_sequence_type_element seq_ty <> None then
        Vc.make_evaluated ~assumptions:len_nonneg ~checks sliced_model
      else
        let result_ty =
          if Types.is_well_known String seq_ty then seq_ty
          else Types.make_named (Well_known.make_path List) [ element ]
        in
        let symbol = Logic.Symbol.Range_of seq_ty in
        Symbols.declare symbols
          (Logic.Function
             (symbol, [ Encoding.sort_of seq_ty; Logic.Int; Logic.Int ], Encoding.sort_of result_ty));
        let result = Logic.Apply (symbol, [ seq_term; start_term; stop_term ]) in
        let result_valid = Validity_theory.make_valid_term env result_ty result in
        let assumptions =
          len_nonneg
          @
          match model_of env result_ty result with
          | Some (_, model) -> [ result_valid; Logic.equal model sliced_model ]
          | None -> [ result_valid ]
        in
        Vc.make_evaluated ~assumptions ~checks result

let write_range (env : Env.t) (symbols : Symbols.t) ~source ~origin seq_ty seq_term start_term
    stop_term_opt new_slice : Vc.evaluated =
  let location = Env.locate env source origin in
  let seq_ty = Types.erase_views seq_ty in
  match model_of env seq_ty seq_term with
  | None -> Env.raise_unsupported location (Elements_of seq_ty)
  | Some (element, old_model) ->
      let len = make_length element old_model in
      let _is_whole, stop_term, bounds_checks =
        make_range_check location source origin len start_term stop_term_opt
      in
      let updated_term, new_model = make_updated_sequence env symbols "updated_range" seq_ty in
      let slice_ty =
        if Types.is_well_known String seq_ty || Encoding.find_sequence_type_element seq_ty <> None
        then seq_ty
        else Types.make_named (Well_known.make_path List) [ element ]
      in
      let other_var = Symbols.make_variable "range.other" in
      let other = Logic.Symbol other_var in
      let outside_preserved =
        Logic.forall
          ~trigger:[ make_at element new_model other ]
          ( [ (other_var, Logic.Int) ],
            Logic.(
              less_equal (int 0) other
              &&& less other len
              &&& (less other start_term ||| less_equal stop_term other)
              ==> equal (make_at element new_model other) (make_at element old_model other)) )
      in
      let inside_updated =
        match model_of env slice_ty new_slice with
        | Some (_, slice_model) ->
            let inside_var = Symbols.make_variable "range.inside" in
            let inside = Logic.Symbol inside_var in
            let replaced_range = make_range element old_model start_term stop_term in
            [
              Logic.equal (make_range element new_model start_term stop_term) slice_model;
              make_each_sum symbols element (fun sum _ ->
                  Logic.equal
                    (Logic.add (sum new_model) (sum replaced_range))
                    (Logic.add (sum old_model) (sum slice_model)));
              Logic.forall
                ~trigger:[ make_at element new_model inside ]
                ( [ (inside_var, Logic.Int) ],
                  Logic.(
                    less_equal start_term inside &&& less inside stop_term
                    ==> equal
                          (make_at element new_model inside)
                          (make_at element slice_model (subtract inside start_term))) );
            ]
        | None -> []
      in
      let assumptions =
        [
          Validity_theory.make_valid_term env seq_ty updated_term;
          Logic.equal (make_length element new_model) len;
          outside_preserved;
          preserve_capacity_or_slack env seq_ty ~before:seq_term ~after:updated_term;
        ]
        @ inside_updated
      in
      Vc.make_evaluated ~assumptions ~checks:bounds_checks updated_term

let make_empty_sum_axiom symbols element empty =
  make_each_sum symbols element (fun sum _ -> Logic.equal (sum empty) (Logic.int 0))

let make_append_axioms symbols element before_seq after_seq appended =
  let len_before = make_length element before_seq in
  let index_var = Symbols.make_variable "seq.prefix" in
  let index = Logic.Symbol index_var in
  [
    Logic.equal (make_length element after_seq) (Logic.add len_before (Logic.int 1));
    Logic.equal (make_at element after_seq len_before) appended;
    Logic.forall
      ~trigger:[ make_at element after_seq index ]
      ( [ (index_var, Logic.Int) ],
        Logic.(
          less_equal (int 0) index
          &&& less index len_before
          ==> equal (make_at element after_seq index) (make_at element before_seq index)) );
    make_each_sum symbols element (fun sum measure ->
        Logic.equal (sum after_seq) (Logic.add (sum before_seq) (measure appended)));
  ]

let sequence_element_facts ?count element model element_terms =
  let len = Option.value count ~default:(List.length element_terms) in
  Logic.equal (make_length element model) (Logic.int len)
  :: List.mapi
       (fun index elem -> Logic.equal (make_at element model (Logic.int index)) elem)
       element_terms

let build_array (env : Env.t) (symbols : Symbols.t) array_ty element_terms =
  let array_ty = Types.erase_views array_ty in
  let term = Symbols.fresh symbols "array" (Encoding.sort_of array_ty) in
  let valid = Validity_theory.make_valid_term env array_ty term in
  let extra =
    match
      (Encoding.find_sequence_type_element array_ty, Encoding.find_array_shape array_ty, array_ty)
    with
    | Some element, _, _ -> sequence_element_facts element term element_terms
    | None, Some (element, _), _ ->
        let direct_model = Logic.Apply (Logic.Symbol.Model array_ty, [ term ]) in
        let trait_link =
          match
            Sequence_theory.find_model_function env symbols array_ty
              ~model:(Encoding.make_sequence_type element)
          with
          | Some model_fn -> [ Logic.equal (model_fn term) direct_model ]
          | None -> []
        in
        sequence_element_facts element direct_model element_terms @ trait_link
    | None, None, Types.Named { path; arguments = [ Types.Type element ] }
      when Well_known.is Finite_set path ->
        let elem_sort = Encoding.sort_of element and set_sort = Encoding.sort_of array_ty in
        let contains_sym = make_method_sym Finite_set_contains [ Types.Type element ]
        and size_sym = make_method_sym Finite_set_size [ Types.Type element ] in
        Symbols.declare symbols (Logic.Function (contains_sym, [ set_sort; elem_sort ], Logic.Bool));
        Symbols.declare symbols (Logic.Function (size_sym, [ set_sort ], Logic.Int));
        let member_var = Symbols.make_variable "set.member" in
        let member = Logic.Symbol member_var in
        let contains value = Logic.Apply (contains_sym, [ term; value ]) in
        let only_members =
          Logic.forall
            ( [ (member_var, elem_sort) ],
              Logic.( ==> ) (contains member)
                (Logic.disjunction (List.map (Logic.equal member) element_terms)) )
        in
        Logic.less_equal (Logic.Apply (size_sym, [ term ])) (Logic.int (List.length element_terms))
        :: only_members :: List.map contains element_terms
    | _ -> []
  in
  (term, valid :: extra)

let literal_bytes_limit = 256

let rec eval_literal (env : Env.t) (symbols : Symbols.t) (literal : Language.Literal.t)
    (ty : Types.ty) =
  let ty = Types.erase_views ty in
  let term = Logic.Symbol (Logic.Symbol.Literal { type_ = ty; value = literal }) in
  let valid = Validity_theory.make_valid_term env ty term in
  let element, count, elem_terms, nested_assumes =
    match (literal, ty) with
    | Language.Literal.Text text, _ ->
        let byte_count = String.length text in
        let bytes =
          if byte_count <= literal_bytes_limit then
            List.init byte_count (fun index -> Logic.int (Char.code text.[index]))
          else []
        in
        (Some (Types.make_builtin UInt8), byte_count, bytes, [])
    | Language.Literal.Elements items, Types.Named { arguments = Types.Type element :: _; _ } ->
        let evaluated = List.map (fun item -> eval_literal env symbols item element) items in
        (Some element, List.length items, List.map fst evaluated, List.concat_map snd evaluated)
    | Language.Literal.Elements _, _ -> (None, 0, [], [])
  in
  let assumes =
    match element with
    | None -> []
    | Some elem ->
        let facts_for model = sequence_element_facts ~count elem model elem_terms in
        let trait_model =
          Option.map
            (fun model_fn -> model_fn term)
            (Sequence_theory.find_model_function env symbols ty
               ~model:(Encoding.make_sequence_type elem))
        and direct_model = Option.map snd (model_of env ty term) in
        let model_facts =
          match (direct_model, trait_model) with
          | Some direct, Some trait when direct <> trait ->
              Logic.equal trait direct :: facts_for direct
          | Some direct, _ -> facts_for direct
          | None, Some trait -> facts_for trait
          | None, None -> []
        in
        let wrapper_facts =
          match Encoding.find_constructors env ty with
          | Some [ (None, [ (field, field_type) ]) ] -> (
              let part = Encoding.select_field env ty None field term in
              match Encoding.find_storage_element field_type with
              | Some stored when Types.equal stored elem ->
                  if Option.is_some direct_model then []
                  else facts_for (Logic.Apply (Logic.Symbol.Model field_type, [ part ]))
              | Some _ -> []
              | None ->
                  let inner_term, inner_assumes = eval_literal env symbols literal field_type in
                  Logic.equal part inner_term :: inner_assumes)
          | _ -> []
        in
        nested_assumes @ model_facts @ wrapper_facts
  in
  (term, valid :: assumes)

let eval_map (env : Env.t) (symbols : Symbols.t) ~source ~origin map_ty entries : Vc.evaluated =
  let map_ty = Types.erase_views map_ty in
  match map_ty with
  | Types.Named { arguments = [ Types.Type key_ty; Types.Type value_ty ]; _ } ->
      let key_sort = Encoding.sort_of key_ty
      and value_sort = Encoding.sort_of value_ty
      and map_sort = Encoding.sort_of map_ty
      and type_args = [ Types.Type key_ty; Types.Type value_ty ] in
      let size_sym = make_method_sym Finite_map_size type_args
      and contains_sym = make_method_sym Finite_map_contains_key type_args
      and get_sym = make_method_sym Finite_map_get type_args in
      Symbols.declare symbols (Logic.Function (size_sym, [ map_sort ], Logic.Int));
      Symbols.declare symbols (Logic.Function (contains_sym, [ map_sort; key_sort ], Logic.Bool));
      Symbols.declare symbols (Logic.Function (get_sym, [ map_sort; key_sort ], value_sort));
      let map_term = Symbols.fresh symbols "map" map_sort in
      let rec build_dup_checks acc = function
        | [] -> List.rev acc
        | (key, _, key_origin) :: rest ->
            let checks =
              List.map
                (fun (earlier_key, _, _) ->
                  Vc.make_check
                    (Env.locate env source key_origin)
                    (Duplicate_key { key = Some (Env.quote source key_origin) })
                    (Logic.not_ (Validity_theory.make_equality env symbols key_ty key earlier_key)))
                rest
            in
            build_dup_checks (checks @ acc) rest
      in
      let entry_facts =
        List.concat_map
          (fun (key, value, _) ->
            [
              Logic.Apply (contains_sym, [ map_term; key ]);
              Logic.equal (Logic.Apply (get_sym, [ map_term; key ])) value;
            ])
          entries
      in
      let key_var = Symbols.make_variable "map.key" in
      let key_term = Logic.Symbol key_var in
      let contains_iff =
        let matches =
          Logic.disjunction
            (List.map
               (fun (key, _, _) -> Validity_theory.make_equality env symbols key_ty key_term key)
               entries)
        in
        Logic.forall
          ~trigger:[ Logic.Apply (contains_sym, [ map_term; key_term ]) ]
          ( [ (key_var, key_sort) ],
            Logic.equal (Logic.Apply (contains_sym, [ map_term; key_term ])) matches )
      in
      let size_fact =
        Logic.equal (Logic.Apply (size_sym, [ map_term ])) (Logic.int (List.length entries))
      in
      Vc.make_evaluated
        ~assumptions:(size_fact :: contains_iff :: entry_facts)
        ~checks:(build_dup_checks [] entries) map_term
  | _ -> Env.raise_unsupported (Env.locate env source origin) (Literal_of map_ty)
