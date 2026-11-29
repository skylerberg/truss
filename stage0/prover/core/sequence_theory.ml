let axioms_for_sequence (env : Env.t) ~include_ranges (element : Types.ty) : Logic.term list =
  let element = Types.erase_views element in
  let seq_sort = Encoding.sort_of (Encoding.make_sequence_type element) in
  let seq_var = Symbols.make_variable "seq.value" in
  let index_var = Symbols.make_variable "seq.index" in
  let start_var = Symbols.make_variable "seq.start" in
  let stop_var = Symbols.make_variable "seq.stop" in
  let seq = Logic.Symbol seq_var in
  let index = Logic.Symbol index_var in
  let start = Logic.Symbol start_var in
  let stop = Logic.Symbol stop_var in
  let len_sym = Encoding.make_sequence_length_symbol element in
  let at_sym = Encoding.make_sequence_at_symbol element in
  let length value = Logic.Apply (len_sym, [ value ]) in
  let at value offset = Logic.Apply (at_sym, [ value; offset ]) in
  let seq_at = at seq index in
  let seq_len = length seq in
  let element_axioms =
    if Contracts.has_invariants env element then
      match Validity_theory.make_valid_term env element seq_at with
      | Logic.Boolean true -> []
      | valid ->
          [
            Logic.forall ~trigger:[ seq_at ]
              ( [ (seq_var, seq_sort); (index_var, Logic.Int) ],
                Logic.(less_equal (int 0) index &&& less index seq_len ==> valid) );
          ]
    else if not include_ranges then []
    else
      match Encoding.make_in_range element seq_at with
      | Logic.Boolean true -> []
      | range ->
          [
            Logic.forall ~trigger:[ seq_at ] ([ (seq_var, seq_sort); (index_var, Logic.Int) ], range);
          ]
  in
  let sliced = Logic.Apply (Logic.Symbol.Sequence_range element, [ seq; start; stop ]) in
  let valid_slice =
    Logic.(less_equal (int 0) start &&& less_equal start stop &&& less_equal stop seq_len)
  in
  let slice_binders = [ (seq_var, seq_sort); (start_var, Logic.Int); (stop_var, Logic.Int) ] in
  let indexed_binders = slice_binders @ [ (index_var, Logic.Int) ] in
  [
    Logic.forall ~trigger:[ seq_len ]
      ([ (seq_var, seq_sort) ], Logic.less_equal (Logic.int 0) seq_len);
  ]
  @ element_axioms
  @ [
      Logic.forall ~trigger:[ sliced ]
        (slice_binders, Logic.(valid_slice ==> equal (length sliced) (subtract stop start)));
      Logic.forall ~trigger:[ sliced ]
        (slice_binders, Logic.(equal start (int 0) &&& equal stop seq_len ==> equal sliced seq));
      Logic.forall
        ~trigger:[ at sliced index ]
        ( indexed_binders,
          Logic.(
            valid_slice
            &&& less_equal (int 0) index
            &&& less index (subtract stop start)
            ==> equal (at sliced index) (at seq (add start index))) );
      Logic.forall ~trigger:[ sliced; seq_at ]
        ( indexed_binders,
          Logic.(
            valid_slice &&& less_equal start index &&& less index stop
            ==> equal seq_at (at sliced (subtract index start))) );
    ]

let axioms_for_element_field (env : Env.t) (type_ : Types.ty) ~variant ~field : Logic.term list =
  let element = Types.erase_views type_ in
  match Encoding.find_field_type env element variant field with
  | None -> []
  | Some field_type -> (
      let seq_var = Symbols.make_variable "seq.value" in
      let index_var = Symbols.make_variable "seq.index" in
      let seq_sort = Encoding.sort_of (Encoding.make_sequence_type element) in
      let element_term =
        Logic.Apply
          ( Encoding.make_sequence_at_symbol element,
            [ Logic.Symbol seq_var; Logic.Symbol index_var ] )
      in
      let selected = Encoding.select_field env element variant field element_term in
      match Encoding.make_in_range field_type selected with
      | Logic.Boolean true -> []
      | range ->
          let body =
            match variant with
            | None -> range
            | Some _ ->
                Logic.(
                  Is (Encoding.make_constructor_symbol element variant, element_term) ==> range)
          in
          [
            Logic.forall ~trigger:[ selected ]
              ([ (seq_var, seq_sort); (index_var, Logic.Int) ], body);
          ])

let make_length_in_range value =
  Logic.(less_equal (int 0) value &&& Encoding.make_in_range (Types.make_builtin Int64) value)

let axioms_for_model (_env : Env.t) (ty : Types.ty) : Types.ty option * Logic.term list =
  let ty = Types.erase_views ty in
  let value_var = Symbols.make_variable "model.value" in
  let value = Logic.Symbol value_var in
  let binder = [ (value_var, Encoding.sort_of ty) ] in
  let model = Logic.Apply (Logic.Symbol.Model ty, [ value ]) in
  match Encoding.find_array_shape ty with
  | Some (element, count_opt) ->
      let length = Logic.Apply (Encoding.make_sequence_length_symbol element, [ model ]) in
      let range_axiom = Logic.forall ~trigger:[ model ] (binder, make_length_in_range length) in
      let count_axioms =
        Option.fold ~none:[]
          ~some:(fun count ->
            [ Logic.forall ~trigger:[ model ] (binder, Logic.equal length count) ])
          count_opt
      in
      (Some element, count_axioms @ [ range_axiom ])
  | None -> (
      match Encoding.find_storage_element ty with
      | Some element ->
          let length = Logic.Apply (Encoding.make_sequence_length_symbol element, [ model ]) in
          let capacity = Logic.Apply (Logic.Symbol.Capacity ty, [ value ]) in
          ( Some element,
            [
              Logic.forall ~trigger:[ model ]
                ( binder,
                  Logic.(
                    make_length_in_range length &&& less_equal length capacity
                    &&& make_length_in_range capacity) );
              Logic.forall ~trigger:[ capacity ]
                (binder, Logic.(make_length_in_range capacity &&& less_equal length capacity));
            ] )
      | None ->
          if Types.is_well_known String ty then (Some (Types.make_builtin UInt8), []) else (None, [])
      )

let make_extensionality (symbols : Symbols.t) (element : Types.ty) left right =
  let len_sym = Encoding.make_sequence_length_symbol element in
  let at_sym = Encoding.make_sequence_at_symbol element in
  let witness = Symbols.fresh symbols "seq.diff" Logic.Int in
  let left_len = Logic.Apply (len_sym, [ left ]) in
  Logic.(
    equal left_len (Apply (len_sym, [ right ]))
    &&& (less_equal (int 0) witness
        &&& less witness left_len
        ==> equal (Apply (at_sym, [ left; witness ])) (Apply (at_sym, [ right; witness ])))
    ==> equal left right)

let model_trait : Types.trait_reference =
  { trait = Well_known.make_path Model; trait_arguments = []; associated = [] }

let find_model_symbol (env : Env.t) (ty : Types.ty) ~(model : Types.ty) =
  let ty = Types.erase_views ty in
  let model = Types.erase_views model in
  let normalized =
    Types.erase_views
      (Interface.Impls.normalize env.lookups.interface ~list_bounds:Interface.Impls.list_no_bounds
         (Projection
            { base = ty; trait = model_trait; name = Well_known.show_associated Model_value }))
  in
  if not (Types.equal normalized model) then None
  else
    Option.map
      (fun (impl, _) ->
        let symbol =
          Logic.Symbol.Function
            {
              callee = Well_known.make_impl_method_path Model_model ~impl;
              type_arguments = Encoding.list_method_type_arguments model_trait ~self_type:ty [];
            }
        in
        (symbol, Encoding.sort_of ty, Encoding.sort_of model))
      (Encoding.find_impl env model_trait ty)

let find_model_function (env : Env.t) (symbols : Symbols.t) (ty : Types.ty) ~(model : Types.ty) =
  Option.map
    (fun (symbol, input_sort, output_sort) ->
      Symbols.declare symbols (Logic.Function (symbol, [ input_sort ], output_sort));
      fun term -> Logic.Apply (symbol, [ term ]))
    (find_model_symbol env ty ~model)

let axioms_for_array_model_symbol (symbol : Logic.symbol) (ty : Types.ty) =
  let ty = Types.erase_views ty in
  match Encoding.find_array_shape ty with
  | Some (element, Some count_term) ->
      let array_var = Symbols.make_variable "array.value" in
      let elements = Logic.Apply (symbol, [ Logic.Symbol array_var ]) in
      let length = Logic.Apply (Encoding.make_sequence_length_symbol element, [ elements ]) in
      Some
        ( element,
          Logic.forall ~trigger:[ elements ]
            ([ (array_var, Encoding.sort_of ty) ], Logic.equal length count_term) )
  | _ -> None
