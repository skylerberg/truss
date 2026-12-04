type private_state = {
  mutable logs : (Logic.term * bool) list;
  mutable unfinished : Logic.term list;
}

let private_state = Private_state.make_key (fun () -> { logs = []; unfinished = [] })

let note_unfinished (symbolic_state : State.symbolic_state) =
  let private_state = Query.read_private_state symbolic_state.query private_state in
  private_state.unfinished <- symbolic_state.condition :: private_state.unfinished

let run_ghost_body (symbolic_state : State.symbolic_state) ~lambdas (body : Mir.body) =
  let private_state = Query.read_private_state symbolic_state.query private_state in
  let unfinished = private_state.unfinished in
  private_state.unfinished <- [];
  Fun.protect
    ~finally:(fun () -> private_state.unfinished <- unfinished)
    (fun () ->
      ignore (Lambdas.run_lambda_body ~is_ghost:true symbolic_state ~lambdas body ~type_:Types.unit);
      Logic.disjunction private_state.unfinished)

let run_ghost_code symbolic_state (nested : Mir.nested_tree) =
  run_ghost_body symbolic_state ~lambdas:nested.lambdas nested.body

let run_proof_definition symbolic_state (code : Mir.t) =
  run_ghost_body
    (Ghost_state.enter ~obliges_witnesses:true symbolic_state code)
    ~lambdas:code.lambdas code.body

let assume_extensional (symbolic_state : State.symbolic_state) (ty : Types.ty) left right =
  match ty with
  | Types.Named { path; arguments = [ Types.Type element ] }
    when Path.equal path Encoding.sequence_path -> (
      let index = Query.make_fresh_name symbolic_state.query "index" in
      match
        ( Models.index_sequence symbolic_state.environment symbolic_state.query element left
            (Logic.Symbol index),
          Models.index_sequence symbolic_state.environment symbolic_state.query element right
            (Logic.Symbol index) )
      with
      | Some at_a, Some at_b ->
          let length = Models.make_sequence_length element in
          Facts.assume symbolic_state
            Logic.(
              equal (length left) (length right)
              &&& forall
                    ( [ (index, Int) ],
                      less_equal (int 0) (Symbol index)
                      &&& less (Symbol index) (length left)
                      ==> equal at_a at_b )
              ==> equal left right)
      | _ -> ())
  | Types.Named { path; arguments }
    when Well_known.is Finite_set path || Well_known.is Finite_map path -> (
      let finite_map = Well_known.is Finite_map path in
      match arguments with
      | Types.Type key :: rest ->
          let each = Query.make_fresh_name symbolic_state.query "key" in
          let apply_function method_ output inputs =
            Models.make_finite_function symbolic_state.query method_ ~arguments output inputs
          in
          let key_sort = Encoding.sort_of key in
          let has =
            apply_function
              (if finite_map then Well_known.Finite_map_contains_key else Finite_set_contains)
              Logic.Bool
              [ (Logic.Symbol each, key_sort) ]
          in
          let same =
            if finite_map then
              match rest with
              | [ Types.Type value_type ] ->
                  let get =
                    apply_function Finite_map_get (Encoding.sort_of value_type)
                      [ (Logic.Symbol each, key_sort) ]
                  in
                  Logic.(
                    equal (has left) (has right) &&& (has left ==> equal (get left) (get right)))
              | _ -> Logic.equal (has left) (has right)
            else Logic.equal (has left) (has right)
          in
          Facts.assume symbolic_state
            Logic.(
              forall ([ (each, key_sort) ], Encoding.make_in_range key (Symbol each) ==> same)
              ==> equal left right)
      | _ -> ())
  | _ -> ()

let make_sequence (symbolic_state : State.symbolic_state) (ty : Types.ty) ~element values =
  let literal = Encoding.arrive symbolic_state "literal" ty in
  let sequence =
    match ty with
    | Types.Named { path; _ } when Path.equal path Encoding.sequence_path -> Some literal
    | Types.Named { path; _ } when Well_known.find_builtin_type path = Some Array ->
        Models.find_model symbolic_state.environment symbolic_state.query ty literal ~element
    | _ -> None
  in
  Option.map
    (fun sequence ->
      Validity.assume_valid symbolic_state ty literal;
      Facts.assume symbolic_state
        (Logic.equal
           (Models.make_sequence_length element sequence)
           (Logic.int (List.length values)));
      List.iteri
        (fun index item ->
          match
            Models.index_sequence symbolic_state.environment symbolic_state.query element sequence
              (Logic.int index)
          with
          | Some at -> Facts.assume symbolic_state (Logic.equal at item)
          | None -> ())
        values;
      literal)
    sequence

let assume_only_members (symbolic_state : State.symbolic_state) label sort contains members =
  let each = Query.make_fresh_name symbolic_state.query label in
  Facts.assume symbolic_state
    (Logic.forall
       ( [ (each, sort) ],
         Logic.( ==> ) (contains (Logic.Symbol each))
           (Logic.disjunction (List.map (Logic.equal (Logic.Symbol each)) members)) ))

let make_set (symbolic_state : State.symbolic_state) (ty : Types.ty) ~element values =
  let arguments = [ Types.Type element ] in
  let literal = Encoding.arrive symbolic_state "literal" ty in
  let model =
    match ty with
    | Types.Named { path; _ } when Well_known.is Finite_set path -> Some literal
    | _ -> None
  in
  Option.map
    (fun model ->
      Validity.assume_valid symbolic_state ty literal;
      let element_sort = Encoding.sort_of element in
      let contains value =
        Models.make_finite_function symbolic_state.query Finite_set_contains ~arguments Logic.Bool
          [ (value, element_sort) ]
          model
      in
      List.iter (fun value -> Facts.assume symbolic_state (contains value)) values;
      assume_only_members symbolic_state "value" element_sort contains values;
      let size =
        Models.make_finite_function symbolic_state.query Finite_set_size ~arguments Logic.Int []
          model
      in
      Facts.assume symbolic_state (Logic.less_equal size (Logic.int (List.length values)));
      literal)
    model

let apply_list_literal (symbolic_state : State.symbolic_state) (site : Invocation.site) values =
  let ty = Encoding.substitute_type symbolic_state site.type_ in
  let location = Facts.locate symbolic_state site.origin in
  let element =
    match ty with
    | Types.Named { arguments = Types.Type element :: _; _ } -> element
    | _ -> Facts.raise_unsupported location (Literal_of ty)
  in
  let literal =
    match make_sequence symbolic_state ty ~element values with
    | Some literal -> literal
    | None -> (
        match make_set symbolic_state ty ~element values with
        | Some literal -> literal
        | None -> Facts.raise_unsupported location (Literal_of ty))
  in
  (symbolic_state, literal)

let apply_map_literal (symbolic_state : State.symbolic_state) ~(ty : Types.ty) ~location terms =
  let key_type, value_type =
    match ty with
    | Types.Named { arguments = [ Types.Type key; Types.Type value_type ]; _ } -> (key, value_type)
    | _ -> Facts.raise_unsupported location (Literal_of ty)
  in
  List.iteri
    (fun index (_, key_term, _) ->
      List.iteri
        (fun other (other_key, other_term, _) ->
          if other > index then
            Obligations.oblige symbolic_state
              (match other_key with
              | Some origin -> Facts.locate symbolic_state origin
              | None -> location)
              (Duplicate_key { key = Option.map (Facts.quote symbolic_state.source) other_key })
              (Logic.not_ (Operations.make_equality symbolic_state key_type key_term other_term)))
        terms)
    terms;
  let arguments = [ Types.Type key_type; Types.Type value_type ] in
  let literal = Encoding.arrive symbolic_state "literal" ty in
  let model =
    match ty with
    | Types.Named { path; _ } when Well_known.is Finite_map path -> literal
    | _ -> Facts.raise_unsupported location (Literal_of ty)
  in
  Validity.assume_valid symbolic_state ty literal;
  let key_sort = Encoding.sort_of key_type in
  let has key =
    Models.make_finite_function symbolic_state.query Finite_map_contains_key ~arguments Logic.Bool
      [ (key, key_sort) ]
      model
  in
  let get key =
    Models.make_finite_function symbolic_state.query Finite_map_get ~arguments
      (Encoding.sort_of value_type)
      [ (key, key_sort) ]
      model
  in
  List.iter
    (fun (_, key, entry) -> Facts.assume symbolic_state Logic.(has key &&& equal (get key) entry))
    terms;
  assume_only_members symbolic_state "key" key_sort has (List.map (fun (_, key, _) -> key) terms);
  Facts.assume symbolic_state
    (Logic.equal
       (Models.make_finite_function symbolic_state.query Finite_map_size ~arguments Logic.Int []
          model)
       (Logic.int (List.length terms)));
  (symbolic_state, literal)

let literal_bytes_limit = 256

let rec make_literal_value (symbolic_state : State.symbolic_state) (ty : Types.ty)
    (value : Language.Literal.t) =
  let symbol = Logic.Symbol.Literal { type_ = ty; value } in
  let literal = Logic.Symbol symbol in
  Facts.run_once_at_top_level symbolic_state (Value_of symbol) (fun top_level ->
      Validity.assume_valid top_level ty literal;
      let element, count, elements =
        match (value, ty) with
        | Text text, _ ->
            ( Types.make_builtin UInt8,
              String.length text,
              if String.length text <= literal_bytes_limit then
                List.init (String.length text) (fun index -> Logic.int (Char.code text.[index]))
              else [] )
        | Elements elements, Types.Named { arguments = [ Types.Type element ]; _ } ->
            (element, List.length elements, List.map (make_literal_value top_level element) elements)
        | Elements _, _ -> Facts.raise_bug "a literal of elements has the type `%s`" (Types.show ty)
      in
      let assume_holds model =
        Query.add_theorem top_level.query ~because:(Specifies literal)
          (Logic.equal (Models.make_sequence_length element model) (Logic.int count));
        List.iteri
          (fun index at_index ->
            match
              Models.index_sequence top_level.environment top_level.query element model
                (Logic.int index)
            with
            | Some at ->
                Query.add_theorem top_level.query ~because:(Specifies literal)
                  (Logic.equal at at_index)
            | None -> ())
          elements
      in
      Option.iter assume_holds
        (Models.find_model top_level.environment top_level.query ty literal ~element);
      match Encoding.find_constructors top_level.environment ty with
      | Some [ (None, [ (field, field_type) ]) ] -> (
          let part = Encoding.select_field top_level.environment ty None field literal in
          match Encoding.find_storage_element field_type with
          | Some stored ->
              if Types.equal stored element then
                assume_holds (Intrinsics.make_buffer_model Storage element part)
          | None ->
              Query.add_theorem top_level.query ~because:(Specifies literal)
                (Logic.equal part (make_literal_value top_level field_type value)))
      | _ -> ());
  literal

let rec find_abstracted_selection query term =
  match term with
  | Logic.Apply ((Logic.Symbol.Field _ as selector), [ whole ]) ->
      Option.map
        (fun (parameters, abstracted) -> (parameters, Logic.Apply (selector, [ abstracted ])))
        (find_abstracted_selection query whole)
  | Logic.Apply ((Logic.Symbol.Function _ as callee), _) ->
      Option.map
        (fun sorts ->
          let parameters =
            List.mapi
              (fun index sort ->
                (Logic.Symbol.Variable { label = "ranged"; numbers = [ index ] }, sort))
              sorts
          in
          ( parameters,
            Logic.Apply (callee, List.map (fun (name, _) -> Logic.Symbol name) parameters) ))
        (Query.find_argument_sorts query callee)
  | _ -> None

let state_field_range_of_every_result (environment : State.environment) query ty variant field
    field_type term =
  match find_abstracted_selection query term with
  | Some (parameters, abstracted) ->
      let selection = Encoding.select_field environment ty variant field abstracted in
      (match Encoding.make_in_range field_type selection with
      | Logic.Boolean true -> ()
      | range ->
          Query.run_once query (Field_in_range selection) (fun () ->
              let range =
                match variant with
                | Some name ->
                    Logic.( ==> ) (Encoding.test_variant environment query ty name abstracted) range
                | None -> range
              in
              Query.add_theorem query ~because:Lemma
                (Logic.forall ~trigger:[ selection ] (parameters, range))));
      true
  | None -> false

let project_field (symbolic_state : State.symbolic_state) ty variant field field_type term =
  let part = Encoding.select_field symbolic_state.environment ty variant field term in
  let range = Encoding.make_in_range field_type part in
  let is_stated_of_every_result () =
    state_field_range_of_every_result symbolic_state.environment symbolic_state.query ty variant
      field field_type term
  in
  if Logic.mentions (List.map (fun (name, _, _) -> name) symbolic_state.binders) term then
    ignore (is_stated_of_every_result ());
  if not (Contract_axioms.is_typing_fact symbolic_state range && is_stated_of_every_result ()) then
    Contract_axioms.assume_typed symbolic_state range;
  if symbolic_state.environment.ranking then begin
    Facts.assume symbolic_state
      (Logic.less
         (Models.rank symbolic_state.environment symbolic_state.query field_type part)
         (Models.rank symbolic_state.environment symbolic_state.query ty term))
  end;
  Validity.assume_valid_part symbolic_state ~whole_type:ty ~variant ~whole:term field_type part;
  part

let find_constant_owner (path : Path.t) =
  match path with Default { owner; _ } -> owner | _ -> path

let note_run (symbolic_state : State.symbolic_state) (evaluated : Catalog.Codegen.evaluated) symbol
    =
  Option.iter
    (Query.note_run symbolic_state.query symbol evaluated)
    (symbolic_state.environment.lookups.find_run evaluated)

let evaluate_constant (symbolic_state : State.symbolic_state) path substitution =
  match
    ( Contracts.find_source symbolic_state.environment.lookups (find_constant_owner path),
      Mir.read_initializer symbolic_state.environment.lookups.mir path )
  with
  | Some (constant_source, _, _), Some { form = code; _ } ->
      let substitution = Types.substitute_substitution symbolic_state.substitution substitution in
      let symbol : Logic.symbol =
        Constant { path; type_arguments = List.map snd (Types.list_arguments substitution) }
      in
      Facts.run_once_at_top_level symbolic_state (Value_of symbol) (fun top_level ->
          let empty = State.make_clause_state top_level constant_source ~substitution in
          let ty =
            Encoding.substitute_type empty
              (Interface.Definition.read_constant_type top_level.environment.lookups.interface path)
          in
          let sort = Encoding.sort_of ty in
          Query.declare top_level.query (Logic.Constant (symbol, sort));
          let _, defined_value = Lambdas.run_code ~obliges_witnesses:false empty code ~type_:ty in
          Query.define top_level.query (Logic.Symbol symbol) defined_value;
          if
            Types.is_empty_substitution substitution
            && Cycles.is_computed_constant top_level.environment.lookups.interface path code
          then note_run top_level (Constant path) symbol);
      Logic.Symbol symbol
  | _ -> Facts.raise_bug "the constant %s has no initializer" (Path.show path)

let check_built (symbolic_state : State.symbolic_state) (site : Invocation.site) ty term =
  Validity.check_valid symbolic_state
    (Facts.locate symbolic_state site.origin)
    ty term ~deep:false ~moment:Built_here

let apply_construct (symbolic_state : State.symbolic_state) (site : Invocation.site) variant
    (field_terms : (string * Logic.term) list) =
  let ty = Encoding.substitute_type symbolic_state site.type_ in
  if Types.equal ty Types.unit then (symbolic_state, Logic.Apply (Logic.Symbol.Unit, []))
  else
    let symbolic_state =
      Counters.spend symbolic_state
        (Amounts.compute_construction_amount symbolic_state.environment ty variant)
    in
    match Encoding.find_representation symbolic_state.environment ty with
    | Some shape ->
        let shaped = match List.assoc_opt variant shape with Some fields -> fields | None -> [] in
        let read_field_value (name, _) =
          match List.assoc_opt name field_terms with
          | Some term -> term
          | None -> Facts.raise_bug "a construction of %s without its field %s" (Types.show ty) name
        in
        let built =
          Logic.Apply (Encoding.make_constructor_symbol ty variant, List.map read_field_value shaped)
        in
        check_built symbolic_state site ty built;
        let symbolic_state = Potentials.spend_declared_potential symbolic_state ty built in
        (symbolic_state, built)
    | None -> Facts.raise_bug "a construction of `%s`, which has no constructors" (Types.show ty)

let make_text_match (environment : State.environment) (query : Query.t) location ty term text =
  let byte = Types.make_builtin UInt8 in
  match Models.find_model environment query ty term ~element:byte with
  | Some model ->
      Logic.conjunction
        (Logic.equal (Models.make_sequence_length byte model) (Logic.int (String.length text))
        :: List.init (String.length text) (fun index ->
            match Models.index_sequence environment query byte model (Logic.int index) with
            | Some at -> Logic.equal at (Logic.int (Char.code text.[index]))
            | None -> Logic.Boolean false))
  | None -> Facts.raise_unsupported location (String_pattern_on ty)

let make_log_facts number ~halving =
  let log number = Logic.Apply (Logic.Symbol.Integer_log, [ number ]) in
  let basic =
    Logic.(
      less_equal (int 0) (log number)
      &&& (less_equal number (int 0) ==> equal (log number) (int 0))
      &&& (greater_equal number (int 0) ==> less_equal (log number) number))
  in
  if halving then
    let half = Logic.Operation (Div, [ number; Logic.int 2 ]) in
    ( [ basic; Logic.(greater_equal number (int 1) ==> equal (log number) (add (log half) (int 1))) ],
      Some half )
  else ([ basic ], None)

let make_log_order left right =
  let log number = Logic.Apply (Logic.Symbol.Integer_log, [ number ]) in
  Logic.(
    less_equal left right
    ==> less_equal (log left) (log right)
    &&& (less_equal right left ==> less_equal (log right) (log left)))

let make_log (symbolic_state : State.symbolic_state) log_argument =
  let private_state = Query.read_private_state symbolic_state.query private_state in
  let rec add log_argument ~halving =
    match List.assoc_opt log_argument private_state.logs with
    | Some true -> ()
    | Some false when not halving -> ()
    | seen ->
        if seen = None then
          List.iter
            (fun (other, _) ->
              Facts.add_theorem symbolic_state ~because:Lemma (make_log_order log_argument other))
            private_state.logs;
        private_state.logs <-
          (log_argument, halving) :: List.remove_assoc log_argument private_state.logs;
        let facts, half = make_log_facts log_argument ~halving in
        List.iter (Facts.add_theorem symbolic_state ~because:Lemma) facts;
        Option.iter (fun half -> add half ~halving:false) half
  in
  if not (Logic.mentions symbolic_state.bound log_argument) then add log_argument ~halving:true;
  (match log_argument with
  | Logic.Integer limit ->
      Facts.define symbolic_state
        (Logic.Apply (Logic.Symbol.Integer_log, [ log_argument ]))
        (Logic.int (if Z.sign limit <= 0 then 0 else Z.numbits limit))
  | _ -> ());
  Logic.Apply (Logic.Symbol.Integer_log, [ log_argument ])

let apply_specification_function (symbolic_state : State.symbolic_state) ~location
    (measure : Mir.specification_function) values ~unconverted ~types =
  match (measure, values, unconverted, types) with
  | Log, [ log_argument ], [ unconverted ], _ ->
      let log = make_log symbolic_state log_argument in
      (match Encoding.find_bounds unconverted with
      | Some (_, high) when not (Logic.mentions symbolic_state.bound log_argument) ->
          Facts.add_theorem symbolic_state ~because:Lemma
            Logic.(less_equal log_argument (Integer high) ==> less_equal log (int (Z.numbits high)))
      | _ -> ());
      (symbolic_state, log)
  | Power, [ base; exponent ], _, _ ->
      (symbolic_state, Operations.make_power symbolic_state base exponent)
  | Callback_cost metric, [ function_term ], _, [ function_type ] ->
      (symbolic_state, Amounts.make_callback_cost symbolic_state metric function_type function_term)
  | Callback_ensures, _, _, Types.Function function_type :: _ ->
      (symbolic_state, Callbacks.apply_callback_ensures function_type values)
  | _ -> Facts.raise_unsupported location Specification_function
