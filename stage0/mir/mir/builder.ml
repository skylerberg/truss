let raise_bug format = Compiler_bug.raise_bug ~stage:"MIR" format

let rec holds_break (block : Tree.block) =
  List.exists
    (fun (statement : Tree.statement) ->
      match statement.kind with
      | Jump Break -> true
      | While _ | For _ -> false
      | Basic _ | Choose _ | Assert_by_bit_vector _ | Fork _ | Provide _ | Yield _
      | Jump (Return _ | Continue | Cancel _ | Unreachable | Written_unreachable | Todo) ->
          List.exists holds_break (Walk.list_nested_blocks statement))
    block.statements

let project (place : Tree.place) projection =
  { place with projections = place.projections @ [ projection ] }

let ( let* ) = Option.bind

let compute_core_operand_type : Core.operand -> Types.ty = function
  | Place place -> Core_walk.compute_place_type place
  | Value value -> value.type_

let compute_operand_origin : Core.operand -> Core.origin = function
  | Place place -> Core_walk.compute_place_origin place
  | Value value -> value.origin

module In_order = struct
  type 'value t = {
    slots : int;
    origin : Core.origin option;
    evaluate : count:int -> index:int -> loans:int list ref -> 'value option;
  }

  let pure value =
    { slots = 0; origin = None; evaluate = (fun ~count:_ ~index:_ ~loans:_ -> Some value) }

  let evaluate_operand_with builder evaluate type_ origin =
    {
      slots = 1;
      origin = Some origin;
      evaluate =
        (fun ~count ~index ~loans ->
          let* value, extra = evaluate () in
          if count > 1 then begin
            let value = Emitter.hold_operand builder value type_ origin in
            (match value with
            | Immediate _ | Take _ -> ()
            | _ ->
                if index < count - 1 then
                  loans := Emitter.start_loan builder value Read Operand_evaluation origin :: !loans);
            Some (value, extra)
          end
          else Some (value, extra));
    }

  let map transform evaluation =
    {
      evaluation with
      evaluate =
        (fun ~count ~index ~loans ->
          Option.map transform (evaluation.evaluate ~count ~index ~loans));
    }

  let map2 combine first second =
    {
      slots = first.slots + second.slots;
      origin = (match first.origin with None -> second.origin | origin -> origin);
      evaluate =
        (fun ~count ~index ~loans ->
          let* first_value = first.evaluate ~count ~index ~loans in
          let* second_value = second.evaluate ~count ~index:(index + first.slots) ~loans in
          Some (combine first_value second_value));
    }

  let evaluate_operand builder evaluate type_ origin =
    map fst
      (evaluate_operand_with builder
         (fun () -> Option.map (fun value -> (value, ())) (evaluate ()))
         type_ origin)

  let all evaluations = List.fold_right (map2 List.cons) evaluations (pure [])

  let run builder evaluation =
    let loans = ref [] in
    let value = evaluation.evaluate ~count:evaluation.slots ~index:0 ~loans in
    Option.iter (Emitter.end_loans builder (List.rev !loans)) evaluation.origin;
    value

  let run_arguments builder (called : Core.call) plan =
    let plans = Array.of_list (List.map plan called.arguments) in
    let* values = run builder (all (List.map (Array.get plans) called.evaluation_order)) in
    let by_position = List.combine called.evaluation_order values in
    Some (List.mapi (fun position _ -> List.assoc position by_position) called.arguments)
end

let rec runs_code (place : Core.place) =
  match place with
  | Local _ | Constant _ -> false
  | Field { base; _ } -> runs_code base
  | Element _ | Range _ | Lent _ | Temporary _ -> true

let rec is_function_expression (written : Core.expression) =
  match written.kind with
  | Function_value _ | Lambda _ -> true
  | Convert { conversion = Widen; value } -> is_function_expression value
  | _ -> false

let is_unit (type_ : Types.ty) = Types.equal type_ Types.unit
let diverges (type_ : Types.ty) = type_ = Types.Never

let rec make_field_path (place : Tree.place) = function
  | [] -> place
  | field :: rest -> make_field_path (project place (Field field)) rest

let rec list_extended_temporaries (value : Core.operand) =
  match value with
  | Place base -> list_extended_by_base base
  | Value value -> list_extended_by value

and list_extended_by_block (body : Core.block) =
  Option.fold ~none:[] ~some:list_extended_by body.value

and list_extended_by (value : Core.expression) =
  match value.kind with
  | Use base -> list_extended_by_base base
  | Construct { fields; _ } ->
      List.concat_map (fun (_, field) -> list_extended_temporaries field) fields
  | Record_update { base; updates } ->
      list_extended_by base @ List.concat_map (fun (_, update) -> list_extended_by update) updates
  | Collection_literal { elements; construction = Array } ->
      List.concat_map list_extended_by elements
  | Convert { conversion = To_view; value = { kind = Use viewed; _ } } ->
      list_extended_by_base viewed
  | Convert { conversion = To_view; value = viewed } -> viewed.id :: list_extended_by viewed
  | If { then_; else_; _ } ->
      list_extended_by_block then_ @ Option.fold ~none:[] ~some:list_extended_by_block else_
  | Match { arms; _ } ->
      List.concat_map (fun (arm : Core.arm) -> list_extended_by_block arm.body) arms
  | Block body | Provide { body; _ } -> list_extended_by_block body
  | Call called ->
      List.concat_map
        (fun ({ position; extends_value } : Core.lending_argument) ->
          match List.nth called.arguments position with
          | { value = Value expression; _ } when extends_value ->
              expression.id :: list_extended_by expression
          | { value; _ } -> list_extended_temporaries value)
        called.lending_arguments
  | _ -> []

and list_extended_by_base (base : Core.place) =
  match base with
  | Temporary written -> written.id :: list_extended_by written
  | Field { base; _ } | Element { base; _ } | Range { base; _ } -> list_extended_by_base base
  | Local _ | Constant _ | Lent _ -> []

let rec binds_var (pattern : Core.pattern) =
  match pattern.kind with
  | Bind { is_var; _ } -> is_var
  | Variant { fields; _ } | Record fields -> List.exists (fun (_, inner) -> binds_var inner) fields
  | Alternatives alternatives -> List.exists binds_var alternatives
  | Wildcard | Literal _ | Range _ | Equal_to _ -> false

let list_names (written : Core.expression) =
  let names = ref [] in
  Core_walk.walk_expression
    {
      Core_walk.ignore_all with
      place =
        (function Local { local; origin; _ } -> names := (local, origin) :: !names | _ -> ());
    }
    written;
  List.rev !names

let make_literal_place value type_ = { Tree.root = Literal { value; type_ }; projections = [] }

let read_literal value type_ origin =
  Tree.Borrow { place = make_literal_place value type_; type_; mode = Read; origin }

let lower_pattern_constant (pattern : Core.pattern) (value : Core.pattern_constant) : Tree.operand =
  let type_ = pattern.type_ in
  match value with
  | Boolean_constant value -> Immediate { value = Boolean value; type_ }
  | Integer_constant value -> Immediate { value = Integer value; type_ }
  | String_constant text -> read_literal (Text text) type_ pattern.origin
  | Named_constant path ->
      Use
        {
          place =
            { root = Constant { path; substitution = Types.no_substitution }; projections = [] };
          type_;
          origin = pattern.origin;
        }

let lower_range_bound (pattern : Core.pattern) (bound : Core.range_bound) : Tree.operand =
  lower_pattern_constant pattern
    (match bound with
    | Integer_bound value -> Integer_constant value
    | Constant_bound path -> Named_constant path)

let rec find_compared (tested : Core.expression) (statements : Tree.statement list) : Tree.compared
    =
  match (tested.kind, List.rev statements) with
  | Compare _, { kind = Basic (Assign { value = Compare { comparison; left; right }; _ }); _ } :: _
    ->
      { statements; comparison; left; right }
  | ( Connective { connective = And; left = first; _ },
      { kind = Choose { choice = Connective { connective = And; left = first_block; _ }; _ }; _ }
      :: earlier ) ->
      find_compared first (List.rev_append earlier first_block.statements)
  | _ -> raise_bug "the comparison that measures a `while` loop is missing from its condition"

let emit_statements builder (statements : Tree.statement list) =
  List.iter
    (fun (statement : Tree.statement) -> Emitter.emit builder statement.kind statement.origin)
    statements

let lower_condition_block builder build : Tree.block option =
  let block = Emitter.build_block builder build in
  match block.value with
  | Some _ -> Some block
  | None ->
      emit_statements builder block.statements;
      Emitter.mark_unreachable builder;
      None

let rec lower_expression ?final_return builder (node : Core.expression) : Tree.operand option =
  let origin = node.origin in
  let hold value = Emitter.hold builder node.type_ origin value in
  if not (Emitter.reaches builder) then None
  else
    match node.kind with
    | Integer value -> Some (Immediate { value = Integer value; type_ = node.type_ })
    | Float value -> Some (Immediate { value = Float value; type_ = node.type_ })
    | Boolean value -> Some (Immediate { value = Boolean value; type_ = node.type_ })
    | Literal value -> hold (Copy (read_literal value node.type_ origin))
    | Use place_ ->
        let* place_ = lower_place builder place_ in
        Some (Tree.Use { place = place_; type_ = node.type_; origin = node.origin })
    | Copy copied ->
        let* copied = lower_operand builder Read copied in
        hold (Copy copied)
    | Function_value _ | Lambda _ ->
        Option.map fst (lower_function_expression builder node ~is_argument:false)
    | Value_parameter parameter -> hold (Value_parameter parameter)
    | Construct { variant; fields } ->
        let* fields = construct_fields builder fields in
        hold (Construct { variant; fields; type_ = node.type_ })
    | Collection_literal { elements; construction = Array } ->
        let* elements = lower_operands builder elements in
        hold (Array elements)
    | Record_update { base; updates } ->
        let* base_value, update_values =
          In_order.run builder
            (In_order.map2
               (fun base_value update_values -> (base_value, update_values))
               (plan_expression builder base)
               (In_order.all
                  (List.map
                     (fun (fields, (written : Core.expression)) ->
                       In_order.map
                         (fun value -> (fields, written, value))
                         (plan_expression builder written))
                     updates)))
        in
        let local = Emitter.allocate_temporary builder node.type_ origin in
        Emitter.assign builder (Emitter.make_local_place local) (Operand base_value) origin;
        List.iter
          (fun (fields, (written : Core.expression), value) ->
            Emitter.assign builder
              (make_field_path (Emitter.make_local_place local) fields)
              (Operand value) written.origin)
          update_values;
        Some
          (Tree.Use
             { place = Emitter.make_local_place local; type_ = node.type_; origin = node.origin })
    | Call called -> lower_call_value builder node called
    | Operator { operation; arguments } ->
        let* operands = lower_operands builder arguments in
        let type_arguments =
          List.map (fun (argument : Core.expression) -> Types.Type argument.type_) arguments
        in
        hold (Operation { operation; type_arguments; operands })
    | Compare { comparison; left; right } ->
        let* left, right = evaluate_pair builder left right in
        hold (Compare { comparison; left; right })
    | Not inner ->
        let* inner = lower_expression builder inner in
        hold (Not inner)
    | Connective _ | Matches _ -> lower_truth builder node
    | Convert { conversion = Widen; value = converted } when is_function_expression converted ->
        Option.map fst (lower_function_expression builder node ~is_argument:false)
    | Convert { conversion = To_view as conversion; value = viewed } ->
        let* place =
          lower_place builder (match viewed.kind with Use place -> place | _ -> Temporary viewed)
        in
        hold
          (Convert
             {
               conversion;
               value = Borrow { place; type_ = viewed.type_; mode = Read; origin = viewed.origin };
               converts_function_expression = false;
             })
    | Convert { conversion; value = converted } ->
        let* value = lower_expression builder converted in
        hold (Convert { conversion; value; converts_function_expression = false })
    | If { condition = tested; then_; else_ } ->
        let lower () =
          let scope = Emitter.make_block_scope () in
          let* condition = lower_condition builder scope tested in
          let result = allocate_value_local ?final_return builder node in
          let lower_branch run (body : Core.block option) =
            Emitter.build_block builder (fun () ->
                run (fun () ->
                    match
                      ( Option.map (lower_branch ?final_return builder ~enclosing:origin) body,
                        result )
                    with
                    | Some (Some value), Some local ->
                        Emitter.assign builder (Emitter.make_local_place local) (Operand value)
                          origin;
                        Some
                          (Tree.Use
                             { place = Emitter.make_local_place local; type_ = node.type_; origin })
                    | Some None, _ -> None
                    | (Some (Some _) | None), _ -> Some Emitter.unit_value))
          in
          let then_ =
            lower_branch (Emitter.run_in_guarded_block builder scope tested.origin) (Some then_)
          in
          let else_ =
            lower_branch
              (fun lower ->
                emit_statements builder (Emitter.list_scope_ends scope tested.origin);
                Emitter.run_in_scope builder origin lower)
              else_
          in
          lower_choice builder node [ then_; else_ ] (Tree.Conditional { condition; then_; else_ })
        in
        if Option.is_some final_return then lower ()
        else Emitter.run_extending_to_current_scope builder (list_extended_by node) lower
    | Match { scrutinees; arms } ->
        if Option.is_some final_return then match_ ?final_return builder node scrutinees arms
        else
          Emitter.run_extending_to_current_scope builder (list_extended_by node) (fun () ->
              match_ builder node scrutinees arms)
    | Block inner ->
        let lower () =
          Emitter.run_in_value_scope builder origin (fun () ->
              lower_branch ?final_return builder inner ~enclosing:origin)
        in
        if Option.is_some final_return then lower ()
        else Emitter.run_extending_to_current_scope builder (list_extended_by node) lower
    | Provide { implementations; body } ->
        Emitter.run_extending_to_current_scope builder (list_extended_by node) (fun () ->
            let* provided =
              In_order.run builder
                (In_order.all
                   (List.map
                      (fun (implementation : Core.implementation) ->
                        In_order.map
                          (fun value ->
                            {
                              Tree.mode = implementation.mode;
                              value;
                              type_ = implementation.type_;
                              provides = implementation.provides;
                              origin = implementation.origin;
                            })
                          (In_order.evaluate_operand builder
                             (fun () ->
                               lower_operand builder implementation.mode implementation.value)
                             implementation.type_ implementation.origin))
                      implementations))
            in
            let block =
              Emitter.build_block builder (fun () ->
                  Emitter.run_in_value_scope builder origin (fun () ->
                      List.iter
                        (fun (provided : Tree.provided) ->
                          match provided.value with
                          | Borrow _ ->
                              ignore
                                (Emitter.start_loan builder provided.value
                                   (if provided.mode = Mut then Mut else Read)
                                   Provide_body provided.origin)
                          | _ -> ())
                        provided;
                      lower_block builder body))
            in
            let held =
              Emitter.hold_in_temporary builder node.type_ origin (fun target ->
                  Emitter.emit builder
                    (Provide
                       {
                         target;
                         provided;
                         can_use_tasks = Core_walk.can_use_tasks body;
                         body = block;
                       })
                    origin)
            in
            if Option.is_none block.value then begin
              Emitter.mark_unreachable builder;
              None
            end
            else held)
    | Return returned ->
        (match returned with
        | None -> Emitter.return_ builder None origin
        | Some returned ->
            Option.iter
              (fun value -> Emitter.return_ builder (Some value) origin)
              (lower_expression builder returned));
        None
    | Break ->
        Emitter.break_ builder origin;
        None
    | Continue ->
        Emitter.continue_ builder origin;
        None
    | Todo ->
        Emitter.jump builder Todo origin;
        None
    | Unreachable ->
        Emitter.jump builder Written_unreachable origin;
        None
    | Echo inner ->
        let* value = lower_expression builder inner in
        let local = Emitter.allocate_temporary builder inner.type_ origin in
        Emitter.assign builder (Emitter.make_local_place local) (Operand value) origin;
        Emitter.emit builder
          (Basic
             (Echo
                (Borrow
                   {
                     place = Emitter.make_local_place local;
                     type_ = inner.type_;
                     mode = Read;
                     origin;
                   })))
          origin;
        Some
          (Tree.Use
             { place = Emitter.make_local_place local; type_ = node.type_; origin = node.origin })
    | Current_target -> (
        match Emitter.compound_target builder with
        | Some target -> Some (Take { place = target; type_ = node.type_; origin = node.origin })
        | None -> raise_bug "the old value of a target outside a compound assignment")
    | Quantified { quantifier; binder; body } when Emitter.is_specification builder ->
        lower_quantified builder node quantifier binder body
    | Quantified { quantifier; binder = Over_range { pattern; start; stop; inclusive }; body } ->
        lower_quantifier_loop builder node quantifier body (fun ~matched ~loop ~each ->
            lower_range_loop ~matched builder ~origin ~pattern ~start ~stop ~inclusive ~loop ~each)
    | Quantified { quantifier; binder = Over_elements { pattern; elements }; body } ->
        lower_quantifier_loop builder node quantifier body (fun ~matched ~loop ~each ->
            lower_elements_loop ~matched builder ~origin ~pattern ~elements ~loop ~each)
    | Collection_literal { elements; construction = Specification_only } ->
        let* elements = lower_operands builder elements in
        hold (Array elements)
    | Map_literal { entries } ->
        let* entries =
          In_order.run builder
            (In_order.all
               (List.map
                  (fun (key, value) ->
                    In_order.map2
                      (fun key value -> (key, value))
                      (plan_expression builder key) (plan_expression builder value))
                  entries))
        in
        hold (Specification (Map entries))
    | Result -> hold (Specification Result)
    | Visited -> hold (Specification Visited)
    | Final_result -> hold (Specification Final_result)
    | Old inner -> Emitter.run_in_old builder (fun () -> lower_expression builder inner)
    | Identical (first, second) ->
        let* first, second = evaluate_pair builder first second in
        hold (Specification (Identical (first, second)))
    | Specification_function { function_; arguments } ->
        let rec compute_unconverted_type (argument : Core.expression) =
          match argument.kind with
          | Convert { conversion = To_integer; value } -> compute_unconverted_type value
          | _ -> argument.type_
        in
        let unconverted = List.map compute_unconverted_type arguments in
        let* arguments = lower_operands builder arguments in
        hold (Specification (Applied { function_; arguments; unconverted }))
    | Method_cost { metric; method_ } ->
        let* method_ = lower_target builder method_ in
        hold (Specification (Method_cost { metric; method_ }))
    | Quantified _ -> raise_bug "a quantifier over a type or a collection in code that runs"

and plan_expression builder (node : Core.expression) =
  In_order.evaluate_operand builder (fun () -> lower_expression builder node) node.type_ node.origin

and plan_operand builder mode (passed : Core.operand) =
  In_order.evaluate_operand builder
    (fun () -> lower_operand builder mode passed)
    (compute_core_operand_type passed)
    (compute_operand_origin passed)

and lower_operands builder nodes =
  In_order.run builder (In_order.all (List.map (plan_expression builder) nodes))

and evaluate_pair builder (first : Core.expression) (second : Core.expression) =
  In_order.run builder
    (In_order.map2
       (fun first second -> (first, second))
       (plan_expression builder first) (plan_expression builder second))

and construct_fields builder fields =
  In_order.run builder
    (In_order.all
       (List.map
          (fun (name, (field : Core.operand)) ->
            In_order.map
              (fun value -> (name, value))
              (In_order.evaluate_operand builder
                 (fun () ->
                   match field with
                   | Place _ ->
                       raise_bug
                         "a constructor field that is a place, in a construct that no lending \
                          method lends"
                   | Value value -> lower_expression builder value)
                 (compute_core_operand_type field) (compute_operand_origin field)))
          fields))

and lower_yielded builder (mode : Language.Mode.t) (part : Core.operand) : Tree.yielded option =
  let rec lends : Core.operand -> bool = function
    | Place _ -> true
    | Value { kind = Construct { fields; _ }; _ } ->
        List.exists (fun (_, field) -> lends field) fields
    | Value _ -> false
  in
  match part with
  | Value { kind = Construct _; _ } when lends part ->
      let rec plan_part (field : Core.operand) : Tree.yielded In_order.t =
        match field with
        | Value ({ kind = Construct { variant; fields }; _ } as node) when lends field ->
            In_order.map
              (fun fields -> Tree.Built { variant; fields; type_ = node.type_ })
              (In_order.all
                 (List.map
                    (fun (name, field) ->
                      In_order.map (fun built -> (name, built)) (plan_part field))
                    fields))
        | _ -> In_order.map (fun value -> Tree.Part value) (plan_operand builder mode field)
      in
      In_order.run builder (plan_part part)
  | _ -> Option.map (fun value -> Tree.Part value) (lower_operand builder mode part)

and lower_operand builder (mode : Language.Mode.t) (passed : Core.operand) =
  match passed with
  | Place written ->
      let* passed = lower_place builder written in
      Some (make_borrow written passed mode)
  | Value value ->
      let* operand = lower_expression builder value in
      Some
        (if mode = Read then
           Emitter.extend_operand builder ~node:value.id operand value.type_ value.origin
         else operand)

and make_borrow (written : Core.place) (place : Tree.place) mode =
  Borrow
    {
      place;
      type_ = Core_walk.compute_place_type written;
      mode;
      origin = Core_walk.compute_place_origin written;
    }

and lower_place builder (written : Core.place) : Tree.place option =
  if not (Emitter.reaches builder) then None
  else
    match written with
    | Local { local; type_; origin } when Emitter.reads_entry builder local ->
        let entry = Emitter.allocate_temporary builder type_ origin in
        Emitter.assign builder (Emitter.make_local_place entry)
          (Specification (Entry (Emitter.obtain_free_source builder local ~type_ ~origin)))
          origin;
        Some (Emitter.make_local_place entry)
    | Local { local; type_; origin } ->
        Some (Emitter.make_local_place (Emitter.obtain_free_source builder local ~type_ ~origin))
    | Constant { path; substitution; _ } ->
        Some { root = Constant { path; substitution }; projections = [] }
    | Field { base; field; _ } ->
        let* base = lower_place builder base in
        Some (project base (Field field))
    | Element { id; base = sequence_place; index; origin; _ } ->
        let* base = lower_place builder sequence_place in
        let* index = lower_held_expression builder index in
        Some
          (project base
             (Element
                { node = id; index; sequence = Core_walk.compute_place_type sequence_place; origin }))
    | Range { id; base = sequence_place; start; stop; origin; _ } ->
        let* base = lower_place builder sequence_place in
        let* start = lower_held_expression builder start in
        let* stop =
          match stop with
          | Some stop -> Option.map Option.some (lower_held_expression builder stop)
          | None -> Some None
        in
        Some
          (project base
             (Range
                {
                  node = id;
                  start;
                  stop;
                  sequence = Core_walk.compute_place_type sequence_place;
                  origin;
                }))
    | Lent lending -> lower_lent builder lending ~duration:Tree.Rest_of_statement
    | Temporary { kind = Literal value; type_; _ } -> Some (make_literal_place value type_)
    | Temporary written ->
        let* value = lower_expression builder written in
        let local =
          Emitter.allocate_place_temporary builder ~node:written.id written.type_ written.origin
        in
        Emitter.assign builder (Emitter.make_local_place local) (Operand value) written.origin;
        Some (Emitter.make_local_place local)

and lower_held_expression builder (value : Core.expression) =
  Option.map
    (fun operand -> Emitter.hold_operand builder operand value.type_ value.origin)
    (lower_expression builder value)

and lower_lent builder (lending : Core.expression) ~duration : Tree.place option =
  match lending.kind with
  | Call ({ lends = Some mode; _ } as called) ->
      let* call = lower_call builder called ~node:lending.id ~origin:lending.origin in
      let part = Emitter.allocate_local builder (Lent mode) lending.type_ lending.origin in
      Emitter.add_lent_part builder part;
      Emitter.emit builder (Basic (Lend { part; call })) lending.origin;
      (match call.arguments with
      | { mode; value = (Borrow _ | Use _) as receiver; _ } :: _ ->
          ignore
            (Emitter.start_loan builder receiver
               (if mode = Mut then Mut else Read)
               duration lending.origin)
      | _ -> ());
      Some (Emitter.make_local_place part)
  | Call _ -> raise_bug "a lent place whose call does not lend"
  | _ -> raise_bug "a lent place that is not a call"

and lower_function_expression builder (node : Core.expression) ~is_argument :
    (Tree.operand * Tree.function_argument) option =
  let origin = node.origin in
  let hold value = Emitter.hold builder node.type_ origin value in
  match node.kind with
  | Function_value { path; instantiation } ->
      let* value = hold (Function_value { path; instantiation; is_argument }) in
      Some (value, Tree.Function_reference { path; origin })
  | Lambda { parameters; captures; body; _ } ->
      let modifies =
        match Types.strip_view node.type_ with
        | Types.Function function_type -> function_type.modifies
        | _ -> []
      in
      let index = lower_lambda builder ~origin ~modifies parameters captures body in
      let* value =
        hold
          (Lambda
             {
               is_argument;
               body = index;
               captures =
                 List.map
                   (fun (capture : Core.capture) ->
                     {
                       Tree.local = capture.local;
                       type_ = capture.type_;
                       place =
                         Emitter.make_local_place
                           (Emitter.obtain_free_source builder capture.local ~type_:capture.type_
                              ~origin);
                     })
                   captures;
             })
      in
      Some (value, Tree.Lambda_expression { body = index; origin; type_ = node.type_ })
  | Convert { conversion = Widen as conversion; value = converted } ->
      let* value, function_ = lower_function_expression builder converted ~is_argument in
      let* value =
        hold
          (Convert
             {
               conversion;
               value;
               converts_function_expression =
                 (match converted.kind with Function_value _ | Lambda _ -> true | _ -> false);
             })
      in
      Some (value, function_)
  | _ -> raise_bug "a function expression that is no function and no lambda"

and lower_target builder (target : Core.operand Core.target) : Tree.operand Core.target option =
  Core_walk.traverse_indirect (lower_operand builder Read) target

and lower_callee builder (callee : Core.callee) : Tree.callee option =
  Option.map
    (fun target -> { Tree.target; uses = callee.uses })
    (lower_target builder callee.target)

and lower_call builder (called : Core.call) ~node ~origin : Tree.call option =
  let* callee = lower_callee builder called.callee in
  let* arguments = In_order.run_arguments builder called (plan_argument builder) in
  Some { Tree.callee; arguments; node; origin }

and plan_argument builder ({ mode; value } : Core.argument) =
  In_order.map
    (fun (value, function_) : Tree.argument -> { mode; value; function_ })
    (In_order.evaluate_operand_with builder
       (fun () ->
         match value with
         | Value written when is_function_expression written ->
             Option.map
               (fun (passed, function_) -> (passed, Some function_))
               (lower_function_expression builder written ~is_argument:true)
         | Place _ | Value _ ->
             Option.map (fun passed -> (passed, None)) (lower_operand builder mode value))
       (compute_core_operand_type value) (compute_operand_origin value))

and lower_call_value builder (node : Core.expression) (called : Core.call) =
  let origin = node.origin in
  match called.callee.target with
  | Intrinsic { operation = Scalar operation; type_arguments } ->
      let* operands =
        In_order.run_arguments builder called (fun ({ mode; value } : Core.argument) ->
            plan_operand builder mode value)
      in
      Emitter.hold builder node.type_ origin (Operation { operation; type_arguments; operands })
  | _ ->
      let* call = lower_call builder called ~node:node.id ~origin:node.origin in
      if diverges node.type_ then begin
        Emitter.emit builder (Basic (Call { destination = None; call })) origin;
        Emitter.jump builder Unreachable origin;
        None
      end
      else if is_unit node.type_ then begin
        Emitter.emit builder (Basic (Call { destination = None; call })) origin;
        Some Emitter.unit_value
      end
      else
        let local = Emitter.allocate_temporary builder node.type_ origin in
        Emitter.emit builder
          (Basic (Call { destination = Some (Emitter.make_local_place local); call }))
          origin;
        Some
          (Use { place = Emitter.make_local_place local; type_ = node.type_; origin = node.origin })

and lower_choice builder (node : Core.expression) (blocks : Tree.block list) choice =
  let has_value = List.exists (fun (block : Tree.block) -> block.value <> None) blocks in
  let type_ = if has_value && not (diverges node.type_) then node.type_ else Types.unit in
  let held = Emitter.hold_choice builder type_ node.origin choice in
  if has_value then held
  else begin
    Emitter.mark_unreachable builder;
    None
  end

and lower_condition builder scope (tested : Core.expression) : Tree.block option =
  Emitter.run_in_condition builder scope (fun () ->
      lower_condition_block builder (fun () -> lower_expression builder tested))

and lower_truth builder (node : Core.expression) : Tree.operand option =
  match node.kind with
  | Connective { connective = Implies; left; right } ->
      let scope = Emitter.make_block_scope () in
      let* left = lower_condition builder scope left in
      let right =
        Emitter.build_block builder (fun () ->
            Emitter.run_in_condition builder scope (fun () -> lower_expression builder right))
      in
      let result =
        Emitter.hold_choice builder node.type_ node.origin
          (Connective { connective = Implies; left; right })
      in
      Emitter.end_scope builder scope node.origin;
      result
  | Connective { connective; left; right } ->
      let* left = lower_condition_block builder (fun () -> lower_expression builder left) in
      let right = Emitter.build_block builder (fun () -> lower_expression builder right) in
      Emitter.hold_choice builder node.type_ node.origin (Connective { connective; left; right })
  | Matches { value; pattern } ->
      let* scrutinee = lower_scrutinee builder value in
      Emitter.run_binding_to_statement builder (fun () ->
          match_patterns builder [ pattern ]
            [ (scrutinee, compute_operand_origin value) ]
            node.origin)
  | _ -> raise_bug "a condition that is no short-circuit operator and no `is`"

and lower_pattern_tests ~bind_matched builder (patterns : Core.pattern list) places :
    Tree.operand option =
  let tested = ref [] in
  let branch_on value origin =
    match value with
    | Some left when Emitter.reaches builder ->
        tested := (left, Emitter.suspend_block builder, origin) :: !tested
    | _ -> ()
  in
  List.iter2 (fun pattern place -> test builder pattern place ~branch_on) patterns places;
  bind_matched ();
  List.fold_left
    (fun holds (left, enclosing, origin) ->
      let statements = Emitter.resume_block builder enclosing in
      match (holds, statements) with
      | None, _ -> None
      | Some (Tree.Immediate { value = Boolean true; _ }), [] -> Some left
      | Some _, _ ->
          Emitter.hold_choice builder Types.bool origin
            (Connective
               {
                 connective = And;
                 left = { statements = []; value = Some left };
                 right = { statements; value = holds };
               }))
    (Some (Immediate { value = Boolean true; type_ = Types.bool }))
    !tested

and match_patterns ?(covers = false) ?owned builder (patterns : Core.pattern list) scrutinees origin
    : Tree.operand option =
  let places = List.map fst scrutinees in
  let bind_matched patterns () =
    List.iter2
      (fun pattern (place, scrutinee_origin) -> bind ?owned builder pattern place ~scrutinee_origin)
      patterns scrutinees
  in
  let rec lower_alternatives = function
    | [] -> raise_bug "a pattern with no alternative"
    | [ patterns ] when covers ->
        bind_matched patterns ();
        Some (Tree.Immediate { value = Boolean true; type_ = Types.bool })
    | [ patterns ] ->
        lower_pattern_tests builder patterns places ~bind_matched:(bind_matched patterns)
    | patterns :: later ->
        let* left =
          lower_condition_block builder (fun () ->
              lower_pattern_tests builder patterns places ~bind_matched:(bind_matched patterns))
        in
        let right = Emitter.build_block builder (fun () -> lower_alternatives later) in
        Emitter.hold_choice builder Types.bool origin (Connective { connective = Or; left; right })
  in
  lower_alternatives (expand_patterns patterns)

and match_ ?final_return builder (node : Core.expression) scrutinees (arms : Core.arm list) :
    Tree.operand option =
  let origin = node.origin in
  let scrutinee_values, scrutinee_lends =
    Emitter.run_in_scrutinee_frame builder (fun () ->
        let* scrutinee_values =
          In_order.run builder
            (In_order.all
               (List.map
                  (fun (scrutinee : Core.operand) ->
                    In_order.map
                      (fun value -> (scrutinee, value))
                      (plan_operand builder Read scrutinee))
                  scrutinees))
        in
        Some
          (List.map
             (fun ((scrutinee : Core.operand), value) ->
               let origin = compute_operand_origin scrutinee in
               ( value,
                 ( lower_scrutinee_place builder value (compute_core_operand_type scrutinee) origin,
                   origin ) ))
             scrutinee_values))
  in
  let* scrutinee_values = scrutinee_values in
  let evaluated = List.map fst scrutinee_values in
  let scrutinee_places = List.map snd scrutinee_values in
  let result = allocate_value_local ?final_return builder node in
  let unmatched_ends = ref [] in
  let lower_case (arm : Core.arm) : Tree.case =
    let scope = Emitter.make_arm_scope ~scrutinee:scrutinee_lends in
    let tests, guard =
      Emitter.run_in_condition builder scope (fun () ->
          let tests =
            Emitter.build_block builder (fun () ->
                emit_statements builder !unmatched_ends;
                match_patterns builder arm.patterns scrutinee_places arm.origin)
          in
          let guard =
            Option.map
              (fun (guard : Core.expression) ->
                Emitter.build_block builder (fun () ->
                    let loans =
                      List.filter_map
                        (fun value ->
                          match value with
                          | Tree.Immediate _ -> None
                          | _ ->
                              Some
                                (Emitter.start_loan builder value Read Operand_evaluation arm.origin))
                        evaluated
                    in
                    let holds = lower_expression builder guard in
                    Emitter.end_loans builder loans arm.origin;
                    holds))
              arm.guard
          in
          (tests, guard))
    in
    unmatched_ends := Emitter.list_unmatched_ends scope ~scrutinee:scrutinee_lends arm.origin;
    let value =
      Emitter.build_block builder (fun () ->
          Emitter.run_in_guarded_block builder scope arm.origin (fun () ->
              match (lower_branch ?final_return builder arm.body ~enclosing:arm.origin, result) with
              | Some value, Some local ->
                  Emitter.assign builder (Emitter.make_local_place local) (Operand value) arm.origin;
                  Some
                    (Tree.Use { place = Emitter.make_local_place local; type_ = node.type_; origin })
              | Some _, None -> Some Emitter.unit_value
              | None, _ -> None))
    in
    { Tree.tests; guard; value }
  in
  let cases = List.map lower_case arms in
  lower_choice builder node (List.map (fun (case : Tree.case) -> case.value) cases) (Cases cases)

and allocate_value_local ?final_return builder (node : Core.expression) =
  if Option.is_some final_return || is_unit node.type_ || diverges node.type_ then None
  else Some (Emitter.allocate_temporary builder node.type_ node.origin)

and lower_block builder (body : Core.block) : Tree.operand option =
  List.iter (lower_statement builder) body.statements;
  match body.value with
  | Some value -> lower_expression builder value
  | None -> if Emitter.reaches builder then Some Emitter.unit_value else None

and lower_branch ?final_return builder (body : Core.block) ~enclosing : Tree.operand option =
  match final_return with
  | Some return_ ->
      lower_final_block builder body ~return_ ~enclosing;
      None
  | None -> lower_block builder body

and lower_final_block builder (body : Core.block) ~return_ ~enclosing =
  let lower_final (value : Core.expression) ~return_ =
    Emitter.run_in_statement builder value.origin (fun () ->
        Option.iter (return_ value.origin) (lower_expression ~final_return:return_ builder value))
  in
  match (body.value, List.rev body.statements) with
  | Some value, _ ->
      List.iter (lower_statement builder) body.statements;
      lower_final value ~return_
  | None, { kind = Evaluate ({ kind = If _ | Match _ | Block _; _ } as discarded); _ } :: earlier ->
      List.iter (lower_statement builder) (List.rev earlier);
      lower_final discarded ~return_:(fun origin _ -> return_ origin Emitter.unit_value)
  | None, _ ->
      List.iter (lower_statement builder) body.statements;
      if Emitter.reaches builder then
        return_ (compute_end_origin ~enclosing body) Emitter.unit_value

and compute_end_origin ~(enclosing : Core.origin) (body : Core.block) : Core.origin =
  match (body.value, List.rev body.statements) with
  | Some value, _ -> value.origin
  | None, last :: _ -> last.origin
  | None, [] -> enclosing

and lower_body builder (body : Core.block) ~returns ~origin =
  lower_final_block builder body ~enclosing:origin ~return_:(fun origin value ->
      Emitter.return_ builder (if returns then Some value else None) origin)

and lower_scrutinee builder (matched : Core.operand) : Tree.place option =
  match matched with
  | Place written -> lower_place builder written
  | Value value ->
      let* value = lower_expression builder value in
      let local =
        Emitter.allocate_temporary builder
          (compute_core_operand_type matched)
          (compute_operand_origin matched)
      in
      Emitter.assign builder (Emitter.make_local_place local) (Operand value)
        (compute_operand_origin matched);
      Some (Emitter.make_local_place local)

and lower_scrutinee_place builder (value : Tree.operand) type_ origin : Tree.place =
  match value with
  | Borrow { place; _ } -> place
  | Use { place = { root = Local local; projections = [] } as place; _ }
    when (Emitter.lookup_local_info builder local).kind = Temporary ->
      place
  | Use _ | Take _ | Immediate _ ->
      let local = Emitter.allocate_temporary builder type_ origin in
      Emitter.assign builder (Emitter.make_local_place local) (Operand value) origin;
      Emitter.make_local_place local

and test builder (pattern : Core.pattern) (scrutinee : Tree.place) ~branch_on =
  let origin = pattern.origin in
  let branch value = branch_on value origin in
  let read = Tree.Use { place = scrutinee; type_ = pattern.type_; origin = pattern.origin } in
  match pattern.kind with
  | Wildcard | Bind _ -> ()
  | Variant { variant; fields } ->
      branch (Emitter.hold builder Types.bool origin (Is_variant { place = scrutinee; variant }));
      List.iter
        (fun (field, inner) ->
          test builder inner (project scrutinee (Variant_field { variant; field })) ~branch_on)
        fields
  | Record fields ->
      List.iter
        (fun (field, inner) -> test builder inner (project scrutinee (Field field)) ~branch_on)
        fields
  | Literal value ->
      branch
        (Emitter.hold builder Types.bool origin
           (Compare
              { comparison = Equal; left = read; right = lower_pattern_constant pattern value }))
  | Range { start; stop; inclusive } ->
      branch
        (Emitter.hold builder Types.bool origin
           (Compare
              { comparison = Greater_equal; left = read; right = lower_range_bound pattern start }));
      branch
        (Emitter.hold builder Types.bool origin
           (Compare
              {
                comparison = (if inclusive then Less_equal else Less);
                left = read;
                right = lower_range_bound pattern stop;
              }))
  | Equal_to { value; equal } -> (
      match lower_callee builder equal with
      | Some callee when Emitter.reaches builder ->
          let local = Emitter.allocate_temporary builder Types.bool origin in
          Emitter.emit builder
            (Basic
               (Call
                  {
                    destination = Some (Emitter.make_local_place local);
                    call =
                      {
                        callee;
                        arguments =
                          [
                            {
                              mode = Read;
                              value =
                                Borrow
                                  {
                                    place = scrutinee;
                                    type_ = pattern.type_;
                                    mode = Read;
                                    origin = pattern.origin;
                                  };
                              function_ = None;
                            };
                            {
                              mode = Read;
                              value = lower_pattern_constant pattern value;
                              function_ = None;
                            };
                          ];
                        node = pattern.id;
                        origin = pattern.origin;
                      };
                  }))
            origin;
          branch
            (Some
               (Use
                  {
                    place = Emitter.make_local_place local;
                    type_ = Types.bool;
                    origin = pattern.origin;
                  }))
      | _ -> ())
  | Alternatives _ -> raise_bug "alternatives are expanded before they are tested"

and bind ?(owned = false) builder (pattern : Core.pattern) (scrutinee : Tree.place)
    ~scrutinee_origin =
  let bind = bind ~owned ~scrutinee_origin in
  match pattern.kind with
  | Wildcard when Walk.is_in_sequence scrutinee ->
      ignore
        (Emitter.hold_operand builder
           (Borrow
              { place = scrutinee; type_ = pattern.type_; mode = Read; origin = scrutinee_origin })
           pattern.type_ pattern.origin)
  | Wildcard | Literal _ | Range _ | Equal_to _ -> ()
  | Bind { local; mode; is_var; may_alias } ->
      let bound =
        Emitter.bind_source ~is_var builder local
          (if owned then Own else mode)
          pattern.type_ pattern.origin
      in
      if may_alias then Emitter.note_may_alias builder bound;
      (match mode with
      | (Read | Mut) when (not owned) && Emitter.reaches builder ->
          Emitter.note_bound_to_place builder bound
      | _ -> ());
      Emitter.emit builder (Basic (Live [ bound ])) pattern.origin;
      Emitter.assign builder (Emitter.make_local_place bound)
        (Operand
           (match mode with
           | Own -> Use { place = scrutinee; type_ = pattern.type_; origin = scrutinee_origin }
           | (Read | Mut) when owned ->
               Use { place = scrutinee; type_ = pattern.type_; origin = scrutinee_origin }
           | Read | Mut ->
               Borrow { place = scrutinee; type_ = pattern.type_; mode; origin = scrutinee_origin }))
        pattern.origin
  | Variant { variant; fields } ->
      List.iter
        (fun (field, inner) ->
          bind builder inner (project scrutinee (Variant_field { variant; field })))
        fields
  | Record fields ->
      List.iter (fun (field, inner) -> bind builder inner (project scrutinee (Field field))) fields
  | Alternatives _ -> raise_bug "alternatives are expanded before they are bound"

and expand_patterns (patterns : Core.pattern list) : Core.pattern list list =
  let rec expand (pattern : Core.pattern) : Core.pattern list =
    match pattern.kind with
    | Alternatives alternatives -> List.concat_map expand alternatives
    | Variant { variant; fields } ->
        List.map
          (fun fields -> { pattern with kind = Variant { variant; fields } })
          (expand_fields fields)
    | Record fields ->
        List.map (fun fields -> { pattern with kind = Record fields }) (expand_fields fields)
    | _ -> [ pattern ]
  and expand_fields fields =
    List.fold_right
      (fun (name, inner) rest ->
        List.concat_map
          (fun inner -> List.map (fun rest -> (name, inner) :: rest) rest)
          (expand inner))
      fields [ [] ]
  in
  List.fold_right
    (fun pattern rest ->
      List.concat_map (fun pattern -> List.map (fun rest -> pattern :: rest) rest) (expand pattern))
    patterns [ [] ]

and lower_statement builder (node : Core.statement) =
  let origin = node.origin in
  Emitter.run_in_statement builder origin (fun () ->
      match node.kind with
      | Let { pattern; value; else_ } -> (
          let scrutinee =
            if binds_var pattern then lower_scrutinee builder value
            else
              Emitter.run_extending_to_binding_scope builder (list_extended_temporaries value)
                (fun () -> lower_scrutinee builder value)
          in
          match (scrutinee, else_) with
          | None, _ -> ()
          | Some place, None ->
              ignore
                (match_patterns ~covers:true builder [ pattern ]
                   [ (place, compute_operand_origin value) ]
                   origin)
          | Some place, Some else_ ->
              let matches, bound =
                Emitter.run_deferring builder (fun () ->
                    lower_condition_block builder (fun () ->
                        match_patterns builder [ pattern ]
                          [ (place, compute_operand_origin value) ]
                          origin))
              in
              Option.iter
                (fun condition ->
                  let then_ = Emitter.build_block builder (fun () -> Some Emitter.unit_value) in
                  let else_ =
                    Emitter.build_block builder (fun () ->
                        ignore
                          (Emitter.run_in_scope builder origin (fun () -> lower_block builder else_));
                        Emitter.jump builder Unreachable origin;
                        None)
                  in
                  ignore
                    (Emitter.hold_choice builder Types.unit origin
                       (Conditional { condition; then_; else_ })))
                matches;
              List.iter (Emitter.register_binding builder) bound)
      | Evaluate value -> ignore (lower_expression builder value)
      | Assign { target; value = written; _ } -> (
          match lower_expression builder written with
          | Some value -> (
              let value =
                if runs_code target then Emitter.hold_operand builder value written.type_ origin
                else value
              in
              let loans =
                match value with
                | Immediate _ -> []
                | _ -> [ Emitter.start_loan builder value Read Operand_evaluation origin ]
              in
              let target = lower_place builder target in
              Emitter.end_loans builder loans origin;
              match target with
              | Some target -> Emitter.assign builder target (Operand value) origin
              | None -> ())
          | None -> ())
      | Compound_assign { target; operand = right; bound; value } -> (
          let mode : Language.Mode.t = match right with Place _ -> Read | Value _ -> Own in
          match lower_operand builder mode right with
          | None -> ()
          | Some right_value -> (
              let local =
                Emitter.allocate_local builder
                  (Source { local = bound; mode; is_var = false; is_binding = false })
                  (compute_core_operand_type right) (compute_operand_origin right)
              in
              Emitter.add_source builder bound local;
              Emitter.add_temporary builder local;
              Emitter.emit builder (Basic (Live [ local ])) origin;
              Emitter.assign builder (Emitter.make_local_place local) (Operand right_value) origin;
              let bound_value =
                match right_value with
                | Borrow _ ->
                    Tree.Borrow
                      {
                        place = Emitter.make_local_place local;
                        type_ = compute_core_operand_type right;
                        mode = Read;
                        origin;
                      }
                | _ ->
                    Use
                      {
                        place = Emitter.make_local_place local;
                        type_ = compute_core_operand_type right;
                        origin;
                      }
              in
              let loans =
                [ Emitter.start_loan builder bound_value Read Operand_evaluation origin ]
              in
              let target = lower_place builder target in
              Emitter.end_loans builder loans origin;
              match target with
              | None -> ()
              | Some target -> (
                  let updated =
                    Emitter.with_compound_target builder target (fun () ->
                        lower_expression builder value)
                  in
                  match updated with
                  | Some updated -> Emitter.assign builder target (Operand updated) origin
                  | None -> ())))
      | For { pattern; iteration; clauses; body; mode } -> (
          let loop =
            {
              Tree.node = node.id;
              clauses = lower_loop_clauses builder clauses;
              schedule = mode;
              origin;
              quantified = None;
            }
          in
          let each ~bind_part =
            let lower_iteration () =
              Emitter.run_in_scope builder origin (fun () ->
                  bind_part ();
                  ignore (lower_block builder body))
            in
            if mode = Concurrent then
              Emitter.run_in_task builder (Tree.Iteration { loop = node.id }) lower_iteration
            else lower_iteration ()
          in
          match iteration with
          | Integer_range { start; stop; inclusive } ->
              lower_range_loop builder ~origin ~pattern ~start ~stop ~inclusive
                ~loop:(fun () -> loop)
                ~each:(fun bind_part -> each ~bind_part)
          | Elements elements ->
              lower_elements_loop builder ~origin ~pattern ~elements
                ~loop:(fun () -> loop)
                ~each:(fun bind_part -> each ~bind_part)
          | Cursor { cursor; next; next_origin } ->
              lower_cursor_loop builder ~origin ~pattern ~cursor ~next ~next_origin
                ~loop:(fun () -> loop)
                ~each:(fun bind_part -> each ~bind_part))
      | While { condition = tested; clauses; body } ->
          let loop =
            {
              Tree.node = node.id;
              clauses = lower_loop_clauses builder clauses;
              schedule = Sequential;
              origin;
              quantified = None;
            }
          in
          let scope = Emitter.make_block_scope () in
          begin match lower_condition builder scope tested with
          | Some condition -> (
              let compared =
                if Core_walk.has_implicit_measure tested then
                  Some (find_compared tested condition.statements)
                else None
              in
              let body =
                Emitter.build_block builder (fun () ->
                    Emitter.run_in_loop builder (fun () ->
                        ignore
                          (Emitter.run_in_guarded_block builder scope tested.origin (fun () ->
                               lower_block builder body)));
                    if Emitter.reaches builder then Some Emitter.unit_value else None)
              in
              let failed =
                Emitter.build_block builder (fun () ->
                    emit_statements builder (Emitter.list_scope_ends scope tested.origin);
                    Some Emitter.unit_value)
              in
              Emitter.emit builder
                (While { loop; condition; body; failed = failed.statements; compared })
                origin;
              match condition.value with
              | Some (Immediate { value = Boolean true; _ }) when not (holds_break body) ->
                  Emitter.jump builder Unreachable origin
              | _ -> ())
          | None -> ()
          end
      | Parallel branches | Concurrent branches ->
          let concurrent = match node.kind with Concurrent _ -> true | _ -> false in
          let branches =
            List.mapi
              (fun index (branch : Core.statement) ->
                Emitter.build_block builder (fun () ->
                    if concurrent then
                      Emitter.run_in_task builder
                        (Tree.Branch { fork = node.id; index })
                        (fun () -> lower_statement builder branch)
                    else lower_statement builder branch;
                    if Emitter.reaches builder then Some Emitter.unit_value else None))
              branches
          in
          Emitter.start_group builder node.id origin;
          let exits = Emitter.take_group_exits builder node.id in
          Emitter.emit builder (Fork { fork = node.id; concurrent; branches; exits }) origin;
          if List.exists (fun (branch : Tree.block) -> branch.value = None) branches then
            Emitter.jump builder Unreachable origin
      | Proof proof ->
          Emitter.emit builder
            (Basic (Proof (of_proof ~entry_locals:(Emitter.entry_locals builder) ~origin proof)))
            origin
      | Assert { condition = { value; _ }; by = Some Evaluation } ->
          Emitter.emit builder (Basic (Evaluated_assert (of_expression value))) value.origin
      | Assert { condition = { value; executable = true }; by = None } -> (
          match lower_expression builder value with
          | Some condition -> Emitter.emit builder (Basic (Assert condition)) value.origin
          | None -> ())
      | Assert { condition = { value; executable = true }; by = Some Bit_vector } -> (
          let code = Emitter.build_block builder (fun () -> lower_expression builder value) in
          match code.value with
          | Some condition ->
              let names =
                List.sort_uniq compare
                  (List.filter_map
                     (fun (local, _) -> Emitter.find_source builder local)
                     (list_names value))
              in
              Emitter.emit builder (Assert_by_bit_vector { condition; names; code }) value.origin
          | None -> ())
      | Assert { condition = { value; executable = false }; by = (Some Bit_vector | None) as by } ->
          Emitter.emit builder
            (Basic
               (Ghost_assert
                  {
                    condition = lower_attached_formula builder value;
                    by_bit_vector = Option.is_some by;
                  }))
            origin
      | Yield { mode; part = written } -> (
          match lower_yielded builder mode written with
          | Some part -> Emitter.emit builder (Yield { mode; part }) origin
          | None -> ()))

and bind_or_match ?matched ?owned builder (pattern : Core.pattern) place ~origin =
  match matched with
  | Some matched ->
      matched := match_patterns ?owned builder [ pattern ] [ (place, pattern.origin) ] origin
  | None -> bind ?owned builder pattern place ~scrutinee_origin:pattern.origin

and lower_for_loop ?cursor_type ?(elements = ref None) ?matched builder ~origin
    ~(pattern : Core.pattern) ~iteration ~loop ~each =
  let part = Emitter.allocate_local builder Temporary pattern.type_ origin in
  let bindings = ref None in
  let body =
    Emitter.build_block builder (fun () ->
        Emitter.run_in_loop builder (fun () ->
            each (fun () ->
                bindings :=
                  Some
                    (Emitter.build_block builder (fun () ->
                         (match iteration with
                         | Tree.Pull { cursor; _ } ->
                             ignore
                               (Emitter.start_loan builder
                                  (Borrow
                                     {
                                       place = cursor;
                                       type_ = Option.value ~default:pattern.type_ cursor_type;
                                       mode = Read;
                                       origin;
                                     })
                                  Read Loop_body origin)
                         | Range _ -> ());
                         (match iteration with
                         | Range _ ->
                             bind_or_match ?matched ~owned:true builder pattern
                               (Emitter.make_local_place part) ~origin
                         | Pull _ ->
                             bind_or_match ?matched builder pattern (Emitter.make_local_place part)
                               ~origin);
                         Some Emitter.unit_value))));
        if Emitter.reaches builder then Some Emitter.unit_value else None)
  in
  let bindings =
    match !bindings with
    | Some bindings -> bindings
    | None -> raise_bug "a loop whose iterations bind no part"
  in
  let (loop : Tree.loop) = loop () in
  Emitter.start_group builder loop.node origin;
  let exits = Emitter.take_group_exits builder loop.node in
  Emitter.emit builder
    (For { loop; iteration; part; elements = !elements; bindings; body; exits })
    origin

and lower_range_loop ?matched builder ~origin ~pattern ~start:low ~stop:high ~inclusive ~loop ~each
    =
  match (lower_expression builder low, lower_expression builder high) with
  | Some start, Some stop ->
      let start = Emitter.hold_operand builder start low.type_ origin
      and stop = Emitter.hold_operand builder stop high.type_ origin in
      lower_for_loop ?matched builder ~origin ~pattern
        ~iteration:(Range { start; stop; inclusive })
        ~loop ~each
  | _ -> ()

and lower_elements_loop ?matched builder ~origin ~(pattern : Core.pattern)
    ~(elements : Core.elements) ~loop ~each =
  let { Core.count; position; element; lends } = elements in
  let counted =
    Emitter.build_block builder (fun () ->
        Option.map
          (fun stop -> Emitter.hold_operand builder stop count.type_ origin)
          (lower_expression builder count))
  in
  match counted.value with
  | Some stop ->
      let start = Tree.Immediate { value = Integer Z.zero; type_ = count.type_ } in
      let iterated = ref None in
      lower_for_loop ~elements:iterated builder ~origin ~pattern:position
        ~iteration:(Range { start; stop; inclusive = false })
        ~loop
        ~each:(fun bind_position ->
          each (fun () ->
              bind_position ();
              Option.iter
                (fun (place, (iterated_element : Tree.elements)) ->
                  iterated := Some iterated_element;
                  bind_or_match ?matched builder pattern place ~origin)
                (lower_loop_element builder element ~lends ~count:counted)))
  | None -> ()

and lower_loop_element builder (element : Core.place) ~lends ~count :
    (Tree.place * Tree.elements) option =
  match element with
  | Lent lending -> (
      let* part = lower_lent builder lending ~duration:Loop_body in
      match part.root with
      | Local local -> (
          match find_lent_place builder local with
          | Some collection -> Some (part, { Tree.element = Lent_by_call local; collection; count })
          | None -> raise_bug "a loop over elements whose collection no call borrows")
      | Constant _ | Literal _ -> raise_bug "a loop over elements that a constant lends")
  | Element { id; base; index = position; origin; _ } ->
      let* sequence = lower_place builder base in
      let* index = lower_expression builder position in
      ignore (Emitter.start_loan builder (make_borrow base sequence lends) lends Loop_body origin);
      let place =
        project sequence
          (Element { node = id; index; sequence = Core_walk.compute_place_type base; origin })
      in
      Some
        ( place,
          { Tree.element = Sequence_element { place; mode = lends }; collection = sequence; count }
        )
  | Local _ | Constant _ | Field _ | Range _ | Temporary _ ->
      raise_bug "a loop over elements that are neither lent by a call nor elements of a sequence"

and find_lent_place builder part =
  List.find_map
    (fun (statement : Tree.statement) ->
      match statement.kind with
      | Basic
          (Lend
             {
               part = lent;
               call = { arguments = { value = Borrow { place; _ } | Use { place; _ }; _ } :: _; _ };
             })
        when lent = part ->
          Some (Emitter.borrow_place builder place)
      | _ -> None)
    (Emitter.emitted builder)

and lower_cursor_loop builder ~origin ~pattern ~cursor ~next ~next_origin ~loop ~each =
  match lower_place builder cursor with
  | None -> ()
  | Some place_ ->
      let cursor_type = Core_walk.compute_place_type cursor in
      let cursor = place_ in
      Option.iter
        (fun next ->
          lower_for_loop ~cursor_type builder ~origin ~pattern
            ~iteration:(Pull { cursor; next; next_origin })
            ~loop ~each)
        (lower_callee builder next)

and lower_quantifier_loop builder (node : Core.expression) (quantifier : Language.Quantifier.t)
    (body : Core.expression) run =
  let origin = node.origin in
  let decides = Emitter.allocate_temporary builder Types.bool origin in
  let quantified = ref None in
  Emitter.assign builder
    (Emitter.make_local_place decides)
    (Operand (Immediate { value = Boolean (quantifier = Forall); type_ = Types.bool }))
    origin;
  let make_loop () =
    { Tree.node = node.id; clauses = []; schedule = Sequential; origin; quantified = !quantified }
  in
  let matched = ref None in
  let lower_element_decision () =
    match !matched with
    | Some (Tree.Immediate { value = Boolean true; _ }) -> lower_expression builder body
    | Some left ->
        let right = Emitter.build_block builder (fun () -> lower_expression builder body) in
        let connective : Language.Connective.t =
          match quantifier with Exists -> And | Forall -> Implies
        in
        Emitter.hold_choice builder Types.bool origin
          (Connective { connective; left = { statements = []; value = Some left }; right })
    | None -> None
  in
  run ~matched ~loop:make_loop ~each:(fun bind_part ->
      Emitter.run_in_scope builder origin (fun () ->
          bind_part ();
          Option.iter
            (fun holds ->
              quantified := Some { Tree.quantifier; decides };
              Emitter.assign builder (Emitter.make_local_place decides) (Operand holds) origin)
            (lower_element_decision ())));
  Some (Use { place = Emitter.make_local_place decides; type_ = Types.bool; origin })

and lower_quantified builder (node : Core.expression) (quantifier : Language.Quantifier.t)
    (binder : Core.binder) (body : Core.expression) =
  let origin = node.origin in
  let range, value_type =
    match binder with
    | Over_type { type_; _ } -> (Some (Tree.Over_type type_), type_)
    | Over_range { pattern; start; stop; inclusive } ->
        ( Option.map
            (fun (start, stop) -> Tree.Over_range { start; stop; inclusive })
            (evaluate_pair builder start stop),
          pattern.type_ )
    | Over_elements { elements; _ } ->
        ( Option.map
            (fun stop ->
              Tree.Over_range
                {
                  start = Immediate { value = Integer Z.zero; type_ = elements.count.type_ };
                  stop;
                  inclusive = false;
                })
            (lower_expression builder elements.count),
          elements.count.type_ )
  in
  let* range = range in
  let parameter, matches =
    match binder with
    | Over_type { local; type_ } ->
        ( Emitter.bind_source builder local Own type_ origin,
          {
            Tree.statements = [];
            value = Some (Immediate { value = Boolean true; type_ = Types.bool });
          } )
    | Over_range { pattern; _ } ->
        let parameter = Emitter.allocate_local builder Temporary value_type origin in
        ( parameter,
          Emitter.build_block builder (fun () ->
              match_patterns builder [ pattern ]
                [ (Emitter.make_local_place parameter, pattern.origin) ]
                origin) )
    | Over_elements { pattern; elements = { position; element; _ } } ->
        let parameter = Emitter.allocate_local builder Temporary value_type origin in
        ( parameter,
          Emitter.build_block builder (fun () ->
              bind ~owned:true builder position
                (Emitter.make_local_place parameter)
                ~scrutinee_origin:position.origin;
              let* element = lower_place builder element in
              match_patterns builder [ pattern ] [ (element, pattern.origin) ] origin) )
  in
  let body = Emitter.build_block builder (fun () -> lower_expression builder body) in
  Emitter.hold builder node.type_ origin
    (Specification (Quantified { quantifier; range; parameter; matches; body }))

and lower_lambda builder ~origin ~modifies (parameters : Core.pattern list)
    (captures : Core.capture list) (body : Core.block) =
  let inner = Emitter.make_lambda_builder builder in
  let capture_locals =
    List.map
      (fun (capture : Core.capture) ->
        let is_binding =
          match
            Option.map
              (Emitter.lookup_local_info builder)
              (Emitter.find_source builder capture.local)
          with
          | Some { kind = Source { is_binding; _ }; _ } -> is_binding
          | _ -> false
        in
        let local =
          Emitter.allocate_local inner
            (Source { local = capture.local; mode = Read; is_var = false; is_binding })
            capture.type_ origin
        in
        Emitter.add_source inner capture.local local;
        local)
      captures
  in
  let parameter_locals =
    List.map
      (fun (pattern : Core.pattern) ->
        match pattern.kind with
        | Bind { local; mode; is_var; _ } ->
            Emitter.bind_source ~is_var inner local mode pattern.type_ pattern.origin
        | _ -> Emitter.allocate_local inner Temporary pattern.type_ pattern.origin)
      parameters
  in
  let origin = compute_end_origin ~enclosing:origin body in
  Emitter.run_in_scope inner origin (fun () ->
      List.iter2
        (fun (pattern : Core.pattern) local ->
          match pattern.kind with
          | Bind _ -> ()
          | _ ->
              bind inner pattern (Emitter.make_local_place local) ~scrutinee_origin:pattern.origin)
        parameters parameter_locals;
      lower_body inner body ~returns:true ~origin);
  let rec compute_unconverted_type (value : Core.expression) =
    match value.kind with
    | Convert { conversion = To_integer; value = inner } -> compute_unconverted_type inner
    | _ -> value.type_
  in
  let body =
    Emitter.finish inner ~parameters:parameter_locals ~captures:capture_locals
      ~is_functional:(Core_walk.is_functional (fun visit -> Core_walk.walk_block visit body))
      ?value_type:(Option.map compute_unconverted_type body.value)
      ~modifies
  in
  Emitter.add_lambda builder body

and compute_block_type (body : Core.block) =
  match body.value with Some value -> value.type_ | None -> Types.unit

and of_proof ~entry_locals ~origin (written : Core.block) =
  let builder = Emitter.create ~is_specification:true ~entry_locals ~takes_free_locals:true () in
  let origin = compute_end_origin ~enclosing:origin written in
  Emitter.run_in_scope builder origin (fun () -> lower_body builder written ~returns:true ~origin);
  let body = Emitter.finish builder ~parameters:(Emitter.free_locals builder) in
  { body; lambdas = Emitter.lambdas builder }

and lower_free_formula ~entry_locals ~origin ~type_ (build : Emitter.t -> Tree.operand option) =
  let builder = Emitter.create ~is_specification:true ~entry_locals ~takes_free_locals:true () in
  Emitter.build_formula builder ~origin ~type_ (fun () ->
      let value = build builder in
      (Emitter.free_locals builder, value))

and of_specification ~entry_locals (written : Core.expression) =
  lower_free_formula ~entry_locals ~origin:written.origin ~type_:written.type_ (fun builder ->
      lower_expression builder written)

and of_law_statement ~entry_locals ~origin (written : Core.block) =
  lower_free_formula ~entry_locals ~origin ~type_:(compute_block_type written) (fun builder ->
      lower_block builder written)

and lower_attached_formula builder (written : Core.expression) =
  of_specification ~entry_locals:(Emitter.entry_locals builder) written

and lower_loop_clauses builder (clauses : Core.loop_clause Core.conditional list) :
    Tree.loop_clause list =
  let lower_bound : Core.bound -> Tree.bound = function
    | Order_of amount -> Order_of (lower_attached_formula builder amount)
    | At_most amount -> At_most (lower_attached_formula builder amount)
    | Exactly amount -> Exactly (lower_attached_formula builder amount)
  in
  List.map
    (fun ({ holds_when; clause } : Core.loop_clause Core.conditional) ->
      let lower_formula written = { (lower_attached_formula builder written) with holds_when } in
      match clause with
      | Core.Invariant invariant -> Tree.Invariant (lower_formula invariant)
      | Decreases measures -> Decreases (List.map lower_formula measures)
      | Cost { origin; amortized; resource; bound = written } ->
          Cost { origin; amortized; resource; bound = lower_bound written; holds_when })
    clauses

and build_expression_body (written : Core.expression) ~return =
  let builder = Emitter.create ~entry_locals:[] () in
  Emitter.run_in_scope builder written.origin (fun () ->
      Emitter.run_in_statement builder written.origin (fun () ->
          Option.iter (return builder) (lower_expression builder written)));
  let body = Emitter.finish builder ~parameters:[] in
  { Tree.body; lambdas = Emitter.lambdas builder }

and of_expression (written : Core.expression) =
  build_expression_body written ~return:(fun builder value ->
      Emitter.return_ builder (Some value) written.origin)

let compute_parameter_origin ~(enclosing : Core.origin) (parameter : Core.parameter) : Core.origin =
  match parameter.local with
  | Declared { origin = name; _ } -> Written name
  | Trait_parameter _ | Self | Synthetic _ -> enclosing

let of_clause ?(is_executable = false) ~(parameters : Core.parameter list)
    (written : Core.expression) =
  let builder =
    Emitter.create ~is_specification:(not is_executable)
      ~entry_locals:(List.map (fun (parameter : Core.parameter) -> parameter.local) parameters)
      ()
  in
  let locals =
    List.map
      (fun (parameter : Core.parameter) ->
        Emitter.bind_source builder parameter.local parameter.mode parameter.type_
          (compute_parameter_origin ~enclosing:written.origin parameter))
      parameters
  in
  Emitter.build_formula builder ~origin:written.origin ~type_:written.type_ (fun () ->
      (locals, lower_expression builder written))

let of_definition ~is_specification ~origin (definition : Core.definition) =
  let code =
    match definition with
    | Function { parameters; body = Some body; _ } -> Some (parameters, body, true)
    | Test (Some body) -> Some ([], body, false)
    | Law_proof { parameters; body = Some body } -> Some (parameters, body, false)
    | Function { body = None; _ }
    | Test None
    | Law_proof { body = None; _ }
    | Type _ | Trait _ | Constant _ | Empty ->
        None
  in
  Option.map
    (fun ((parameters : Core.parameter list), (body : Core.block), returns) ->
      let builder =
        Emitter.create ~is_specification
          ~entry_locals:(List.map (fun (parameter : Core.parameter) -> parameter.local) parameters)
          ()
      in
      let locals =
        List.map
          (fun (parameter : Core.parameter) ->
            Emitter.bind_source builder parameter.local parameter.mode parameter.type_
              (compute_parameter_origin ~enclosing:origin parameter))
          parameters
      in
      let origin = compute_end_origin ~enclosing:origin body in
      Emitter.run_in_scope builder origin (fun () -> lower_body builder body ~returns ~origin);
      { Tree.body = Emitter.finish builder ~parameters:locals; lambdas = Emitter.lambdas builder })
    code
