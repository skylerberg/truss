type execution = {
  called : Logic.term;
  arguments : Logic.term list;
  start : Query.mark;
  end_ : Query.mark;
  premises : Logic.term list;
  shown : Logic.term list;
  ended : (State.symbolic_state * Logic.term option) list;
}

type generalization = Application | Relation of (State.symbolic_state -> (int * Logic.term) list)

let symbol_of = function Logic.Symbol name | Logic.Apply (name, _) -> Some name | _ -> None

let make_lifting (symbolic_state : State.symbolic_state) (execution : execution) parameters =
  let declared_here = Query.list_declarations_since symbolic_state.query execution.start in
  let created_in_body = Query.is_made_between symbolic_state.query execution.start execution.end_ in
  let is_fresh_in_body name =
    match created_in_body name with
    | Some is_fresh -> is_fresh
    | None -> (
        match name with
        | Logic.Symbol.Lambda { definition; _ } ->
            Query.mentions_fresh_since symbolic_state.query execution.start definition
        | _ -> false)
  in
  let variables = List.map (fun (name, _) -> Logic.Symbol name) parameters in
  let replaced = Tables.Symbol_table.create 16 in
  let replace_symbol term replacement =
    Option.iter (fun name -> Tables.Symbol_table.replace replaced name replacement) (symbol_of term)
  in
  replace_symbol execution.called (Logic.Boolean true);
  List.iteri
    (fun index argument -> replace_symbol argument (List.nth variables index))
    execution.arguments;
  let lifted_functions = Tables.Symbol_table.create 8 in
  List.iter
    (function
      | Logic.Constant (name, sort)
        when (not (Tables.Symbol_table.mem replaced name)) && is_fresh_in_body name ->
          let lifted = Logic.Symbol.Lifted name in
          Query.declare symbolic_state.query
            (Logic.Function (lifted, List.map snd parameters, sort));
          Tables.Symbol_table.replace replaced name (Logic.Apply (lifted, variables))
      | Logic.Function (name, inputs, sort)
        when symbolic_state.binders <> []
             && (not (Tables.Symbol_table.mem replaced name))
             && is_fresh_in_body name ->
          let lifted = Logic.Symbol.Lifted name in
          Query.declare symbolic_state.query
            (Logic.Function (lifted, inputs @ List.map snd parameters, sort));
          Tables.Symbol_table.replace lifted_functions name lifted
      | _ -> ())
    declared_here;
  Logic.map_bottom_up (function
    | Logic.Symbol name as symbol ->
        Option.value (Tables.Symbol_table.find_opt replaced name) ~default:symbol
    | Logic.Apply (name, applied_arguments) as term -> (
        match Tables.Symbol_table.find_opt replaced name with
        | Some replacement -> replacement
        | None -> (
            match Tables.Symbol_table.find_opt lifted_functions name with
            | Some lifted -> Logic.Apply (lifted, applied_arguments @ variables)
            | None -> term))
    | term -> term)

let add_quantified_theorem (symbolic_state : State.symbolic_state) ~capture_free ~because stated =
  if symbolic_state.bound = [] || capture_free then
    Query.add_theorem symbolic_state.query ~because stated
  else
    match Facts.close_over_binders symbolic_state stated with
    | Some closed -> Query.add_theorem symbolic_state.query ~because closed
    | None -> ()

let generalize_lambda (symbolic_state : State.symbolic_state) ~capture_free
    (function_type : Types.function_type) term (execution : execution) generalization =
  let ({ inputs; changed; returned; entries; exits; result } : Callbacks.relation_variables) =
    Callbacks.make_relation_variables function_type ~label:"lambda"
      ~numbers:[ Query.take_fresh_number symbolic_state.query ]
  in
  let parameters =
    match generalization with
    | Application -> inputs
    | Relation _ -> inputs @ List.map snd changed @ returned
  in
  let lift = make_lifting symbolic_state execution parameters in
  let premise = lift (Logic.conjunction execution.premises) in
  let trigger, wrap, exited =
    match generalization with
    | Application ->
        let applied = Callbacks.apply_function function_type term entries in
        let exited =
          List.filter_map
            (fun ((exit_ : State.symbolic_state), value) ->
              Option.map
                (fun value ->
                  Logic.( ==> ) (lift exit_.condition) (Logic.equal applied (lift value)))
                value)
            execution.ended
        in
        (None, Logic.( ==> ) premise, exited)
    | Relation read_exits ->
        let holds = Callbacks.make_callback_ensures function_type term ~entries ~exits ~result in
        let exited =
          List.map
            (fun ((exit_ : State.symbolic_state), value) ->
              let finals = read_exits exit_ in
              let changed_values =
                List.filter_map
                  (fun (index, (name, _)) ->
                    Option.map
                      (fun final -> Logic.equal (Logic.Symbol name) (lift final))
                      (List.assoc_opt index finals))
                  changed
              in
              let result_value =
                match (returned, value) with
                | [ (name, _) ], Some value -> [ Logic.equal (Logic.Symbol name) (lift value) ]
                | _ -> []
              in
              Logic.( ==> ) (lift exit_.condition)
                (Logic.conjunction (changed_values @ result_value)))
            execution.ended
          @ [
              Logic.disjunction
                (List.map
                   (fun ((exit_ : State.symbolic_state), _) -> lift exit_.condition)
                   execution.ended);
            ]
        in
        ( Some [ holds ],
          (fun statement -> Logic.( ==> ) holds (Logic.( ==> ) premise statement)),
          exited )
  in
  List.iter
    (fun statement ->
      add_quantified_theorem symbolic_state ~capture_free ~because:Generalizes_an_execution
        (Logic.forall ?trigger (parameters, wrap statement)))
    (List.map lift execution.shown @ exited)

let bind_parameters (symbolic_state : State.symbolic_state) (code : Mir.body) terms =
  List.fold_left2
    (fun inside parameter term ->
      let info = code.locals.(parameter) in
      State.bind inside
        (Locals.make_key code.locals parameter)
        (Encoding.substitute_type inside info.type_)
        term)
    symbolic_state code.parameters terms

let run_lambda_body ?(enter = Fun.id) ?is_ghost (symbolic_state : State.symbolic_state)
    ~(lambdas : Mir.body array) (body : Mir.body) ~type_ =
  let inside =
    enter
      (State.enter_body ~remove_temporaries:true ?is_ghost ~available:Types.no_capabilities
         symbolic_state)
  in
  let exits =
    Facts.run_in_source symbolic_state (fun () ->
        symbolic_state.environment.run_body inside ~lambdas body)
  in
  match
    Kernel.join ~value_type:type_
      (List.rev_map
         (fun (exit_ : State.function_exit) -> (exit_.symbolic_state, exit_.returned))
         exits.returns)
  with
  | Some (returned, Some term) -> Some (State.copy_costs ~from:returned symbolic_state, term)
  | Some (_, None) | None -> None

let run_tree_body (symbolic_state : State.symbolic_state) ~lambdas body ~type_ =
  match run_lambda_body symbolic_state ~lambdas body ~type_ with
  | Some returned -> returned
  | None -> (symbolic_state, Encoding.arrive symbolic_state "unfinished" type_)

let run_nested_tree symbolic_state (nested : Mir.nested_tree) ~type_ =
  run_tree_body symbolic_state ~lambdas:nested.lambdas nested.body ~type_

let run_code ~obliges_witnesses (symbolic_state : State.symbolic_state) (code : Mir.t) ~type_ =
  let returned, term =
    run_tree_body
      (Ghost_state.enter ~obliges_witnesses symbolic_state code)
      ~lambdas:code.lambdas code.body ~type_
  in
  (State.with_ghost_functions returned symbolic_state.ghost_functions, term)

let list_captured_locals (written : State.lambda_code) =
  List.filter_map
    (fun capture ->
      match written.code.locals.(capture).kind with
      | Source { local; _ } -> Some local
      | Temporary | Lent _ -> None)
    written.code.captures

let canonicalize_definition parameter_renaming term =
  let count = ref 0 in
  let rec walk renamed = function
    | Logic.Symbol name -> (
        match List.assoc_opt name renamed with
        | Some other -> Logic.Symbol other
        | None -> Logic.Symbol name)
    | Logic.Forall (bound, trigger, body) ->
        let bound, renamed = rename renamed bound in
        Logic.Forall (bound, List.map (walk renamed) trigger, walk renamed body)
    | Logic.Exists (bound, body) ->
        let bound, renamed = rename renamed bound in
        Logic.Exists (bound, walk renamed body)
    | term -> Logic.map_children (walk renamed) term
  and rename renamed bound =
    List.fold_right
      (fun (name, sort) (bound, renamed) ->
        incr count;
        let other = Logic.Symbol.Variable { label = "binder"; numbers = [ !count ] } in
        ((other, sort) :: bound, (name, other) :: renamed))
      bound ([], renamed)
  in
  walk parameter_renaming term

let compute_range_clause (symbolic_state : State.symbolic_state)
    (function_type : Types.function_type) ~stated ~bound_names ~entries value_type =
  let value_type = Encoding.substitute_type symbolic_state value_type in
  if Types.list_value_ranges value_type = [] then Ok None
  else
    let inner = State.without_obligations (State.with_bound symbolic_state bound_names) in
    let inner_stated =
      Option.map
        (fun (source, (inside : State.symbolic_state), callback) ->
          (source, State.with_bound inside bound_names, callback))
        stated
    in
    let mark = Query.mark symbolic_state.query in
    let (are_valid, required), _ =
      Query.run_in_scope symbolic_state.query bound_names (fun () ->
          ( Logic.conjunction
              (List.map2
                 (fun (_, input) entry ->
                   Validity.make_validity inner ~assuming:true ~includes_ranges:true
                     (Encoding.substitute_type inner input)
                     entry)
                 function_type.parameters entries),
            Logic.conjunction (List.map snd (Callbacks.read_requires inner_stated entries)) ))
    in
    let domain = Logic.( &&& ) are_valid required in
    if Query.mentions_fresh_since symbolic_state.query mark domain then Error ()
    else Ok (Some (value_type, domain))

let find_lambda_definition (symbolic_state : State.symbolic_state)
    (function_type : Types.function_type) (written : State.lambda_code) ~stated =
  if not written.code.is_functional then None
  else
    let bound =
      Callbacks.make_input_variables function_type ~label:"parameter"
        ~numbers:[ List.length symbolic_state.bound ]
    in
    let bound_names = List.map fst bound in
    let entries = List.map (fun (name, _) -> Logic.Symbol name) bound in
    let explored, supposed = Facts.suppose symbolic_state "explored" in
    let mark = Query.mark symbolic_state.query in
    let evaluated =
      run_lambda_body
        ~enter:(fun inside -> bind_parameters inside written.code entries)
        (State.without_obligations
           (State.with_bound (State.with_result (State.stop_counting supposed) None) bound_names))
        ~lambdas:written.lambdas written.code
        ~type_:(Encoding.substitute_type symbolic_state function_type.return_type)
    in
    let quantified = List.map (fun (name, _, _) -> name) symbolic_state.binders in
    let enclosing_parameters =
      List.filter (fun name -> not (List.mem name quantified)) symbolic_state.bound
    in
    match evaluated with
    | Some (_, defined)
      when (not (Query.mentions_fresh_since symbolic_state.query mark defined))
           && not (Logic.mentions enclosing_parameters defined) -> (
        let defined = Logic.replace ~from:explored ~into:(Logic.Boolean true) defined in
        let range_clause =
          match written.code.value_type with
          | Some value_type ->
              compute_range_clause symbolic_state function_type ~stated ~bound_names ~entries
                value_type
          | None -> Ok None
        in
        match range_clause with
        | Error () -> None
        | Ok range_clause ->
            let named_by_position =
              List.mapi
                (fun index (_, sort) -> (Query.make_variable "parameter" ~numbers:[ index ], sort))
                bound
            in
            let parameter_renaming =
              List.map2
                (fun (name, _) (by_position, _) -> (name, by_position))
                bound named_by_position
            in
            let defined_by_position = canonicalize_definition parameter_renaming defined in
            let symbol =
              Logic.Symbol.Lambda { sorts = List.map snd bound; definition = defined_by_position }
            in
            let mentions_binder (name, _, _) = Logic.mentions [ name ] defined_by_position in
            let term =
              Facts.declare_value_symbol
                (State.filter_binders symbolic_state mentions_binder)
                symbol
                (Encoding.sort_of (Types.Function function_type))
            in
            Facts.add_theorem symbolic_state ~because:(Defines term)
              (Logic.forall
                 ( named_by_position,
                   Logic.equal
                     (Callbacks.apply_function function_type term
                        (List.map (fun (name, _) -> Logic.Symbol name) named_by_position))
                     defined_by_position ));
            Option.iter
              (fun (value_type, domain) ->
                let application = Callbacks.apply_function function_type term entries in
                Facts.assume symbolic_state
                  (Logic.forall
                     (bound, Logic.( ==> ) domain (Encoding.make_in_range value_type application))))
              range_clause;
            Some term)
    | Some _ | None -> None

let read_lambda ?(capture_free = false) (symbolic_state : State.symbolic_state)
    ~(site : Invocation.site) (written : State.lambda_code) ~stated =
  let location = Facts.locate symbolic_state site.origin in
  let ty = Encoding.substitute_type symbolic_state site.type_ in
  let function_type =
    match ty with
    | Types.Function function_type -> function_type
    | _ -> Facts.raise_bug "a lambda of type %s" (Types.show ty)
  in
  if List.length written.code.parameters <> List.length function_type.parameters then
    Facts.raise_bug "a lambda whose parameters do not match %s" (Types.show ty);
  let may_abort =
    Call_edges.body_may_abort
      {
        interface = symbolic_state.environment.lookups.interface;
        mir = symbolic_state.environment.lookups.mir;
      }
      symbolic_state.substitution ~lambdas:written.lambdas written.code
      ~may_abort:symbolic_state.environment.lookups.may_abort
  in
  if symbolic_state.makes_obligations && Types.states_no_allocation function_type.costs && may_abort
  then Obligations.reject symbolic_state location (May_not_return_under_no_allocation This_lambda);
  let states_application = Callbacks.is_in_the_logic function_type && not may_abort in
  let link_logic_value term =
    Option.iter
      (add_quantified_theorem symbolic_state ~capture_free ~because:Lemma)
      (Callbacks.find_logic_link function_type term)
  in
  let fast_definition =
    if (not symbolic_state.makes_obligations) && symbolic_state.spent = [] && states_application
    then find_lambda_definition symbolic_state function_type written ~stated
    else None
  in
  match fast_definition with
  | Some term ->
      link_logic_value term;
      (symbolic_state, term)
  | None ->
      let called, supposed = Facts.suppose symbolic_state "called" in
      let inside = State.with_result supposed None in
      let start = Query.mark symbolic_state.query in
      let arguments = Callbacks.declare_arguments inside function_type.parameters in
      List.iter
        (fun (_, required) -> Facts.assume inside required)
        (Callbacks.read_requires stated arguments);
      let counters, inside = Counters.enter_lambda inside function_type written.code in
      let modified_captures =
        List.filter_map
          (fun capture ->
            match written.code.locals.(capture).kind with
            | Source { local; mode = Mut; _ } ->
                Some
                  ( local,
                    Encoding.substitute_type symbolic_state written.code.locals.(capture).type_ )
            | Source _ | Temporary | Lent _ -> None)
          written.code.captures
      in
      let inside =
        List.fold_left
          (fun inside (local, capture_type) ->
            let entry = Encoding.arrive inside "capture" capture_type in
            Validity.assume_valid inside capture_type entry;
            State.update_local inside (Core_local local) entry)
          inside modified_captures
      in
      let mut_parameters =
        List.filter_map Fun.id
          (List.mapi
             (fun index (parameter, ((mode : Language.Mode.t), input)) ->
               match (mode, written.code.locals.(parameter).kind) with
               | Mut, Source { local; _ } ->
                   Some (index, local, Encoding.substitute_type symbolic_state input)
               | _ -> None)
             (List.combine written.code.parameters function_type.parameters))
      in
      let read_exits (exit_ : State.symbolic_state) =
        List.filter_map
          (fun (index, local, _) ->
            Option.map (fun term -> (index, term)) (Locals.find_opt (Core_local local) exit_.locals))
          mut_parameters
      in
      let body = Query.mark symbolic_state.query in
      let premises = Query.list_facts_since symbolic_state.query start in
      let available =
        Conditions.decide_available symbolic_state.environment.lookups
          ~current:symbolic_state.environment.current
          ~condition:symbolic_state.environment.condition function_type.uses
      in
      let body_state =
        bind_parameters
          (State.enter_body ~remove_temporaries:true ~available
             ~terminates:(not (Types.may_use (Built_in Run_forever) available))
             inside)
          written.code arguments
      in
      let returns =
        (symbolic_state.environment.run_body body_state ~lambdas:written.lambdas written.code)
          .returns
      in
      let exits = List.map (fun (exit_ : State.function_exit) -> exit_.symbolic_state) returns in
      let ended =
        List.map
          (fun (exit_ : State.function_exit) -> (exit_.symbolic_state, exit_.returned))
          returns
      in
      let output_type = Encoding.substitute_type symbolic_state function_type.return_type in
      List.iter
        (fun ((exit_ : State.symbolic_state), returned) ->
          Option.iter
            (fun term ->
              Validity.check_valid exit_ location output_type term ~deep:true ~moment:Lambda_result)
            returned;
          List.iter
            (fun (local, lent_type, moment) ->
              Option.iter
                (fun term -> Validity.check_valid exit_ location lent_type term ~deep:true ~moment)
                (Locals.find_opt (Core_local local) exit_.locals))
            (List.map
               (fun (_, local, input_type) ->
                 (local, input_type, Catalog.Prover.Lambda_mut_parameter))
               mut_parameters
            @ List.map
                (fun (local, capture_type) ->
                  (local, capture_type, Catalog.Prover.Lambda_modified_capture))
                modified_captures);
          let finals = read_exits exit_ in
          let exit_values =
            List.mapi
              (fun index argument -> Option.value (List.assoc_opt index finals) ~default:argument)
              arguments
          in
          let result =
            match returned with
            | Some result -> Some result
            | None when not (Callbacks.returns_value function_type) ->
                Some (Logic.Apply (Logic.Symbol.Unit, []))
            | None -> None
          in
          Option.iter
            (fun result ->
              List.iter
                (fun (promise, term) ->
                  Obligations.oblige exit_ location (Lambda_promise { promise }) term)
                (Callbacks.read_ensures stated ~entries:arguments ~exits:exit_values ~result))
            result)
        ended;
      let inferred_bounds =
        Counters.check_lambda_exits symbolic_state.query counters exits location ~type_:ty
          ~mark:body
      in
      let end_ = Query.mark symbolic_state.query in
      let shown = Query.list_facts_since symbolic_state.query body in
      let execution = { called; arguments; start; end_; premises; shown; ended } in
      let captures = list_captured_locals written in
      let term =
        let defined =
          if states_application && (symbolic_state.makes_obligations || symbolic_state.spent <> [])
          then find_lambda_definition symbolic_state function_type written ~stated
          else None
        in
        match defined with
        | Some term
          when not
                 (symbolic_state.makes_obligations
                 && Counters.has_another_cost symbolic_state.query term ~captures
                      ~bounds:inferred_bounds) ->
            term
        | Some _ | None ->
            let term = Encoding.arrive symbolic_state "lambda" ty in
            let mode = if states_application then Application else Relation read_exits in
            if modified_captures = [] then
              generalize_lambda symbolic_state ~capture_free function_type term execution mode;
            term
      in
      if states_application then link_logic_value term;
      Counters.note_lambda symbolic_state counters term ~captures ~bounds:inferred_bounds;
      (symbolic_state, term)

let translate_lambda (symbolic_state : State.symbolic_state) ~(site : Invocation.site)
    (written : State.lambda_code) ~stated =
  if
    symbolic_state.bound <> []
    && List.for_all
         (fun capture ->
           match Locals.find_opt (Core_local capture) symbolic_state.locals with
           | Some term -> not (Logic.mentions symbolic_state.bound term)
           | None -> false)
         (list_captured_locals written)
  then
    let _, term =
      read_lambda ~capture_free:true
        (State.outside_binders ~clear_binders:true symbolic_state)
        ~site written ~stated
    in
    (symbolic_state, term)
  else read_lambda symbolic_state ~site written ~stated

let make_passed_values (symbolic_state : State.symbolic_state) ~at (callee : Callee.t)
    (arguments : State.call_argument list) =
  let values =
    List.filter_map
      (function
        | State.Value_argument (passed : State.passed) -> Some (passed.position, passed.term)
        | Lambda_argument _ -> None)
      arguments
  in
  snd
    (List.fold_left_map
       (fun known -> function
         | State.Value_argument passed ->
             Callbacks.check_passed symbolic_state ~at
               ~havoc_modified:Intrinsics.havoc_modified_parts callee passed ~arguments:known;
             (known, passed)
         | Lambda_argument { position; mode; site; lambda = written } ->
             let _, term =
               translate_lambda symbolic_state ~site written
                 ~stated:(Callee.find_callback symbolic_state callee position ~known)
             in
             ( (position, term) :: known,
               {
                 State.position;
                 mode;
                 origin = Some site.origin;
                 passed_place = None;
                 type_ = Encoding.substitute_type symbolic_state site.type_;
                 term;
                 is_lent_capture = false;
               } ))
       values arguments)
