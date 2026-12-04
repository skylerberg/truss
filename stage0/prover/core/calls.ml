let name_term query ty term =
  let holds_call =
    Logic.exists_subterm (function
      | Logic.Apply ((Logic.Symbol.Function _ | Logic.Symbol.Limited _), _) -> true
      | _ -> false)
  in
  if not (holds_call term) then term
  else
    let symbol = Logic.Symbol.Named_term term in
    let named = Logic.Symbol symbol in
    Query.run_once query (Value_of symbol) (fun () ->
        Query.declare query (Logic.Constant (symbol, Encoding.sort_of ty));
        Query.define query named term);
    named

type applied = {
  symbolic_state : State.symbolic_state;
  result : Logic.term;
  end_lend : (State.symbolic_state -> Logic.term -> State.symbolic_state) option;
}

type havoc = {
  after : State.symbolic_state;
  written : (int * Logic.term) list;
  end_writes : State.symbolic_state -> unit;
}

let find_written havoc (passed : State.passed) =
  Option.value (List.assoc_opt passed.position havoc.written) ~default:passed.term

let havoc_mut (symbolic_state : State.symbolic_state) (values : State.passed list) ~list_modified =
  List.fold_left
    (fun havoc (passed : State.passed) ->
      let symbolic_state = havoc.after in
      match (passed.mode, passed.passed_place) with
      | Language.Mode.Mut, Some place ->
          let changed =
            Option.bind
              (if passed.is_lent_capture then None else list_modified passed.position)
              (Intrinsics.havoc_modified_parts symbolic_state passed.type_ passed.term)
          in
          let term =
            match changed with
            | Some term -> term
            | None -> Encoding.arrive symbolic_state "changed" passed.type_
          in
          let after, end_write = place.write symbolic_state term in
          {
            after;
            written = (passed.position, term) :: havoc.written;
            end_writes =
              (fun ended ->
                havoc.end_writes ended;
                end_write ended);
          }
      | _ -> havoc)
    { after = symbolic_state; written = []; end_writes = ignore }
    values

let find_lacked_capability (symbolic_state : State.symbolic_state) (callee : Callee.t) substitution
    (conditional : Mir.conditional_use) =
  List.find_opt
    (fun capability ->
      not
        (Obligations.is_available symbolic_state capability
        || Types.has_capability capability callee.uses))
    (List.map Types.find_base
       (Types.list_capabilities
          (Types.substitute_capabilities substitution
             (Types.make_capability_set [ conditional.capability ]))))

let oblige_preconditions (symbolic_state : State.symbolic_state) (callee : Callee.t)
    (contract : State.contract) ~location ~origin ~path ~substitution_of ~recursive_callee
    ~read_entry_state =
  Option.iter
    (fun recursive ->
      Termination.check_recursive_call symbolic_state location ~origin ~path contract.callee_clauses
        ~is_self_call:(Path.equal recursive symbolic_state.environment.node)
        ~callee_entry:(read_entry_state symbolic_state contract.callee_clauses))
    recursive_callee;
  let oblige_each (clauses : State.clauses) (entry : State.symbolic_state) requirements
      ~make_obligation =
    List.map
      (fun (requirement : Mir.requirement) ->
        let clause = requirement.clause in
        let _, term = Validity.read_specification entry clause in
        make_obligation clause
          ~cited:(clauses.callee.key, clause.origin)
          ~quoted:(Facts.quote clauses.callee clause.origin)
          term;
        term)
      requirements
  in
  let call : Catalog.Prover.call = { at = location; callee = Some path } in
  let precondition_clauses = Contracts.select_precondition_clauses contract in
  let required =
    if List.exists (Path.equal path) symbolic_state.callees_whose_requires_are_read then
      Logic.Boolean true
    else
      Logic.conjunction
        (oblige_each precondition_clauses
           (State.guard_requires (read_entry_state symbolic_state precondition_clauses) path)
           precondition_clauses.requires
           ~make_obligation:(fun (clause : Mir.formula) ~cited ~quoted term ->
             Obligations.oblige ~cited ~holds_when:clause.holds_when symbolic_state location
               (Precondition_may_fail { clause = quoted; call })
               term))
  in
  List.iter
    (fun conditional ->
      match
        find_lacked_capability symbolic_state callee
          (substitution_of contract.callee_clauses)
          conditional
      with
      | Some capability ->
          ignore
            (oblige_each contract.callee_clauses
               (read_entry_state symbolic_state contract.callee_clauses) conditional.unless
               ~make_obligation:(fun _ ~cited ~quoted term ->
                 Obligations.oblige ~cited symbolic_state location
                   (Precondition_may_use { capability; clause = quoted; call })
                   term))
      | None -> ())
    contract.callee_clauses.conditional_uses;
  required

type call = {
  at_call : State.symbolic_state;
  site : Invocation.site;
  callee : Callee.t;
  definition : Callee.definition;
  contract : State.contract;
  values : State.passed list;
  required : Logic.term;
  declared_result_type : Types.ty;
  result_type : Types.ty;
  may_abort : bool;
  is_recursive : bool;
}

type logic_application = {
  application : Contract_axioms.application;
  arguments : Logic.term list;
  is_on_bound_values : bool;
}

let list_arguments (values : State.passed list) =
  List.map (fun (passed : State.passed) -> (passed.position, passed.term)) values

let read_entry_state (definition : Callee.definition) (values : State.passed list)
    (base : State.symbolic_state) (clauses : State.clauses) =
  Contracts.make_entry_state base clauses ~arguments:(list_arguments values)
    ~substitution:(definition.substitution_of clauses)

let apply_logic_function (after : State.symbolic_state) (call : call) =
  let ({ path; type_arguments; substitution_of; _ } : Callee.definition) = call.definition in
  let parameters = call.contract.callee_clauses.parameters in
  let passed =
    List.filter_map
      (fun index ->
        List.find_opt (fun (passed : State.passed) -> passed.position = index) call.values)
      (List.init (List.length parameters) Fun.id)
  in
  if List.length passed <> List.length parameters then None
  else begin
    let sorts = List.map (fun (passed : State.passed) -> Encoding.sort_of passed.type_) passed
    and arguments = List.map (fun (passed : State.passed) -> passed.term) passed in
    let function_symbol =
      Contract_axioms.declare_function after.query ~path ~type_arguments ~sorts
        ~result_type:call.result_type
    in
    (match (path, parameters) with
    | Method { owner = Impl { trait; _ } as impl; name }, [ self ]
      when self.local = Self
           && Well_known.is_method Model_model (Method { owner = trait.path; name }) ->
        Models.rank_model after.environment after.query
          (Types.erase_views
             ((Interface.Impls.normalize after.environment.lookups.interface
                 ~list_bounds:after.environment.bounds)
                (Types.substitute (substitution_of call.contract.callee_clauses) self.type_)))
          ~model:call.result_type ~impl function_symbol
    | _ -> ());
    let is_on_bound_values = List.exists (Logic.mentions call.at_call.bound) arguments in
    Some
      {
        application =
          Contract_axioms.apply after ~path ~type_arguments ~sorts ~result_type:call.result_type
            ~arguments ~is_on_bound_values;
        arguments;
        is_on_bound_values;
      }
  end

let assume_changed_validity (after : State.symbolic_state) (values : State.passed list) ~changed
    ~left_valid =
  List.iter
    (fun (passed : State.passed) ->
      if passed.mode = Language.Mode.Mut then
        match List.assoc_opt passed.position changed with
        | Some term -> (
            match left_valid with
            | Some left ->
                Facts.assume after
                  (Logic.( ==> ) left
                     (Validity.make_validity after ~assuming:true passed.type_ term))
            | None -> Validity.assume_valid after passed.type_ term)
        | None -> ())
    values

let is_abstracted_trait_call (symbolic_state : State.symbolic_state)
    (definition : Callee.definition) =
  match (symbolic_state.environment.proven_laws, definition.trait_method) with
  | Some (proven_trait, proven_type), Some trait_method when symbolic_state.bound <> [] ->
      let is_same_type = Types.equal trait_method.self_type proven_type in
      let is_ordering =
        match trait_method.self_type with
        | Types.Named { path; _ } -> Well_known.is Ordering path
        | _ -> false
      in
      let is_supertrait_equal =
        Laws.is_assuming_law symbolic_state.query
        && Well_known.is Equal trait_method.trait.trait
        && (not is_ordering)
        && (not (Well_known.is Equal proven_trait.trait))
        && List.exists
             (fun (required : Types.trait_reference) -> Well_known.is Equal required.trait)
             (Interface.Properties.list_bound_closure symbolic_state.environment.lookups.interface
                ~self:proven_type proven_trait)
      in
      ((Path.equal trait_method.trait.trait proven_trait.trait && not is_same_type)
      || is_supertrait_equal)
      && Laws.can_assume_laws symbolic_state trait_method.trait trait_method.self_type
  | _ -> false

let enter_instantiation (symbolic_state : State.symbolic_state) (definition : Callee.definition) =
  if is_abstracted_trait_call symbolic_state definition then None
  else
    let size = ref 0 in
    List.iter
      (function
        | Types.Type argument ->
            ignore
              (Types.exists
                 (fun _ ->
                   incr size;
                   false)
                 argument)
        | Types.Value _ -> ())
      definition.type_arguments;
    let size = !size in
    if
      List.for_all
        (fun (outer, outer_size) -> (not (Path.equal definition.path outer)) || size < outer_size)
        symbolic_state.instantiating
    then
      Some
        (fun (entered : State.symbolic_state) ->
          State.guard_instantiation entered definition.path size)
    else None

let state_axiom (after : State.symbolic_state) (call : call) applied =
  let environment = call.at_call.environment in
  if
    (not call.may_abort)
    && not
         (Conditions.may_use_for_every_value environment.lookups ~current:environment.current
            ~condition:environment.condition (Built_in Panic) call.callee.uses)
  then
    Option.iter
      (fun { application; is_on_bound_values; _ } ->
        Contract_axioms.state_contract after application call.contract
          ~substitution_of:call.definition.substitution_of ~result_type:call.result_type
          ~group_member:call.callee.group_member ~is_on_bound_values)
      applied

let assume_ensures (call : call) ~(after : State.symbolic_state) ~changed ~applied ~result ~final
    is_kept =
  let arguments = list_arguments call.values in
  let proves_the_axiom_domain =
    List.for_all
      (fun conditional ->
        Option.is_some
          (find_lacked_capability call.at_call call.callee
             (call.definition.substitution_of call.contract.callee_clauses)
             conditional))
      call.contract.callee_clauses.conditional_uses
  in
  let is_in_axiom (clauses : State.clauses) (clause : Mir.formula) =
    match applied with
    | Some { application; _ } ->
        application.is_limited
        || proves_the_axiom_domain
           && Contract_axioms.states call.at_call.query application clauses clause
    | None -> false
  in
  let exits =
    List.map
      (fun (position, entry) ->
        (position, Option.value (List.assoc_opt position changed) ~default:entry))
      arguments
  in
  List.fold_left
    (fun defining_term (clauses : State.clauses) ->
      let ensures_state =
        Contracts.make_exit_state after clauses ~entries:arguments ~exits ~result:(Some result)
          ~substitution:(call.definition.substitution_of clauses)
      in
      let ensures_state =
        Option.fold ~none:ensures_state ~some:(State.with_final_result ensures_state) final
      in
      List.fold_left
        (fun defining_term (clause : Mir.formula) ->
          if is_kept clause && not (is_in_axiom clauses clause) then
            match Validity.read_specification ensures_state clause with
            | _, term when Query.mentions_hidden_field after.query term -> defining_term
            | _, term -> (
                Facts.assume after (Logic.( ==> ) call.required term);
                match (applied, defining_term) with
                | Some { application; _ }, None -> Contract_axioms.find_definition application term
                | (Some _ | None), _ -> defining_term)
          else defining_term)
        defining_term clauses.ensures)
    None
    (Contracts.list_clause_sets call.contract)

let spend (call : call) ~(before : State.symbolic_state) ~(after : State.symbolic_state) ~changed
    ~result ~final =
  Amounts.spend_contract_call ~before ~after call.site call.callee call.definition call.contract
    call.values ~changed ~result ~result_type:call.declared_result_type ~final
    ~is_recursive:call.is_recursive ~bind_state:(fun clauses ->
      State.with_result (read_entry_state call.definition call.values after clauses) (Some result))

let end_lend (call : call) ~applied ~result ~where_lent (ended : State.symbolic_state) final =
  let havoc =
    havoc_mut ended
      (List.filter (fun (passed : State.passed) -> passed.position = 0) call.values)
      ~list_modified:(Contracts.list_modified_parts ended.environment call.definition.path)
  in
  let after = havoc.after and written = List.rev havoc.written in
  let changed = written @ where_lent in
  assume_changed_validity after call.values ~changed:written
    ~left_valid:
      (Some (Validity.make_validity after ~assuming:false ~deep:true call.result_type final));
  Validity.check_valid after
    (Facts.locate call.at_call call.site.origin)
    call.result_type final ~deep:true ~moment:When_lend_ends;
  Option.iter
    (fun enter ->
      ignore
        (assume_ensures call ~after:(enter after) ~changed ~applied ~result ~final:(Some final)
           (fun clause -> not (Lending.holds_where_lent clause))))
    (enter_instantiation call.at_call call.definition);
  let after = spend call ~before:ended ~after ~changed ~result ~final:(Some final) in
  havoc.end_writes after;
  after

let call_contract (symbolic_state : State.symbolic_state) (site : Invocation.site)
    (callee : Callee.t) (definition : Callee.definition) (contract : State.contract)
    (values : State.passed list) ~recursive_callee =
  let is_logic_call =
    contract.is_logic_function && Facts.remove_panic callee.uses = Types.no_capabilities
  in
  let values =
    if is_logic_call then
      List.map
        (fun (passed : State.passed) ->
          if passed.mode = Language.Mode.Mut || Logic.mentions symbolic_state.bound passed.term then
            passed
          else { passed with term = name_term symbolic_state.query passed.type_ passed.term })
        values
    else values
  in
  let required =
    oblige_preconditions symbolic_state callee contract
      ~location:(Facts.locate symbolic_state site.origin)
      ~origin:site.origin ~path:definition.path ~substitution_of:definition.substitution_of
      ~recursive_callee
      ~read_entry_state:(read_entry_state definition values)
  in
  let declared_result_type = Encoding.substitute_declared_type symbolic_state site.type_ in
  let call =
    {
      at_call = symbolic_state;
      site;
      callee;
      definition;
      contract;
      values;
      required;
      declared_result_type;
      result_type = Types.erase_views declared_result_type;
      may_abort = Callee.may_abort symbolic_state.environment definition;
      is_recursive = Option.is_some recursive_callee;
    }
  in
  let is_unspecified_application = call.may_abort && symbolic_state.is_ghost in
  let havoc =
    havoc_mut symbolic_state values
      ~list_modified:(Contracts.list_modified_parts symbolic_state.environment definition.path)
  in
  let after = havoc.after and changed = List.rev havoc.written in
  let applied = if is_logic_call then apply_logic_function after call else None in
  let result =
    match applied with
    | Some { application; _ } -> application.term
    | None -> Encoding.arrive after "result" call.result_type
  in
  if is_unspecified_application then
    match result with
    | Logic.Apply (symbol, _) -> Query.note_withheld symbolic_state.query symbol definition.path
    | _ -> ()
  else Validity.assume_valid (State.restrict_unless_proven after required) call.result_type result;
  assume_changed_validity after values ~changed ~left_valid:None;
  let defining_term =
    Option.bind (enter_instantiation symbolic_state definition) (fun enter ->
        state_axiom (enter after) call applied;
        if is_unspecified_application then None
        else
          let assume = assume_ensures call ~after:(enter after) ~changed ~applied ~result in
          match contract.result_kind with
          | `Lends -> (
              let where_lent = assume ~final:(Some result) Lending.holds_where_lent in
              let at_lend_end =
                assume ~final:(Some result) (fun clause -> not (Lending.holds_where_lent clause))
              in
              match where_lent with Some _ -> where_lent | None -> at_lend_end)
          | `Returns -> assume ~final:None (fun _ -> true))
  in
  if not is_unspecified_application then
    Option.iter
      (fun { application; arguments; _ } ->
        Contract_axioms.assume_can_call after application ~arguments)
      applied;
  let returned = Option.value defining_term ~default:result in
  match (contract.result_kind, callee.is_lending) with
  | `Lends, true ->
      havoc.end_writes after;
      {
        symbolic_state = after;
        result = returned;
        end_lend =
          Some
            (end_lend call ~applied ~result
               ~where_lent:(List.filter (fun (position, _) -> position <> 0) changed));
      }
  | (`Lends | `Returns), _ ->
      let after = spend call ~before:symbolic_state ~after ~changed ~result ~final:None in
      havoc.end_writes after;
      { symbolic_state = after; result = returned; end_lend = None }

type modelled =
  | By_contract of applied
  | Without_contract of (State.symbolic_state * Logic.term) option
  | Lent_without_contract of applied

let havoc_whole_arguments symbolic_state values =
  havoc_mut symbolic_state values ~list_modified:(fun _ -> None)

let call_definition_without_a_contract (symbolic_state : State.symbolic_state) location
    (callee : Callee.t) (definition : Callee.definition) (values : State.passed list) ~result_type =
  let list_modified = Contracts.list_modified_parts symbolic_state.environment definition.path in
  let havoc_and_spend symbolic_state =
    let havoc = havoc_mut symbolic_state values ~list_modified in
    let symbolic_state = Amounts.spend_call_without_a_contract havoc.after callee values in
    havoc.end_writes symbolic_state;
    symbolic_state
  in
  match callee.is_lending with
  | true ->
      let symbolic_state = (havoc_mut symbolic_state values ~list_modified).after in
      Lent_without_contract
        {
          symbolic_state;
          result = Encoding.arrive symbolic_state "result" result_type;
          end_lend =
            Some
              (fun ended final ->
                Validity.check_valid ended location result_type final ~deep:true
                  ~moment:When_lend_ends;
                havoc_and_spend ended);
        }
  | false ->
      let symbolic_state = havoc_and_spend symbolic_state in
      Without_contract (Some (symbolic_state, Encoding.arrive symbolic_state "result" result_type))

let find_compiler_given_result (symbolic_state : State.symbolic_state)
    ({ trait; self_type; evidence; name } : Callee.trait_method) (values : State.passed list) =
  let operands = List.map (fun (passed : State.passed) -> passed.term) values in
  let method_ = Well_known.find_method (Path.Method { owner = trait.trait; name }) in
  match (method_, evidence, operands) with
  | ( Some
        ( Fixed_width_integer_minimum_value | Fixed_width_integer_maximum_value
        | Fixed_width_integer_bit_width ),
      _,
      [] )
    when Types.find_integer_bits self_type <> None ->
      Some
        (Without_contract
           (match
              (method_, Types.find_integer_range self_type, Types.find_integer_bits self_type)
            with
           | Some Fixed_width_integer_minimum_value, Some (low, _), _ ->
               Some (symbolic_state, Logic.Integer low)
           | Some Fixed_width_integer_maximum_value, Some (_, high), _ ->
               Some (symbolic_state, Logic.Integer high)
           | Some Fixed_width_integer_bit_width, _, Some (bits, _) ->
               Some (symbolic_state, Logic.int bits)
           | _ -> None))
  | Some Equal_equal, _, [ left; right ]
    when Encoding.is_equality_identity symbolic_state.environment self_type ->
      Some (Without_contract (Some (symbolic_state, Logic.equal left right)))
  | Some Equal_equal, _, [ left; right ]
    when match Types.erase_views self_type with Types.Tuple _ -> true | _ -> false ->
      Some
        (Without_contract
           (Some (symbolic_state, Operations.make_equality symbolic_state self_type left right)))
  | _ -> None

let call_function_value (symbolic_state : State.symbolic_state) (site : Invocation.site) ~through
    (values : State.passed list) ~result_type ~declared_result_type =
  let function_type, called =
    match through with
    | Some (Types.Function function_type, called) -> (function_type, called)
    | Some _ | None -> Facts.raise_bug "a call through a value that is not a function"
  in
  let location = Facts.locate symbolic_state site.origin in
  let inputs = List.filter (fun (passed : State.passed) -> not passed.is_lent_capture) values in
  let entries = List.map (fun (passed : State.passed) -> passed.term) inputs in
  let is_defined = Callbacks.oblige_requires symbolic_state site called entries in
  let before = symbolic_state in
  let havoc =
    havoc_mut symbolic_state values
      ~list_modified:(Types.list_function_modified_parts function_type)
  in
  let symbolic_state = havoc.after in
  let result =
    if Callbacks.is_in_the_logic function_type then begin
      let term = Callbacks.apply_function function_type called entries in
      Facts.assume
        (State.restrict_unless_proven symbolic_state is_defined)
        (Encoding.make_in_range result_type term);
      term
    end
    else Encoding.arrive symbolic_state "result" result_type
  in
  let is_unspecified_application =
    symbolic_state.is_ghost && not (Types.never_allocates function_type)
  in
  if not is_unspecified_application then
    Validity.assume_valid
      (State.restrict_unless_proven symbolic_state is_defined)
      result_type result;
  let symbolic_state =
    Amounts.spend_indirect_call ~before ~after:symbolic_state ~location function_type called values
      ~changed:(List.rev havoc.written) ~result_type:declared_result_type ~result
  in
  if not is_unspecified_application then
    Callbacks.assume_returned
      (State.restrict_unless_proven symbolic_state is_defined)
      function_type called ~entries
      ~exits:(List.map (find_written havoc) inputs)
      ~result;
  List.iter
    (fun (passed : State.passed) ->
      Option.iter
        (Validity.assume_valid symbolic_state passed.type_)
        (List.assoc_opt passed.position havoc.written))
    values;
  havoc.end_writes symbolic_state;
  (symbolic_state, result)

let call_intrinsic (symbolic_state : State.symbolic_state) ~(site : Invocation.site) operation
    type_arguments (values : State.passed list) ~result_type ~declared_result_type =
  let havoc =
    match (operation : Intrinsic.operation) with
    | Buffer Storage_at -> { after = symbolic_state; written = []; end_writes = ignore }
    | Scalar _ | Buffer _ | Runtime _ -> havoc_whole_arguments symbolic_state values
  in
  let symbolic_state = havoc.after in
  let changed = List.map (find_written havoc) values in
  let types =
    List.filter_map
      (function Types.Type ty -> Some (Encoding.substitute_type symbolic_state ty) | _ -> None)
      type_arguments
  in
  let result =
    Intrinsics.translate_intrinsic symbolic_state ~site operation types values ~changed result_type
  in
  let symbolic_state =
    Amounts.spend_intrinsic symbolic_state operation values ~changed:(List.rev havoc.written)
      ~result_type:declared_result_type ~result
  in
  havoc.end_writes symbolic_state;
  (symbolic_state, result)

let apply_lend (symbolic_state : State.symbolic_state) (site : Invocation.site) (callee : Callee.t)
    ~through (values : State.passed list) =
  let location = Facts.locate symbolic_state site.origin in
  Obligations.check_ruled_out_uses symbolic_state site.origin callee.uses;
  let declared_result_type = Encoding.substitute_declared_type symbolic_state site.type_ in
  let result_type = Types.erase_views declared_result_type in
  (match callee.target with
  | Intrinsic _ -> ()
  | Definition _ | Function_value ->
      List.iter
        (fun (passed : State.passed) ->
          Validity.check_valid symbolic_state location passed.type_ passed.term ~deep:true
            ~moment:(When_passed { at = location; callee = None }))
        values);
  let recursive_callee =
    Termination.find_recursive_callee symbolic_state location callee.group_member
  in
  let call_definition (definition : Callee.definition) =
    match definition.contract with
    | Some contract ->
        By_contract
          (call_contract ~recursive_callee symbolic_state site callee definition contract values)
    | None ->
        call_definition_without_a_contract symbolic_state location callee definition values
          ~result_type
  in
  let modelled =
    match callee.target with
    | Definition ({ trait_method = Some trait_method; _ } as definition) ->
        let result =
          match find_compiler_given_result symbolic_state trait_method values with
          | Some given -> given
          | None -> call_definition definition
        in
        Laws.assume_laws symbolic_state trait_method.trait trait_method.self_type
          ~method_name:trait_method.name;
        result
    | Definition definition -> call_definition definition
    | Function_value ->
        Without_contract
          (Some
             (call_function_value symbolic_state site ~through values ~result_type
                ~declared_result_type))
    | Intrinsic { operation; type_arguments } ->
        Without_contract
          (Some
             (call_intrinsic symbolic_state ~site operation type_arguments values ~result_type
                ~declared_result_type))
  in
  match modelled with
  | By_contract applied -> Some applied
  | Without_contract returned ->
      Termination.reject_uncompared_recursion symbolic_state location recursive_callee;
      Option.map
        (fun (symbolic_state, result) -> { symbolic_state; result; end_lend = None })
        returned
  | Lent_without_contract applied ->
      Termination.reject_uncompared_recursion symbolic_state location recursive_callee;
      Some applied

let apply_call (symbolic_state : State.symbolic_state) site callee ~through values =
  Option.map
    (fun { symbolic_state; result; _ } -> (symbolic_state, result))
    (apply_lend symbolic_state site callee ~through values)
