type trait_method = {
  trait : Types.trait_reference;
  name : string;
  receiver : Path.receiver;
  self_type : Types.ty;
  evidence : Types.evidence;
}

type definition = {
  path : Path.t;
  contract : State.contract option;
  substitution_of : State.clauses -> Types.substitution;
  type_arguments : Types.argument list;
  declaration : Path.t;
  declaration_substitution : Types.substitution;
  trait_method : trait_method option;
  capability_method : (Path.t * string) option;
}

type target =
  | Definition of definition
  | Function_value
  | Intrinsic of { operation : Intrinsic.operation; type_arguments : Types.argument list }

type t = {
  target : target;
  group_member : Path.t option;
  lends : Language.Mode.t option;
  uses : Types.capability_set;
}

let substitute_arguments (frame : State.frame) arguments =
  List.map
    (fun argument ->
      match Types.substitute_argument_erased frame.substitution argument with
      | Types.Type ty -> Types.Type (Encoding.substitute_type frame ty)
      | other -> other)
    arguments

let bind_generics (environment : State.environment) path (instantiation : Types.instantiation)
    ~fixed =
  let generics, capability_parameters =
    match Contracts.read_signature environment path with
    | Some (signature : Types.signature) ->
        ( List.map (fun (generic : Types.generic) -> generic.generic) signature.generics,
          signature.capability_parameters )
    | None -> ([], [])
  in
  let rec bind_remaining substitution parameters arguments =
    match (parameters, arguments) with
    | parameter :: parameters, argument :: arguments ->
        bind_remaining (Types.bind_argument parameter argument substitution) parameters arguments
    | _ -> substitution
  in
  Types.combine_substitutions
    (bind_remaining fixed
       (List.filter
          (fun parameter -> Option.is_none (Types.find_argument parameter fixed))
          generics)
       instantiation.type_arguments)
    (Types.make_capability_substitution capability_parameters instantiation.capability_arguments)

let add_restated_clauses (environment : State.environment) (method_ : trait_method) instantiation
    (contract : State.contract) =
  {
    contract with
    restated_clauses =
      List.map
        (fun ((subtrait : Types.trait_reference), (clauses : State.clauses)) ->
          {
            clauses with
            bindings =
              bind_generics environment
                (Path.Method
                   { owner = subtrait.trait; name = method_.name; receiver = method_.receiver })
                instantiation
                ~fixed:
                  (Contracts.make_trait_substitution environment.lookups subtrait method_.self_type);
          })
        (Contracts.list_restated_clauses environment
           ~packages:(Operations.list_impl_packages environment method_.self_type)
           ~self_type:method_.self_type method_.trait method_.name method_.receiver);
  }

let bind_clauses substitution_of (clauses : State.clauses) =
  Types.combine_substitutions (substitution_of clauses) clauses.bindings

let rec resolve_target (frame : State.frame) (written : _ Core.target) =
  let substitute_instantiation (instantiation : Types.instantiation) : Types.instantiation =
    {
      type_arguments = substitute_arguments frame instantiation.type_arguments;
      capability_arguments =
        List.map
          (fun (name, argument) ->
            (name, Types.substitute_capabilities frame.substitution argument))
          instantiation.capability_arguments;
    }
  in
  match written with
  | Function { path; instantiation } ->
      let instantiation = substitute_instantiation instantiation in
      let substitution =
        bind_generics frame.environment path instantiation ~fixed:Types.no_substitution
      in
      Definition
        {
          path;
          contract = Contracts.find_function_contract frame.environment path;
          substitution_of = bind_clauses (fun _ -> substitution);
          type_arguments = instantiation.type_arguments;
          declaration = path;
          declaration_substitution = substitution;
          trait_method = None;
          capability_method = None;
        }
  | Trait_method { trait; name; receiver; evidence; self_type; instantiation } ->
      let instantiation = substitute_instantiation instantiation in
      let evidence =
        Interface.Impls.resolve_evidence frame.environment.lookups.interface frame.substitution
          ~self_type ~trait evidence
      in
      let method_ =
        {
          trait = { trait with trait_arguments = substitute_arguments frame trait.trait_arguments };
          name;
          receiver;
          self_type = Encoding.substitute_type frame self_type;
          evidence;
        }
      in
      let declaration = Path.Method { owner = trait.trait; name; receiver } in
      let declaration_substitution =
        bind_generics frame.environment declaration instantiation
          ~fixed:
            (Contracts.make_trait_substitution frame.environment.lookups method_.trait
               method_.self_type)
      in
      let path, substitution =
        match evidence with
        | Impl { impl; substitution } | Derived_for_view { viewed = impl; substitution } ->
            let path = Path.Method { owner = impl; name; receiver } in
            (path, bind_generics frame.environment path instantiation ~fixed:substitution)
        | Bound -> (declaration, declaration_substitution)
      in
      Definition
        {
          path;
          contract =
            Option.map
              (add_restated_clauses frame.environment method_ instantiation)
              (Contracts.find_method_contract frame.environment method_.trait name receiver evidence);
          substitution_of =
            bind_clauses (fun clauses ->
                if clauses.inherited then declaration_substitution else substitution);
          type_arguments =
            Facts.list_method_type_arguments method_.trait ~self_type:method_.self_type
              instantiation.type_arguments;
          declaration;
          declaration_substitution;
          trait_method = Some method_;
          capability_method = None;
        }
  | Capability_method { capability; name } ->
      let path = Path.make_capability_method capability name in
      Definition
        {
          path;
          contract = Contracts.find_capability_contract frame.environment capability name;
          substitution_of = bind_clauses (fun _ -> Types.no_substitution);
          type_arguments = [];
          declaration = path;
          declaration_substitution = Types.no_substitution;
          trait_method = None;
          capability_method = Some (capability, name);
        }
  | Indirect _ -> Function_value
  | Intrinsic { operation; type_arguments } when Intrinsic.has_contract operation ->
      let path = Intrinsic.make_contract_path operation in
      if Option.is_none (Contracts.find_callee_clauses frame.environment path) then
        Facts.raise_bug "`%s` has no contract in `standard.intrinsic_contracts`"
          (Intrinsic.show_operation operation);
      resolve_target frame
        (Function { path; instantiation = { type_arguments; capability_arguments = [] } })
  | Intrinsic { operation; type_arguments } -> Intrinsic { operation; type_arguments }

let keep_holding_clauses (frame : State.frame) (definition : definition) =
  let keep clauses =
    Conditions.keep_holding frame.environment frame.query
      ~substitution:(definition.substitution_of clauses)
      clauses
  in
  {
    definition with
    contract =
      Option.map
        (fun (contract : State.contract) ->
          {
            contract with
            callee_clauses = keep contract.callee_clauses;
            trait_clauses = Option.map keep contract.trait_clauses;
            restated_clauses = List.map keep contract.restated_clauses;
          })
        definition.contract;
  }

let resolve (frame : State.frame) written ~lends ~uses =
  {
    target =
      (match resolve_target frame written with
      | Definition definition -> Definition (keep_holding_clauses frame definition)
      | (Function_value | Intrinsic _) as target -> target);
    group_member = Cycles.find_group_member frame written;
    lends;
    uses;
  }

let has_method_cost (environment : State.environment) (definition : definition) =
  match definition.trait_method with
  | Some { evidence = Bound; _ } -> true
  | Some { evidence = Impl _ | Derived_for_view _; _ } -> (
      match Contracts.read_signature environment definition.path with
      | Some (signature : Types.signature) -> Types.terminates signature.uses
      | None -> true)
  | None -> false

let may_abort (environment : State.environment) (definition : definition) =
  environment.lookups.may_abort definition.path
  || Option.is_some definition.trait_method
     && Path.equal definition.path definition.declaration
     && not
          (Types.states_no_allocation
             (match Contracts.read_signature environment definition.declaration with
             | Some signature -> signature.costs
             | None -> []))

let is_update_step (environment : State.environment) (callee : t) =
  match callee.target with
  | Definition { path; trait_method = None; capability_method = None; _ } -> (
      match Contracts.read_signature environment path with
      | Some signature -> signature.is_update_step
      | None -> false)
  | Definition _ | Function_value | Intrinsic _ -> false

let find_parameter_type (environment : State.environment) (callee : t) index =
  match callee.target with
  | Definition { declaration; declaration_substitution; _ } ->
      Option.bind (Contracts.read_signature environment declaration)
        (fun (signature : Types.signature) ->
          let types =
            (match signature.receiver with Some (_, ty) -> [ ty ] | None -> [])
            @ List.map (fun (info : Types.parameter_info) -> info.type_) signature.parameters
          in
          Option.map (Types.substitute_erased declaration_substitution) (List.nth_opt types index))
  | Function_value | Intrinsic _ -> None

let find_callback (frame : State.frame) (callee : t) position ~known =
  match callee.target with
  | Definition { declaration; declaration_substitution; _ } ->
      Option.bind (Contracts.find_callee_clauses frame.environment declaration)
        (fun (clauses : State.clauses) ->
          Option.map
            (fun callback ->
              ( clauses.callee,
                Contracts.make_entry_frame frame clauses ~arguments:known
                  ~substitution:declaration_substitution,
                callback ))
            (List.assoc_opt position clauses.callbacks))
  | Function_value | Intrinsic _ -> None
