type trait_method = {
  trait : Types.trait_reference;
  name : string;
  self_type : Types.ty;
  evidence : Types.evidence;
}

type definition = {
  path : Path.t;
  contract : Contracts.contract option;
  substitution_of : Contracts.clauses -> Types.substitution;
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

type t = { target : target; lends : Language.Mode.t option; uses : Types.capability_set }

let substitute_arguments (env : Env.t) substitution arguments =
  List.map
    (fun argument ->
      match Types.substitute_argument_erased substitution argument with
      | Types.Type ty -> Types.Type (Encoding.substitute_type env substitution ty)
      | other -> other)
    arguments

let bind_generics (env : Env.t) path (instantiation : Types.instantiation) ~fixed =
  let generics, capability_parameters =
    match Env.read_signature env path with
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

let add_restated_clauses (env : Env.t) (method_ : trait_method) instantiation
    (contract : Contracts.contract) =
  {
    contract with
    restated_clauses =
      List.map
        (fun ((subtrait : Types.trait_reference), (clauses : Contracts.clauses)) ->
          {
            clauses with
            bindings =
              bind_generics env
                (Path.Method { owner = subtrait.trait; name = method_.name })
                instantiation
                ~fixed:(Contracts.make_trait_substitution env.lookups subtrait method_.self_type);
          })
        (Contracts.list_restated_clauses env
           ~packages:(Contracts.list_impl_packages env method_.self_type)
           ~self_type:method_.self_type method_.trait method_.name);
  }

let bind_clauses substitution_of (clauses : Contracts.clauses) =
  Types.combine_substitutions (substitution_of clauses) clauses.bindings

let rec resolve_target (env : Env.t) substitution (written : _ Core.target) =
  let substitute_instantiation (instantiation : Types.instantiation) : Types.instantiation =
    {
      type_arguments = substitute_arguments env substitution instantiation.type_arguments;
      capability_arguments =
        List.map
          (fun (name, argument) -> (name, Types.substitute_capabilities substitution argument))
          instantiation.capability_arguments;
    }
  in
  match written with
  | Function { path; instantiation } ->
      let instantiation = substitute_instantiation instantiation in
      let callee_substitution = bind_generics env path instantiation ~fixed:Types.no_substitution in
      Definition
        {
          path;
          contract = Contracts.find_function_contract env path;
          substitution_of = bind_clauses (fun _ -> callee_substitution);
          type_arguments = instantiation.type_arguments;
          declaration = path;
          declaration_substitution = callee_substitution;
          trait_method = None;
          capability_method = None;
        }
  | Trait_method { trait; name; evidence; self_type; instantiation; _ } ->
      let instantiation = substitute_instantiation instantiation in
      let evidence =
        Interface.Impls.resolve_evidence env.lookups.interface substitution ~self_type ~trait
          evidence
      in
      let method_ =
        {
          trait =
            {
              trait with
              trait_arguments = substitute_arguments env substitution trait.trait_arguments;
            };
          name;
          self_type = Encoding.substitute_type env substitution self_type;
          evidence;
        }
      in
      let declaration = Path.Method { owner = trait.trait; name } in
      let declaration_substitution =
        bind_generics env declaration instantiation
          ~fixed:(Contracts.make_trait_substitution env.lookups method_.trait method_.self_type)
      in
      let path, impl_substitution =
        match evidence with
        | Impl { impl; substitution = impl_sub }
        | Derived_for_view { viewed = impl; substitution = impl_sub } ->
            let path = Path.Method { owner = impl; name } in
            (path, bind_generics env path instantiation ~fixed:impl_sub)
        | Bound -> (declaration, declaration_substitution)
      in
      Definition
        {
          path;
          contract =
            Option.map
              (add_restated_clauses env method_ instantiation)
              (Contracts.find_method_contract env method_.trait name evidence);
          substitution_of =
            bind_clauses (fun clauses ->
                if clauses.inherited then declaration_substitution else impl_substitution);
          type_arguments =
            Encoding.list_method_type_arguments method_.trait ~self_type:method_.self_type
              instantiation.type_arguments;
          declaration;
          declaration_substitution;
          trait_method = Some method_;
          capability_method = None;
        }
  | Capability_method { capability; name } ->
      let path = Path.Method { owner = capability; name } in
      Definition
        {
          path;
          contract = Contracts.find_capability_contract env capability name;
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
      if Option.is_none (Contracts.find_callee_clauses env path) then
        Env.raise_bug "`%s` has no contract in `standard.intrinsic_contracts`"
          (Intrinsic.show_operation operation);
      resolve_target env substitution
        (Function { path; instantiation = { type_arguments; capability_arguments = [] } })
  | Intrinsic { operation; type_arguments } ->
      Intrinsic { operation; type_arguments = substitute_arguments env substitution type_arguments }

let keep_holding_clauses (env : Env.t) (definition : definition) =
  let keep clauses =
    Contracts.keep_holding env ~substitution:(definition.substitution_of clauses) clauses
  in
  {
    definition with
    contract =
      Option.map
        (fun (contract : Contracts.contract) ->
          {
            contract with
            callee_clauses = keep contract.callee_clauses;
            trait_clauses = Option.map keep contract.trait_clauses;
            restated_clauses = List.map keep contract.restated_clauses;
          })
        definition.contract;
  }

let resolve (env : Env.t) substitution written ~lends ~uses =
  {
    target =
      (match resolve_target env substitution written with
      | Definition definition -> Definition (keep_holding_clauses env definition)
      | (Function_value | Intrinsic _) as target -> target);
    lends;
    uses;
  }

let may_abort (env : Env.t) (definition : definition) =
  match Env.read_signature env definition.declaration with
  | Some signature when signature.specification_only -> false
  | signature ->
      env.lookups.may_abort definition.path
      || Option.is_some definition.trait_method
         && Path.equal definition.path definition.declaration
         && not
              (Types.states_no_allocation
                 (match signature with Some signature -> signature.costs | None -> []))
