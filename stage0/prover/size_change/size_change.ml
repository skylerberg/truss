type arc = { source : int; target : int; is_strict : bool }
type graph = arc list

type site = {
  origin : Source.origin;
  target : Path.t;
  graphs : graph list;
  passage : Catalog.Prover.passage;
}

type source = Parameter of int | Lambda_parameter of { code : int; lambda : int; position : int }
type bound = { limit : source; is_strict : bool }
type raw_arc = { from : source; into : int; is_strict_arc : bool }

module Locals = Map.Make (Int)

type state = { bounds : bound list Locals.t; outcomes : (state option * state option) Locals.t }

let empty_state = { bounds = Locals.empty; outcomes = Locals.empty }

module Site_table = Hashtbl.Make (Structural_key.Make (struct
  type t = Source.origin * Path.t
end))

module Lambda_table = Hashtbl.Make (Structural_key.Make (struct
  type t = int * int * int
end))

module Type_table = Hashtbl.Make (Structural_key.Make (struct
  type t = Types.ty
end))

type recorded = { mutable raw_graphs : raw_arc list list; passage : Catalog.Prover.passage }

type walk = {
  lookups : Call_edges.lookups;
  instance : Types.substitution;
  recorded : recorded Site_table.t;
  lambda_alternatives : bound list list Lambda_table.t;
  code_number : int;
  lambdas : Mir.body array;
  scope : Mir.local_info array;
  count_codes : int ref;
}

let normalize (arcs : graph) =
  List.fold_left
    (fun merged (arc : arc) ->
      match merged with
      | (last : arc) :: rest when last.source = arc.source && last.target = arc.target ->
          { last with is_strict = last.is_strict || arc.is_strict } :: rest
      | _ -> arc :: merged)
    []
    (List.sort
       (fun (left : arc) (right : arc) ->
         compare (left.source, left.target) (right.source, right.target))
       arcs)
  |> List.rev

let strengthen bounds = List.map (fun (bound : bound) -> { bound with is_strict = true }) bounds

let relate_place state (place : Mir.place) =
  match place.root with
  | Local local ->
      let bounds = Option.value (Locals.find_opt local state.bounds) ~default:[] in
      if
        List.exists
          (function Mir.Field _ | Variant_field _ | Element _ -> true | Range _ -> false)
          place.projections
      then strengthen bounds
      else bounds
  | Constant _ | Literal _ -> []

let relate_operand state : Mir.operand -> bound list = function
  | Use { place; _ } | Borrow { place; _ } | Take { place; _ } -> relate_place state place
  | Immediate _ -> []

let relate_rvalue state : Mir.rvalue -> bound list = function
  | Operand value | Copy value | Convert { conversion = To_view; value; _ } ->
      relate_operand state value
  | Convert { conversion = Widen | To_integer | From_integer; _ }
  | Operation _ | Compare _ | Not _ | Construct _ | Array _ | Is_variant _ | Function_value _
  | Lambda _ | Value_parameter _ | Specification _ ->
      []

let assign state local bounds =
  {
    bounds =
      (if bounds = [] then Locals.remove local state.bounds
       else Locals.add local bounds state.bounds);
    outcomes = Locals.empty;
  }

let forget state local = { bounds = Locals.remove local state.bounds; outcomes = Locals.empty }

let find_root (place : Mir.place) =
  match place.root with Local local -> Some local | Constant _ | Literal _ -> None

let join_bounds left right =
  List.filter_map
    (fun (bound : bound) ->
      Option.map
        (fun (other : bound) -> { bound with is_strict = bound.is_strict && other.is_strict })
        (List.find_opt (fun (other : bound) -> other.limit = bound.limit) right))
    left

let join left right =
  match (left, right) with
  | None, state | state, None ->
      Option.map (fun state -> { state with outcomes = Locals.empty }) state
  | Some left, Some right ->
      Some
        {
          bounds =
            Locals.merge
              (fun _ left right ->
                match (left, right) with
                | Some left, Some right -> (
                    match join_bounds left right with [] -> None | bounds -> Some bounds)
                | Some _, None | None, Some _ | None, None -> None)
              left.bounds right.bounds;
          outcomes = Locals.empty;
        }

let list_mut_argument_places (call : Mir.call) =
  List.filter_map
    (fun (argument : Mir.argument) ->
      match (argument.mode, argument.value) with
      | _, Borrow { place; mode = Mut; _ } | Mut, (Use { place; _ } | Take { place; _ }) ->
          Some place
      | _ -> None)
    call.arguments

let list_written_places (statement : Mir.statement) : Mir.place list =
  let mut_borrow : Mir.operand -> Mir.place list = function
    | Borrow { place; mode = Mut; _ } -> [ place ]
    | Use _ | Borrow _ | Take _ | Immediate _ -> []
  in
  match statement.kind with
  | Basic (Assign { target; value = Operand value | Copy value | Convert { value; _ } }) ->
      target :: mut_borrow value
  | Basic (Assign { target; _ }) | Choose { target; _ } | Provide { target; _ } -> [ target ]
  | Basic (Call { destination; call }) -> Option.to_list destination @ list_mut_argument_places call
  | Basic (Lend { part; call }) ->
      { root = Local part; projections = [] } :: list_mut_argument_places call
  | Basic (Loan_start { borrowed; mode = Mut; _ }) -> (
      match borrowed with
      | Use { place; _ } | Borrow { place; _ } | Take { place; _ } -> [ place ]
      | Immediate _ -> [])
  | For { iteration = Pull { cursor; _ }; _ } -> [ cursor ]
  | Basic
      ( Live _ | Dead _ | Assert _ | Echo _ | Loan_start _ | Loan_end _ | Ghost_assert _
      | Ghost_assign _ | Ghost_choose _ | Proof _ | Evaluated_assert _ )
  | For _ | Assert_by_bit_vector _ | While _ | Fork _ | Resume _ | Yield _ | Jump _ ->
      []

let rec list_written_locals (block : Mir.block) =
  List.concat_map
    (fun statement ->
      List.filter_map find_root (list_written_places statement)
      @ List.concat_map list_written_locals (Mir.list_nested_blocks statement))
    block.statements

let forget_locals state locals = List.fold_left forget { state with outcomes = Locals.empty } locals

let record_outcome local (when_true, when_false) =
  let when_true = Option.map (fun state -> forget state local) when_true in
  let when_false = Option.map (fun state -> forget state local) when_false in
  Option.map
    (fun joined -> { joined with outcomes = Locals.singleton local (when_true, when_false) })
    (join when_true when_false)

let find_assigned_outcome state : Mir.rvalue -> (state option * state option) option = function
  | Operand (Use { place = { root = Local local; projections = [] }; _ })
  | Copy (Use { place = { root = Local local; projections = [] }; _ }) ->
      Locals.find_opt local state.outcomes
  | Not (Use { place = { root = Local local; projections = [] }; _ }) ->
      Option.map
        (fun (when_true, when_false) -> (when_false, when_true))
        (Locals.find_opt local state.outcomes)
  | _ -> None

let record walk ~origin ~target ~passage raw_graphs =
  let key = (origin, target) in
  match Site_table.find_opt walk.recorded key with
  | Some recorded -> recorded.raw_graphs <- recorded.raw_graphs @ raw_graphs
  | None -> Site_table.replace walk.recorded key { raw_graphs; passage }

let find_owner (method_ : Path.t) = match method_ with Method { owner; _ } -> owner | _ -> method_

let make_arcs (bounds : bound list) into =
  List.map
    (fun (bound : bound) -> { from = bound.limit; into; is_strict_arc = bound.is_strict })
    bounds

let make_graphs (choices : (int * bound list list) list) =
  List.fold_left
    (fun graphs (position, alternatives) ->
      let alternatives = if alternatives = [] then [ [] ] else alternatives in
      List.concat_map
        (fun graph ->
          List.map (fun alternative -> graph @ make_arcs alternative position) alternatives)
        graphs)
    [ [] ] choices

let rec mentions ?(allow_projection_base = false) parameter (ty : Types.ty) =
  match ty with
  | Parameter other -> other = parameter
  | Named { arguments; _ } ->
      List.exists (mentions_argument ~allow_projection_base parameter) arguments
  | Projection { base; trait; _ } ->
      (match (allow_projection_base, Types.strip_view base) with
        | true, Parameter other when other = parameter -> false
        | _ -> mentions ~allow_projection_base parameter base)
      || mentions_trait ~allow_projection_base parameter trait
  | Function { inputs; output; _ } ->
      mentions ~allow_projection_base parameter output
      || List.exists (fun (_, input) -> mentions ~allow_projection_base parameter input) inputs
  | Never | Integer | Variable _ | Hole | Error _ -> false

and mentions_argument ?(allow_projection_base = false) parameter : Types.argument -> bool = function
  | Type ty -> mentions ~allow_projection_base parameter ty
  | Value _ -> false

and mentions_trait ?(allow_projection_base = false) parameter (trait : Types.trait_reference) =
  List.exists (mentions_argument ~allow_projection_base parameter) trait.trait_arguments
  || List.exists (fun (_, ty) -> mentions ~allow_projection_base parameter ty) trait.associated

type occurrence = Absent | Whole | Within | Consumed | Out_of_reach of Types.ty

let combine left right =
  match (left, right) with
  | Out_of_reach ty, _ | _, Out_of_reach ty -> Out_of_reach ty
  | (Whole | Within), _ | _, (Whole | Within) -> Within
  | Consumed, _ | _, Consumed -> Consumed
  | Absent, Absent -> Absent

let enclose = function Whole -> Within | occurrence -> occurrence

let rec classify interface ~parameter ~visiting (ty : Types.ty) =
  let ty = Types.strip_view ty in
  if not (mentions parameter ty) then Absent
  else
    match ty with
    | Parameter _ -> Whole
    | Named { path; arguments } -> (
        if Well_known.is_built_from_elements path then
          List.fold_left
            (fun occurrence (argument : Types.argument) ->
              match argument with
              | Type element ->
                  combine occurrence (enclose (classify interface ~parameter ~visiting element))
              | Value _ -> occurrence)
            Absent arguments
        else if List.exists (Path.equal path) visiting then Within
        else
          match Interface.Definition.find_type_interface interface path with
          | Some type_interface when not (Types.hides_fields_from_other_packages type_interface) ->
              List.fold_left
                (fun occurrence field ->
                  combine occurrence
                    (enclose (classify interface ~parameter ~visiting:(path :: visiting) field)))
                Absent
                (Types.list_instance_field_types type_interface arguments)
          | Some _ | None -> Out_of_reach ty)
    | Function { output; _ } -> if mentions parameter output then Out_of_reach ty else Consumed
    | Projection _ | Never | Integer | Variable _ | Hole | Error _ -> Out_of_reach ty

type holding_node =
  | Constant of occurrence
  | Enclosing of int list
  | Opaque_elements of { ty : Types.ty; elements : int list }
  | Function_node of { ty : Types.ty; inputs : int list; output : int }

let rank_occurrence = function
  | Absent -> 0
  | Consumed -> 1
  | Within -> 2
  | Whole -> 3
  | Out_of_reach _ -> 4

let classify_holding interface ~heads (root : Types.ty) =
  let index_of = Type_table.create 32 in
  let nodes = Dynarray.create () in
  let rec discover ~visiting (ty : Types.ty) =
    let ty = Types.strip_view ty in
    match Type_table.find_opt index_of ty with
    | Some index -> index
    | None -> (
        match ty with
        | Named { path; _ }
          when (not (List.exists (Path.equal path) heads))
               && (not (Well_known.is_built_from_elements path))
               && List.exists (Path.equal path) visiting ->
            let index = Dynarray.length nodes in
            Dynarray.add_last nodes (Constant Absent);
            index
        | _ ->
            let index = Dynarray.length nodes in
            Dynarray.add_last nodes (Constant Absent);
            Type_table.replace index_of ty index;
            let list_element_indices arguments =
              List.filter_map
                (function
                  | Types.Type element -> Some (discover ~visiting element) | Value _ -> None)
                arguments
            in
            let node =
              match ty with
              | Named { path; _ } when List.exists (Path.equal path) heads -> Constant Whole
              | Named { path; arguments } -> (
                  if Well_known.is_built_from_elements path then
                    Enclosing (list_element_indices arguments)
                  else
                    match Interface.Definition.find_type_interface interface path with
                    | Some type_interface ->
                        let next_visiting = path :: visiting in
                        Enclosing
                          (List.map
                             (discover ~visiting:next_visiting)
                             (Types.list_instance_field_types type_interface arguments))
                    | None -> Opaque_elements { ty; elements = list_element_indices arguments })
              | Function { inputs; output; _ } ->
                  let output = discover ~visiting output in
                  let inputs = List.map (fun (_, input) -> discover ~visiting input) inputs in
                  Function_node { ty; inputs; output }
              | Projection _ -> Constant (Out_of_reach ty)
              | Parameter _ | Never | Integer | Variable _ | Hole | Error _ -> Constant Absent
            in
            Dynarray.set nodes index node;
            index)
  in
  let root_index = discover ~visiting:[] root in
  let count = Dynarray.length nodes in
  let values = Array.make count Absent in
  let changed = ref true in
  while !changed do
    changed := false;
    for index = count - 1 downto 0 do
      let next =
        match Dynarray.get nodes index with
        | Constant occurrence -> occurrence
        | Enclosing children ->
            List.fold_left
              (fun occurrence child -> combine occurrence (enclose values.(child)))
              Absent children
        | Opaque_elements { ty; elements } ->
            if List.exists (fun child -> values.(child) <> Absent) elements then Out_of_reach ty
            else Absent
        | Function_node { ty; inputs; output } -> (
            match values.(output) with
            | Absent ->
                if List.exists (fun child -> values.(child) <> Absent) inputs then Consumed
                else Absent
            | Whole | Within | Consumed | Out_of_reach _ -> Out_of_reach ty)
      in
      if rank_occurrence next > rank_occurrence values.(index) then begin
        values.(index) <- next;
        changed := true
      end
    done
  done;
  values.(root_index)

let holds_itself interface (ty : Types.ty) =
  match Types.strip_view ty with
  | Named { path; arguments } -> (
      match Interface.Definition.find_type_interface interface path with
      | Some type_interface ->
          List.exists
            (fun field -> classify_holding interface ~heads:[ path ] field <> Absent)
            (Types.list_instance_field_types type_interface arguments)
      | None -> false)
  | _ -> false

let list_declared_types (signature : Types.signature) =
  (match signature.receiver with Some (_, ty) -> [ ty ] | None -> [])
  @ List.map (fun (parameter : Types.parameter_info) -> parameter.type_) signature.parameters

let find_trait_declaration (interface : Interface.Lookups.t) (method_ : Path.t) =
  match method_ with
  | Method { owner = Impl { trait = { path = trait; _ }; _ }; name }
  | Method { owner = Top _ as trait; name } ->
      Option.map
        (fun (_ : Types.trait_method) -> (trait, Path.Method { owner = trait; name }))
        (Interface.Definition.find_trait_method interface trait ~name)
  | _ -> None

let list_self_positions interface method_ =
  match find_trait_declaration interface method_ with
  | Some (trait, declaration) -> (
      let self = Types.make_self_parameter trait in
      match Interface.Impls.read_signature interface declaration with
      | Some signature ->
          List.concat
            (List.mapi
               (fun position ty ->
                 match Types.strip_view ty with
                 | Parameter parameter when parameter = self -> [ position ]
                 | _ -> [])
               (list_declared_types signature))
      | None -> [])
  | None -> []

type resolved_operand = Result_value | Formula_parameter of int | Other

let rec find_assignment local (statements : Mir.statement list) =
  List.find_map
    (fun (statement : Mir.statement) ->
      match statement.kind with
      | Basic (Assign { target = { root = Local target; projections = [] }; value })
        when target = local ->
          Some (`Value value)
      | Choose { target = { root = Local target; projections = [] }; choice } when target = local ->
          Some (`Choice choice)
      | _ -> find_assignment_in_nested local statement)
    statements

and find_assignment_in_nested local statement =
  List.find_map
    (fun (block : Mir.block) -> find_assignment local block.statements)
    (Mir.list_nested_blocks statement)

let rec resolve_formula_local (formula : Mir.formula) statements local =
  match List.find_index (Int.equal local) formula.parameters with
  | Some position -> Formula_parameter position
  | None -> (
      match find_assignment local statements with
      | Some (`Value (Specification Result)) -> Result_value
      | Some (`Value (Specification (Entry entry))) ->
          resolve_formula_local formula statements entry
      | Some (`Value (Operand value | Copy value)) ->
          resolve_formula_operand formula statements value
      | Some _ | None -> Other)

and resolve_formula_operand formula statements (operand : Mir.operand) =
  match operand with
  | Use { place = { root = Local local; projections = [] }; _ }
  | Borrow { place = { root = Local local; projections = [] }; _ }
  | Take { place = { root = Local local; projections = [] }; _ } ->
      resolve_formula_local formula statements local
  | Use _ | Borrow _ | Take _ | Immediate _ -> Other

let rec list_identical_parameters (formula : Mir.formula) statements (operand : Mir.operand) =
  match operand with
  | Use { place = { root = Local local; projections = [] }; _ } -> (
      match find_assignment local statements with
      | Some (`Value (Specification (Identical (left, right)))) -> (
          match
            ( resolve_formula_operand formula statements left,
              resolve_formula_operand formula statements right )
          with
          | Result_value, Formula_parameter position | Formula_parameter position, Result_value ->
              Some [ position ]
          | _ -> None)
      | Some (`Value (Operand value | Copy value)) ->
          list_identical_parameters formula statements value
      | Some (`Choice (Connective { connective = Or; left; right })) -> (
          let read (block : Mir.block) =
            Option.bind block.value
              (list_identical_parameters formula (block.statements @ statements))
          in
          match (read left, read right) with
          | Some left, Some right -> Some (left @ right)
          | _ -> None)
      | Some _ | None -> None)
  | Use _ | Borrow _ | Take _ | Immediate _ -> None

let returns_one_of_its_arguments (lookups : Call_edges.lookups) declaration ~self_positions =
  match Mir.read_contract lookups.mir declaration with
  | Some { form = contract; _ } ->
      List.exists
        (fun (formula : Mir.formula) ->
          formula.holds_when = []
          &&
          match
            Option.bind formula.value.value
              (list_identical_parameters formula formula.value.statements)
          with
          | Some positions ->
              List.for_all (fun position -> List.mem position self_positions) positions
          | None -> false)
        contract.ensures
  | None -> false

let find_value_maker_with ~allow_projections (lookups : Call_edges.lookups)
    (generics : Types.generic list) parameter =
  let interface = lookups.interface in
  let makes_values trait (declared : Types.trait_method) =
    let declaration = Path.Method { owner = trait; name = declared.method_name } in
    let self = Types.make_self_parameter trait in
    match Interface.Impls.read_signature interface declaration with
    | None -> Some declaration
    | Some signature ->
        let result = match signature.output with Returns ty | Lends ty -> ty in
        let writes_self =
          List.exists
            (fun (parameter : Types.parameter_info) ->
              parameter.mode = Mut && mentions self parameter.type_)
            signature.parameters
          ||
          match signature.receiver with
          | Some (Mut, ty) -> mentions self ty
          | Some _ | None -> false
        in
        let self_positions = list_self_positions interface declaration in
        if writes_self then Some declaration
        else if
          mentions ~allow_projection_base:allow_projections self result
          && not
               (Types.strip_view result = Parameter self
               && returns_one_of_its_arguments lookups declaration ~self_positions)
        then Some declaration
        else if allow_projections && mentions self result && self_positions = [] then
          Some declaration
        else None
  in
  let check_bound bound =
    List.find_map
      (fun (reference : Types.trait_reference) ->
        match Interface.Definition.find_trait_interface interface reference.trait with
        | Some trait_interface ->
            List.find_map (makes_values reference.trait) trait_interface.methods
        | None -> Some reference.trait)
      (Interface.Properties.list_bound_closure interface ~self:(Parameter parameter) bound)
  in
  let self_maker =
    if Types.is_self_parameter parameter then
      match Interface.Definition.find_trait_interface interface parameter.owner with
      | Some trait_interface ->
          check_bound
            {
              trait = parameter.owner;
              trait_arguments =
                List.map
                  (fun (generic : Types.generic) : Types.argument ->
                    match generic.kind with
                    | Type_generic _ -> Type (Parameter generic.generic)
                    | Value_generic -> Value (Value_parameter generic.generic))
                  trait_interface.trait_generics;
              associated = [];
            }
      | None -> Some parameter.owner
    else None
  in
  match self_maker with
  | Some _ as maker -> maker
  | None ->
      List.find_map
        (fun (generic : Types.generic) ->
          match generic.kind with
          | Type_generic bounds when generic.generic = parameter -> List.find_map check_bound bounds
          | Type_generic bounds ->
              List.find_map
                (fun (bound : Types.trait_reference) ->
                  if mentions_trait parameter bound then Some bound.trait else None)
                bounds
          | Value_generic -> None)
        generics

let find_value_maker lookups generics parameter =
  find_value_maker_with ~allow_projections:false lookups generics parameter

let find_incomparable ?(allow_projections = false) lookups (signature : Types.signature)
    (parameter : Types.parameter) : Catalog.Prover.incomparable option =
  match find_value_maker_with ~allow_projections lookups signature.generics parameter with
  | Some maker -> Some (Makes_values { parameter = parameter.name; maker })
  | None ->
      List.find_map
        (fun ty : Catalog.Prover.incomparable option ->
          match classify lookups.interface ~parameter ~visiting:[] ty with
          | Out_of_reach type_ -> Some (Holds_out_of_reach { parameter = parameter.name; type_ })
          | Absent | Whole | Within | Consumed -> None)
        (list_declared_types signature)

let list_alternatives interface (signature : Types.signature) parameter
    (arguments : bound list list) =
  List.concat
    (List.mapi
       (fun position ty ->
         match (classify interface ~parameter ~visiting:[] ty, List.nth_opt arguments position) with
         | Whole, Some bounds -> [ bounds ]
         | Within, Some bounds -> [ strengthen bounds ]
         | (Whole | Within), None | (Absent | Consumed | Out_of_reach _), _ -> [])
       (list_declared_types signature))

let find_assumption_out_of_reach (lookups : Call_edges.lookups) (dictionary : Call_edges.dictionary)
    =
  let interface = lookups.interface in
  List.find_map
    (fun (assumption : Call_edges.assumption) ->
      let out_of_reach : Catalog.Prover.incomparable option =
        Some (Assumed_by_impl assumption.assumer)
      in
      match
        (assumption.parameter, Interface.Definition.find_impl_interface interface assumption.assumer)
      with
      | Some parameter, Some impl -> (
          if mentions_trait parameter impl.implements then out_of_reach
          else if find_value_maker lookups impl.impl_generics parameter <> None then out_of_reach
          else
            match classify interface ~parameter ~visiting:[] impl.for_type with
            | Within -> None
            | Absent | Whole | Consumed | Out_of_reach _ -> out_of_reach)
      | None, _ | _, None -> out_of_reach)
    dictionary.assumptions

let record_dictionary walk ~origin signature arguments (dictionary : Call_edges.dictionary) =
  let interface = walk.lookups.interface in
  let record_methods incomparable methods alternatives =
    List.iter
      (fun method_ ->
        record walk ~origin ~target:method_
          ~passage:(Dictionary { owner = find_owner method_; incomparable })
          (match incomparable with
          | Some _ -> [ [] ]
          | None ->
              make_graphs
                (List.map
                   (fun position -> (position, alternatives))
                   (list_self_positions interface method_))))
      methods
  in
  match find_incomparable walk.lookups signature dictionary.parameter with
  | Some _ as incomparable ->
      record_methods incomparable (Call_edges.list_dictionary_methods dictionary) []
  | None ->
      let alternatives = list_alternatives interface signature dictionary.parameter arguments in
      record_methods None dictionary.methods alternatives;
      record_methods
        (find_assumption_out_of_reach walk.lookups dictionary)
        dictionary.assumed_methods
        (List.map strengthen alternatives)

let find_signature_callee interface instance (callee : _ Mir.target)
    (resolution : Call_edges.resolution) =
  match callee with
  | Trait_method { trait; name; self_type; evidence; _ } -> (
      match Interface.Impls.resolve_evidence interface instance ~self_type ~trait evidence with
      | Impl { impl; _ } | Derived_for_view { viewed = impl; _ } ->
          Some (Path.Method { owner = impl; name })
      | Bound -> resolution.callee)
  | Function _ | Capability_method _ | Intrinsic _ | Indirect _ -> resolution.callee

let rec bind_generics substitution (generics : Types.generic list) arguments =
  match (generics, arguments) with
  | generic :: generics, argument :: arguments ->
      bind_generics (Types.bind_argument generic.generic argument substitution) generics arguments
  | _ -> substitution

let make_call_substitution interface instance (signature : Types.signature) (callee : _ Mir.target)
    =
  let substitute_arguments arguments = List.map (Types.substitute_argument instance) arguments in
  let bind_remaining bound_by_owner arguments =
    bind_generics bound_by_owner
      (List.filter
         (fun (generic : Types.generic) ->
           Option.is_none (Types.find_argument generic.generic bound_by_owner))
         signature.generics)
      (substitute_arguments arguments)
  in
  match callee with
  | Function { instantiation; _ } ->
      bind_remaining Types.no_substitution instantiation.type_arguments
  | Trait_method { trait; self_type; evidence; instantiation; _ } -> (
      match Interface.Impls.resolve_evidence interface instance ~self_type ~trait evidence with
      | Impl { substitution; _ } | Derived_for_view { substitution; _ } ->
          bind_remaining substitution instantiation.type_arguments
      | Bound ->
          let self_type = Types.substitute instance self_type in
          let trait = Types.substitute_trait instance trait in
          let owner =
            match Interface.Definition.find_trait_interface interface trait.trait with
            | Some trait_interface ->
                Types.make_trait_substitution trait_interface.trait_generics ~self:self_type trait
            | None -> Types.no_substitution
          in
          bind_remaining owner instantiation.type_arguments)
  | Capability_method _ | Intrinsic _ | Indirect _ -> Types.no_substitution

let find_function_inputs (ty : Types.ty) =
  match Types.strip_view ty with
  | Function { inputs; _ } -> List.map (fun (_, input) -> Types.strip_view input) inputs
  | _ -> []

let find_projection_alternatives walk (signature : Types.signature) call_substitution arguments
    ~base_parameter ~(projected_trait : Types.trait_reference) ~associated_name =
  let interface = walk.lookups.interface in
  let is_signature_parameter =
    List.exists
      (fun (generic : Types.generic) -> generic.generic = base_parameter)
      signature.generics
    || Types.is_self_parameter base_parameter
  in
  if not is_signature_parameter then None
  else if
    Option.is_some (find_incomparable ~allow_projections:true walk.lookups signature base_parameter)
  then None
  else
    let base_argument = Types.substitute call_substitution (Parameter base_parameter) in
    let trait_instance = Types.substitute_trait call_substitution projected_trait in
    match
      Interface.Impls.resolve_evidence interface Types.no_substitution ~self_type:base_argument
        ~trait:trait_instance Bound
    with
    | Impl { impl = impl_path; _ } | Derived_for_view { viewed = impl_path; _ } -> (
        match Interface.Definition.find_impl_interface interface impl_path with
        | Some impl -> (
            let projected =
              match
                if Path.equal projected_trait.trait impl.implements.trait then
                  List.assoc_opt associated_name impl.implements.associated
                else None
              with
              | Some _ as associated -> associated
              | None ->
                  Interface.Impls.project_associated_type interface
                    ~list_bounds:Interface.Impls.list_no_bounds impl.for_type projected_trait
                    associated_name
            in
            match Option.map Types.strip_view projected with
            | Some (Parameter impl_parameter)
              when List.exists
                     (fun (generic : Types.generic) -> generic.generic = impl_parameter)
                     impl.impl_generics
                   && (not
                         (List.exists
                            (mentions_argument impl_parameter)
                            impl.implements.trait_arguments))
                   && Option.is_none
                        (find_value_maker walk.lookups impl.impl_generics impl_parameter) -> (
                match classify interface ~parameter:impl_parameter ~visiting:[] impl.for_type with
                | Within ->
                    Some
                      (List.map strengthen
                         (list_alternatives interface signature base_parameter arguments))
                | Whole -> Some (list_alternatives interface signature base_parameter arguments)
                | Absent | Consumed | Out_of_reach _ -> None)
            | Some _ | None -> None)
        | None -> None)
    | Bound -> None

let list_function_argument_alternatives walk (signature : Types.signature) call_substitution
    arguments ty =
  List.map
    (fun (input : Types.ty) ->
      match input with
      | Parameter parameter
        when List.exists
               (fun (generic : Types.generic) -> generic.generic = parameter)
               signature.generics
             && Option.is_none (find_incomparable walk.lookups signature parameter) ->
          Some (list_alternatives walk.lookups.interface signature parameter arguments)
      | Projection { base; trait = projected_trait; name = associated_name } -> (
          match Types.strip_view base with
          | Parameter base_parameter ->
              find_projection_alternatives walk signature call_substitution arguments
                ~base_parameter ~projected_trait ~associated_name
          | _ -> None)
      | _ -> None)
    (find_function_inputs ty)

let record_function_arguments walk signature call_substitution arguments (call : Mir.call) =
  let declared = list_declared_types signature in
  List.iteri
    (fun position (argument : Mir.argument) ->
      match (argument.function_, List.nth_opt declared position) with
      | Some (Lambda_expression { body; _ }), Some ty ->
          List.iteri
            (fun input alternatives ->
              Option.iter
                (fun alternatives ->
                  let key = (walk.code_number, body, input) in
                  Lambda_table.replace walk.lambda_alternatives key
                    (Option.value ~default:[] (Lambda_table.find_opt walk.lambda_alternatives key)
                    @ alternatives))
                alternatives)
            (list_function_argument_alternatives walk signature call_substitution arguments ty)
      | Some (Function_reference { path; origin }), Some ty ->
          record walk ~origin ~target:path ~passage:(Function_value path)
            (make_graphs
               (List.filter_map
                  (fun (input, alternatives) ->
                    Option.map (fun alternatives -> (input, alternatives)) alternatives)
                  (List.mapi
                     (fun input alternatives -> (input, alternatives))
                     (list_function_argument_alternatives walk signature call_substitution arguments
                        ty))))
      | _ -> ())
    call.arguments

let record_call walk ~origin (callee : Mir.callee) arguments (call : Mir.call option) =
  let interface = walk.lookups.interface in
  let resolution = Call_edges.resolve_callee interface walk.instance callee.target in
  Option.iter
    (fun target ->
      record walk ~origin ~target ~passage:Direct_call
        [ List.concat (List.mapi (fun position bounds -> make_arcs bounds position) arguments) ])
    resolution.target;
  let dictionaries = Lazy.force resolution.dictionaries in
  let signature_callee = find_signature_callee interface walk.instance callee.target resolution in
  match Option.bind signature_callee (Interface.Impls.read_signature interface) with
  | Some signature ->
      let call_substitution =
        make_call_substitution interface walk.instance signature callee.target
      in
      List.iter (record_dictionary walk ~origin signature arguments) dictionaries;
      Option.iter (record_function_arguments walk signature call_substitution arguments) call
  | None ->
      List.iter
        (fun dictionary ->
          List.iter
            (fun method_ ->
              record walk ~origin ~target:method_
                ~passage:(Dictionary { owner = find_owner method_; incomparable = None })
                [ [] ])
            (Call_edges.list_dictionary_methods dictionary))
        dictionaries

let join_branch_results ends =
  let joined_state = List.fold_left (fun joined (state, _) -> join joined state) None ends in
  let reached = List.filter (fun (state, _) -> Option.is_some state) ends in
  let value =
    match reached with
    | (_, first) :: rest ->
        List.fold_left (fun value (_, other) -> join_bounds value other) first rest
    | [] -> []
  in
  (joined_state, value)

let rec walk_block walk state (block : Mir.block) =
  let state =
    List.fold_left
      (fun state statement ->
        match state with
        | Some state -> walk_statement walk state statement
        | None ->
            ignore (walk_statement walk empty_state statement);
            None)
      (Some state) block.statements
  in
  ( state,
    match (state, block.value) with Some state, Some value -> relate_operand state value | _ -> []
  )

and walk_condition walk state (block : Mir.block) =
  let state, _ = walk_block walk state block in
  match (state, block.value) with
  | None, _ -> (None, None)
  | Some state, Some (Immediate { value = Boolean true; _ }) -> (Some state, None)
  | Some state, Some (Immediate { value = Boolean false; _ }) -> (None, Some state)
  | Some state, Some (Use { place = { root = Local local; projections = [] }; _ }) ->
      Option.value (Locals.find_opt local state.outcomes) ~default:(Some state, Some state)
  | Some state, _ -> (Some state, Some state)

and walk_connective walk state (connective : Language.Connective.t) left right =
  let left_true, left_false = walk_condition walk state left in
  let enter_right = match connective with And | Implies -> left_true | Or -> left_false in
  let right_true, right_false =
    match enter_right with
    | Some after_left -> walk_condition walk after_left right
    | None -> (None, None)
  in
  match connective with
  | And -> (right_true, join left_false right_false)
  | Or -> (join left_true right_true, right_false)
  | Implies -> (join left_false right_true, right_false)

and walk_lambda walk state body (captures : Mir.capture list) =
  let lambda = walk.lambdas.(body) in
  let walk = { walk with scope = lambda.locals } in
  let start =
    List.fold_left2
      (fun start local (capture : Mir.capture) ->
        if capture.is_modified then start else assign start local (relate_place state capture.place))
      empty_state lambda.captures captures
  in
  let start =
    List.fold_left
      (fun start (position, local) ->
        assign start local
          [
            {
              limit = Lambda_parameter { code = walk.code_number; lambda = body; position };
              is_strict = false;
            };
          ])
      start
      (List.mapi (fun position local -> (position, local)) lambda.parameters)
  in
  ignore (walk_block walk start lambda.code)

and walk_nested_code walk state (code : Mir.nested_tree) =
  let nested =
    {
      walk with
      code_number = !(walk.count_codes);
      lambdas = code.lambdas;
      scope = code.body.locals;
    }
  in
  incr walk.count_codes;
  let relate_source source =
    match
      List.map
        (fun local -> Option.value (Locals.find_opt local state.bounds) ~default:[])
        (List.filter
           (fun local ->
             match walk.scope.(local).kind with
             | Source { local = candidate; _ } -> candidate = source
             | Temporary | Lent _ -> false)
           (List.init (Array.length walk.scope) Fun.id))
    with
    | first :: rest -> List.fold_left join_bounds first rest
    | [] -> []
  in
  let start =
    List.fold_left
      (fun start local ->
        match code.body.locals.(local).kind with
        | Source { local = source; _ } -> assign start local (relate_source source)
        | Temporary | Lent _ -> start)
      empty_state code.body.parameters
  in
  ignore (walk_block nested start code.body.code)

and walk_statement walk state (statement : Mir.statement) =
  let origin = Call_edges.locate_call statement in
  let forget_written state =
    match list_written_places statement with
    | [] -> state
    | places ->
        List.fold_left
          (fun state place ->
            match find_root place with Some local -> forget state local | None -> state)
          { state with outcomes = Locals.empty }
          places
  in
  let assign_choice (target : Mir.place) ends =
    let joined, value = join_branch_results ends in
    Option.map
      (fun joined ->
        match (target.root, target.projections) with
        | Local local, [] -> assign joined local value
        | _ -> forget_written joined)
      joined
  in
  let relate_arguments (call : Mir.call) =
    List.map
      (fun (argument : Mir.argument) -> relate_operand state argument.value)
      (Mir.list_parameter_arguments call)
  in
  match statement.kind with
  | Basic (Assign { target; value }) -> (
      match (target, find_assigned_outcome state value) with
      | { root = Local local; projections = [] }, Some outcome -> record_outcome local outcome
      | _ ->
          (match value with
          | Lambda { body; captures; _ } -> walk_lambda walk state body captures
          | Specification (Quantified { matches; body; _ }) ->
              let matched = Option.value (fst (walk_condition walk state matches)) ~default:state in
              ignore (walk_block walk matched body)
          | _ -> ());
          let bounds = relate_rvalue state value in
          let state = forget_written state in
          Some
            (match (target.root, target.projections) with
            | Local local, [] -> assign state local bounds
            | _ -> state))
  | Basic (Call { call; _ } | Lend { call; _ }) ->
      record_call walk ~origin call.callee (relate_arguments call) (Some call);
      Some (forget_written state)
  | For { iteration; bindings; body; elements; _ } ->
      (match iteration with
      | Pull { cursor; next; _ } -> record_call walk ~origin next [ relate_place state cursor ] None
      | Range _ -> ());
      let looping =
        forget_locals (forget_written state)
          (list_written_locals bindings @ list_written_locals body
          @ Option.fold ~none:[]
              ~some:(fun (elements : Mir.elements) -> list_written_locals elements.count)
              elements)
      in
      Option.iter
        (fun (elements : Mir.elements) -> ignore (walk_block walk looping elements.count))
        elements;
      (match fst (walk_block walk looping bindings) with
      | Some bound -> ignore (walk_block walk bound body)
      | None -> ());
      Some looping
  | While { condition; body; failed; _ } ->
      let looping =
        forget_locals state
          (list_written_locals condition @ list_written_locals body
          @ list_written_locals { statements = failed; value = None })
      in
      let when_true, when_false = walk_condition walk looping condition in
      Option.iter (fun tested -> ignore (walk_block walk tested body)) when_true;
      Option.iter
        (fun tested -> ignore (walk_block walk tested { statements = failed; value = None }))
        when_false;
      Some looping
  | Choose { target; choice = Connective { connective; left; right } } -> (
      let when_true, when_false = walk_connective walk state connective left right in
      match (target.root, target.projections) with
      | Local local, [] -> record_outcome local (when_true, when_false)
      | _ -> Option.map forget_written (join when_true when_false))
  | Choose { target; choice = Cases cases } ->
      assign_choice target
        (List.map
           (fun (case : Mir.case) ->
             let tested, _ = walk_condition walk state case.tests in
             let guarded =
               match (tested, case.guard) with
               | Some tested, Some guard -> fst (walk_condition walk tested guard)
               | _ -> tested
             in
             match guarded with
             | Some guarded -> walk_block walk guarded case.value
             | None -> (None, []))
           cases)
  | Choose { target; choice = Conditional { condition; then_; else_ } } ->
      let when_true, when_false = walk_condition walk state condition in
      assign_choice target
        (List.filter_map
           (fun (tested, branch) -> Option.map (fun tested -> walk_block walk tested branch) tested)
           [ (when_true, then_); (when_false, else_) ])
  | Fork { branches; _ } ->
      List.fold_left
        (fun joined branch -> join joined (fst (walk_block walk state branch)))
        None branches
  | Provide { body; _ } -> Option.map forget_written (fst (walk_block walk state body))
  | Resume { exits; _ } ->
      List.fold_left
        (fun joined (exit : Mir.early_exit) ->
          join joined (fst (walk_block walk state exit.resumed)))
        None exits
  | Assert_by_bit_vector { code; _ } -> fst (walk_block walk state code)
  | Basic (Proof code | Evaluated_assert code) ->
      walk_nested_code walk state code;
      Some state
  | Basic (Ghost_assert _ | Ghost_assign _ | Ghost_choose _) -> Some state
  | Basic (Live _ | Dead _ | Assert _ | Echo _ | Loan_end _ | Loan_start _) ->
      Some (forget_written state)
  | Yield _ -> Some state
  | Jump (Return _ | Break | Continue | Cancel _ | Unreachable | Written_unreachable | Todo) -> None

let rec expand_graph walk ~depth (raw : raw_arc list) : graph list =
  let lambda_sources =
    List.sort_uniq compare
      (List.filter_map
         (fun arc ->
           match arc.from with
           | Lambda_parameter { code; lambda; position } -> Some (code, lambda, position)
           | Parameter _ -> None)
         raw)
  in
  match lambda_sources with
  | [] ->
      [
        normalize
          (List.filter_map
             (fun arc ->
               match arc.from with
               | Parameter source ->
                   Some { source; target = arc.into; is_strict = arc.is_strict_arc }
               | Lambda_parameter _ -> None)
             raw);
      ]
  | key :: _ ->
      let alternatives =
        if depth > 4 then []
        else Option.value ~default:[] (Lambda_table.find_opt walk.lambda_alternatives key)
      in
      let substitute (alternative : bound list option) =
        List.concat_map
          (fun arc ->
            match arc.from with
            | Lambda_parameter { code; lambda; position } when (code, lambda, position) = key -> (
                match alternative with
                | Some bounds ->
                    List.map
                      (fun (bound : bound) ->
                        {
                          from = bound.limit;
                          into = arc.into;
                          is_strict_arc = arc.is_strict_arc || bound.is_strict;
                        })
                      bounds
                | None -> [])
            | _ -> [ arc ])
          raw
      in
      List.concat_map
        (fun alternative -> expand_graph walk ~depth:(depth + 1) (substitute alternative))
        (match alternatives with [] -> [ None ] | _ -> List.map Option.some alternatives)

let rec visit_called_statement visit (statement : Mir.statement) =
  visit statement;
  match statement.kind with
  | Basic (Proof nested | Evaluated_assert nested) ->
      Mir.iter_run_nested (visit_called_statement visit) nested
  | _ -> ()

let iter_called_statements visit (code : Mir.t) =
  Mir.iter_run_code (visit_called_statement visit) code

let states_decreases (lookups : Call_edges.lookups) path =
  match Mir.read_contract lookups.mir path with
  | Some { form; _ } -> form.decreases <> []
  | None -> false

let list_sites (lookups : Call_edges.lookups) ~instance (code : Mir.t) =
  let walk =
    {
      lookups;
      instance;
      recorded = Site_table.create 16;
      lambda_alternatives = Lambda_table.create 4;
      code_number = 0;
      lambdas = code.lambdas;
      scope = code.body.locals;
      count_codes = ref 1;
    }
  in
  let start =
    List.fold_left
      (fun start (position, local) ->
        assign start local [ { limit = Parameter position; is_strict = false } ])
      empty_state
      (List.mapi (fun position local -> (position, local)) code.body.parameters)
  in
  ignore (walk_block walk start code.body.code);
  iter_called_statements
    (fun statement ->
      let origin = Call_edges.locate_call statement in
      let record_unrelated target passage =
        if not (Site_table.mem walk.recorded (origin, target)) then
          record walk ~origin ~target ~passage [ [] ]
      in
      List.iter
        (fun (edge : Call_edges.edge) ->
          match edge with
          | Calls target -> record_unrelated target Direct_call
          | Passes { argument = Dictionary; code } ->
              List.iter
                (fun target ->
                  record_unrelated target
                    (Dictionary { owner = find_owner target; incomparable = None }))
                code
          | Passes { argument = Function_value path; code } ->
              List.iter (fun target -> record_unrelated target (Function_value path)) code
          | Passes { argument = Handler; _ } -> ())
        (Call_edges.list_statement_edges lookups.interface walk.instance statement))
    code;
  Site_table.fold
    (fun (origin, target) (recorded : recorded) sites ->
      {
        origin;
        target;
        graphs =
          List.sort_uniq compare (List.concat_map (expand_graph walk ~depth:0) recorded.raw_graphs);
        passage = recorded.passage;
      }
      :: sites)
    walk.recorded []
  |> List.sort compare

let compose (first : graph) (second : graph) =
  normalize
    (List.concat_map
       (fun (left : arc) ->
         List.filter_map
           (fun (right : arc) ->
             if left.target = right.source then
               Some
                 {
                   source = left.source;
                   target = right.target;
                   is_strict = left.is_strict || right.is_strict;
                 }
             else None)
           second)
       first)

type call = {
  caller : Path.t;
  origin : Source.origin;
  callee : Path.t;
  passage : Catalog.Prover.passage;
}

module Closure_table = Hashtbl.Make (Structural_key.Make (struct
  type t = Path.t * Path.t * graph
end))

module Path_table = Hashtbl.Make (Structural_key.Make (struct
  type t = Path.t
end))

let list_calls_without_decrease (nodes : (Path.t * site list) list) =
  let is_node path = List.exists (fun (node, _) -> Path.equal node path) nodes in
  let closure = Closure_table.create 64 in
  let leaving = Path_table.create 16 and entering = Path_table.create 16 in
  let pending = Queue.create () in
  let add source destination graph witness =
    let key = (source, destination, graph) in
    if not (Closure_table.mem closure key) then begin
      Closure_table.replace closure key witness;
      Path_table.add leaving source (destination, graph, witness);
      Path_table.add entering destination (source, graph, witness);
      Queue.add key pending
    end
  in
  List.iter
    (fun (caller, sites) ->
      List.iter
        (fun (site : site) ->
          if is_node site.target then
            List.iter
              (fun graph ->
                add caller site.target graph
                  [ { caller; origin = site.origin; callee = site.target; passage = site.passage } ])
              site.graphs)
        sites)
    nodes;
  while not (Queue.is_empty pending) do
    let ((source, destination, graph) as key) = Queue.pop pending in
    let witness = Closure_table.find closure key in
    List.iter
      (fun (next, second, more) -> add source next (compose graph second) (witness @ more))
      (Path_table.find_all leaving destination);
    List.iter
      (fun (previous, first, earlier) ->
        add previous destination (compose first graph) (earlier @ witness))
      (Path_table.find_all entering source)
  done;
  Closure_table.fold
    (fun (source, destination, graph) witness failing ->
      if
        Path.equal source destination
        && compose graph graph = graph
        && not (List.exists (fun arc -> arc.source = arc.target && arc.is_strict) graph)
      then witness @ failing
      else failing)
    closure []
  |> List.sort_uniq compare

type summary = { sites : site list; ranked_parameters : int list }

let is_ranked (ty : Types.ty) =
  match Types.strip_view ty with
  | Named _ as ty -> Option.is_none (Types.find_builtin ty)
  | _ -> false

let summarize (lookups : Call_edges.lookups) path =
  match Call_edges.find_code lookups path with
  | Some code when not (states_decreases lookups path) ->
      let instance = Call_edges.find_instance lookups path in
      {
        sites = list_sites lookups ~instance code;
        ranked_parameters =
          List.concat
            (List.mapi
               (fun position local ->
                 if is_ranked (Types.substitute instance code.body.locals.(local).type_) then
                   [ position ]
                 else [])
               code.body.parameters);
      }
  | Some _ | None -> { sites = []; ranked_parameters = [] }

let needs_termination_verdict (interface : Interface.Lookups.t) path =
  match Interface.Impls.read_signature interface path with
  | Some signature ->
      signature.specification_only
      || not (Types.has_capability (Built_in Run_forever) signature.uses)
  | None -> true

type component = Level of int | Largest_rank of int list

type verdict = {
  calls_without_decrease : call list;
  ranking : (Path.t * component list) list option;
}

type constraint_ = { caller : Path.t; callee : Path.t; graph : graph }

let find_entry entries path =
  Option.map snd (List.find_opt (fun (key, _) -> Path.equal key path) entries)

let find_positions sets path = Option.value (find_entry sets path) ~default:[]

let has_arc ~is_strict (graph : graph) source target =
  List.exists
    (fun (arc : arc) ->
      arc.source = source && arc.target = target && (arc.is_strict || not is_strict))
    graph

let is_reached ~is_strict sets (decrease : constraint_) target =
  List.exists
    (fun source -> has_arc ~is_strict decrease.graph source target)
    (find_positions sets decrease.caller)

let rec keep_weakly_decreasing constraints sets =
  let kept =
    List.map
      (fun (path, positions) ->
        ( path,
          List.filter
            (fun target ->
              List.for_all
                (fun (decrease : constraint_) ->
                  (not (Path.equal decrease.callee path))
                  || is_reached ~is_strict:false sets decrease target)
                constraints)
            positions ))
      sets
  in
  if kept = sets then sets else keep_weakly_decreasing constraints kept

let decreases_strictly sets (decrease : constraint_) =
  match find_positions sets decrease.callee with
  | [] -> find_positions sets decrease.caller <> []
  | targets -> List.for_all (is_reached ~is_strict:true sets decrease) targets

let find_largest_ranks constraints ranked =
  let weak = keep_weakly_decreasing constraints ranked in
  let is_progress sets = List.exists (decreases_strictly sets) constraints in
  if is_progress weak then Some weak
  else
    List.find_map
      (fun (decrease : constraint_) ->
        let blocking =
          List.filter
            (fun target -> not (is_reached ~is_strict:true weak decrease target))
            (find_positions weak decrease.callee)
        in
        let sets =
          keep_weakly_decreasing constraints
            (List.map
               (fun (path, positions) ->
                 ( path,
                   if Path.equal path decrease.callee then
                     List.filter (fun position -> not (List.mem position blocking)) positions
                   else positions ))
               weak)
        in
        if is_progress sets then Some sets else None)
      constraints

let find_levels functions constraints =
  let levels = Path_table.create 16 in
  let rec find_level visiting path =
    match Path_table.find_opt levels path with
    | Some level -> Some level
    | None when List.exists (Path.equal path) visiting -> None
    | None ->
        let level =
          List.fold_left
            (fun level (decrease : constraint_) ->
              if Path.equal decrease.caller path then
                Option.bind level (fun level ->
                    Option.map
                      (fun below -> max level (below + 1))
                      (find_level (path :: visiting) decrease.callee))
              else level)
            (Some 0) constraints
        in
        Option.iter (Path_table.replace levels path) level;
        level
  in
  List.fold_right
    (fun path found ->
      Option.bind found (fun found ->
          Option.map (fun level -> (path, level) :: found) (find_level [] path)))
    functions (Some [])

let find_ranking (summaries : (Path.t * summary) list) =
  let functions = List.map fst summaries in
  let ranked = List.map (fun (path, summary) -> (path, summary.ranked_parameters)) summaries in
  let rec build constraints components =
    match find_levels functions constraints with
    | Some levels -> Some (List.rev (`Levels levels :: components))
    | None -> (
        match find_largest_ranks constraints ranked with
        | Some sets ->
            build
              (List.filter (fun decrease -> not (decreases_strictly sets decrease)) constraints)
              (`Largest sets :: components)
        | None -> None)
  in
  Option.map
    (fun components ->
      List.map
        (fun path ->
          ( path,
            List.map
              (function
                | `Levels levels -> Level (Option.value (find_entry levels path) ~default:0)
                | `Largest sets -> Largest_rank (find_positions sets path))
              components ))
        functions)
    (build
       (List.concat_map
          (fun (caller, summary) ->
            List.concat_map
              (fun (site : site) ->
                if List.exists (Path.equal site.target) functions then
                  List.map (fun graph -> { caller; callee = site.target; graph }) site.graphs
                else [])
              summary.sites)
          summaries)
       [])

let decide (summaries : (Path.t * summary) list) =
  let calls =
    list_calls_without_decrease (List.map (fun (path, summary) -> (path, summary.sites)) summaries)
  in
  let ranking = if calls = [] then find_ranking summaries else None in
  List.map
    (fun (path, _) ->
      ( path,
        {
          calls_without_decrease =
            List.filter (fun (call : call) -> Path.equal call.caller path) calls;
          ranking;
        } ))
    summaries
