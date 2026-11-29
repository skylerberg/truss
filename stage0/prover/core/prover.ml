module Obligation = Obligation
module Lookups = Lookups

module Evaluation_table = Hashtbl.Make (Structural_key.Make (struct
  type t = Obligation.evaluation
end))

type proof =
  | Obligations of Obligation.outcome
  | Unsupported of {
      location : Obligation.location;
      construct : Catalog.Prover.construct;
      foreign : Path.t option;
    }
  | Not_proven_here

let list_integer_instances (lookups : Lookups.t) (path : Path.t) =
  let raw_generics =
    match Interface.Impls.read_signature lookups.interface path with
    | Some signature -> signature.generics
    | None -> (
        match Interface.Definition.find_interface lookups.interface path with
        | Some (Impl_interface iface) -> iface.impl_generics
        | Some (Type_interface iface) -> iface.type_generics
        | _ -> [])
  in
  let generics =
    List.filter_map
      (fun (generic : Types.generic) ->
        match generic.kind with
        | Type_generic bounds -> Some (generic.generic, Types.find_bound_integer_implementors bounds)
        | Value_generic -> None)
      raw_generics
  in
  let self =
    match path with
    | Method { owner; _ } ->
        [ (Types.make_self_parameter owner, Types.find_integer_implementors owner) ]
    | _ -> []
  in
  List.fold_left
    (fun instances ((parameter : Types.parameter), implementors) ->
      match implementors with
      | None -> instances
      | Some builtins ->
          List.concat_map
            (fun (shown, substitution) ->
              List.map
                (fun builtin ->
                  ( shown @ [ (parameter.name, builtin) ],
                    Types.bind_argument parameter
                      (Types.Type (Types.make_builtin builtin))
                      substitution ))
                builtins)
            instances)
    [ ([], Types.no_substitution) ]
    (self @ generics)
  |> List.filter (fun (shown, _) -> shown <> [])

let prove_for_instances lookups path prove_with =
  match list_integer_instances lookups path with
  | [] -> prove_with Types.no_substitution
  | instances ->
      let outcomes =
        List.map
          (fun (builtins, substitution) ->
            let outcome : Obligation.outcome = prove_with substitution in
            {
              outcome with
              obligations =
                List.map
                  (fun (obligation : Obligation.t) ->
                    { obligation with instance = { obligation.instance with builtins } })
                  outcome.obligations;
            })
          instances
      in
      Verify_items.merge_outcomes outcomes

let prove (lookups : Lookups.t) (key : Resolve.Names.key) =
  try
    let interface = lookups.interface.read_interface key
    and source = Env.read_source_at_key lookups key in
    match interface with
    | (Function_interface _ | Test_interface _)
      when Mir.find_code (lookups.mir.read_body_part key) = None ->
        Not_proven_here
    | Trait_interface _ | Error_interface _ -> Not_proven_here
    | Law_proof_interface _ -> (
        match Verify_items.verify_law_proof lookups source ~path:key.path with
        | Some outcome -> Obligations outcome
        | None -> Not_proven_here)
    | Impl_interface _ -> (
        let outcomes =
          List.filter_map
            (fun (builtins, substitution) ->
              Option.map
                (fun (outcome : Obligation.outcome) ->
                  {
                    outcome with
                    obligations =
                      List.map
                        (fun (obligation : Obligation.t) ->
                          { obligation with instance = { obligation.instance with builtins } })
                        outcome.obligations;
                  })
                (Verify_items.verify_impl ~substitution lookups source ~path:key.path))
            (match list_integer_instances lookups key.path with
            | [] -> [ ([], Types.no_substitution) ]
            | instances -> instances)
        in
        match outcomes with
        | [] -> Not_proven_here
        | _ -> Obligations (Verify_items.merge_outcomes outcomes))
    | Function_interface _ | Test_interface _ | Theorem_interface _ ->
        Obligations
          (prove_for_instances lookups key.path (fun substitution ->
               Verify.verify_function ~substitution lookups source ~path:key.path))
    | Constant_interface _ ->
        Obligations (Verify_items.verify_constant lookups source ~path:key.path)
    | Type_interface _ ->
        let has_clauses =
          match Mir.read_type_clauses lookups.mir key.path with
          | Some { form = { invariants = _ :: _; _ }; _ }
          | Some { form = { potential = Some _; _ }; _ } ->
              true
          | Some _ | None -> false
        in
        let has_defaults =
          match Mir.read_defaults lookups.mir key.path with
          | Some { form = _ :: _; _ } -> true
          | Some _ | None -> false
        in
        if has_clauses || has_defaults then
          Obligations (Verify_items.verify_type lookups source ~path:key.path)
        else Not_proven_here
  with Env.Unsupported { location; construct; foreign_definition } ->
    Unsupported { location; construct; foreign = foreign_definition }

type state = {
  site : Catalog.Prover.t;
  is_proven : bool;
  trusts_compiled_code : bool;
  failure : Catalog.Prover.t option;
}

let find_declared_evaluation : Logic.declaration -> Obligation.evaluation option = function
  | Constant (Evaluated evaluation, _) -> Some evaluation
  | Constant _ | Function _ | Datatype _ | Definition _ -> None

let list_evaluations = function
  | Obligations outcome ->
      List.sort_uniq compare
        (List.map (fun path -> Obligation.Constant_value path) outcome.evaluated_constants
        @ List.concat_map
            (fun (obligation : Obligation.t) ->
              List.filter_map find_declared_evaluation obligation.query.declarations)
            outcome.obligations)
  | Unsupported _ | Not_proven_here -> []

type posed_obligation = {
  site : Catalog.Prover.t;
  obligation : Obligation.t;
  query : Logic.query;
  has_run_result : bool;
  failed_runs : Catalog.Prover.failed_run list;
}

let rec state_value (declarations : Logic.declaration list) (term : Logic.term) (sort : Logic.sort)
    (value : Obligation.value) : Logic.term list =
  match (sort, value) with
  | Bool, Boolean holds -> [ Logic.equal term (Boolean holds) ]
  | Int, Integer number -> [ Logic.equal term (Integer number) ]
  | Float (exponent, significand), Float number ->
      [ Logic.equal term (Operations.make_float_literal (exponent, significand) number) ]
  | Type_sort ty, Elements items -> (
      let ty = Types.erase_views ty in
      let storage_model elem =
        let storage_ty =
          Types.Named
            { path = Well_known.make_builtin_type_path Storage; arguments = [ Types.Type elem ] }
        in
        let storage =
          Logic.Apply
            (Logic.Symbol.Field { type_ = ty; variant = None; field = "storage" }, [ term ])
        in
        Some (elem, Logic.Apply (Logic.Symbol.Model storage_ty, [ storage ]))
      in
      let sequence_parts =
        match (Encoding.find_array_shape ty, Encoding.find_storage_element ty, ty) with
        | Some (elem, _), _, _ | _, Some elem, _ ->
            Some (elem, Logic.Apply (Logic.Symbol.Model ty, [ term ]))
        | _, _, Types.Named { path; arguments = [ Types.Type elem ] } when Well_known.is List path
          ->
            storage_model elem
        | _, _, Types.Named { path; arguments = [] } when Well_known.is String path ->
            storage_model (Types.make_builtin UInt8)
        | _ -> None
      in
      match sequence_parts with
      | None -> []
      | Some (elem, model) ->
          let elem = Types.erase_views elem in
          let elem_sort = Encoding.sort_of elem in
          let method_sym method_ =
            Logic.Symbol.Function
              { callee = Well_known.make_method_path method_; type_arguments = [ Types.Type elem ] }
          in
          Logic.equal
            (Logic.Apply (method_sym Sequence_length, [ model ]))
            (Logic.int (List.length items))
          :: List.concat
               (List.mapi
                  (fun index item ->
                    state_value declarations
                      (Logic.Apply (method_sym Index_at, [ model; Logic.int index ]))
                      elem_sort item)
                  items))
  | Type_sort ty, Constructed { variant; fields } -> (
      match
        List.find_map
          (function
            | Logic.Datatype (declared, constructors) when Types.equal declared ty ->
                Some constructors
            | Datatype _ | Constant _ | Function _ | Definition _ -> None)
          declarations
      with
      | None | Some [ (Unit, []) ] -> []
      | Some constructors -> (
          match
            List.find_opt
              (fun ((constructor : Logic.symbol), _) ->
                match constructor with
                | Constructor { variant = declared; _ } -> declared = variant
                | _ -> false)
              constructors
          with
          | Some (constructor, selectors) ->
              Logic.Is (constructor, term)
              :: List.concat_map
                   (fun ((selector : Logic.symbol), field_sort) ->
                     match selector with
                     | Field { field; _ } -> (
                         match List.assoc_opt field fields with
                         | Some field_value ->
                             state_value declarations
                               (Logic.Apply (selector, [ term ]))
                               field_sort field_value
                         | None ->
                             Env.raise_bug "an evaluation gave no value for the field %s" field)
                     | _ -> Env.raise_bug "a datatype's selector is not a field")
                   selectors
          | None ->
              Env.raise_bug "an evaluation gave a variant that `%s` does not have" (Types.show ty)))
  | (Int | Bool | Float _ | Type_sort _ | Function_sort _), _ ->
      Env.raise_bug "an evaluation gave a value of another sort"

let pose_obligation runs site (obligation : Obligation.t) =
  List.fold_left
    (fun posed (declaration : Logic.declaration) ->
      match (declaration, find_declared_evaluation declaration) with
      | Constant (symbol, sort), Some evaluation -> (
          match Evaluation_table.find_opt runs evaluation with
          | Some (Obligation.Evaluated value) -> (
              match state_value obligation.query.declarations (Logic.Symbol symbol) sort value with
              | [] -> posed
              | facts ->
                  {
                    posed with
                    query = { posed.query with facts = posed.query.facts @ facts };
                    has_run_result = true;
                  })
          | Some (Unfinished stop | Failed stop) ->
              let failed : Catalog.Prover.failed_run =
                match evaluation with
                | Constant_value path -> Constant_run { path; stop }
                | Assertion _ -> Assertion_run stop
              in
              { posed with failed_runs = posed.failed_runs @ [ failed ] }
          | None -> posed)
      | _ -> posed)
    { site; obligation; query = obligation.query; has_run_result = false; failed_runs = [] }
    obligation.query.declarations

let make_request ({ query; _ } : posed_obligation) = Solver.make_request query

type posed =
  | Unreadable of Catalog.Prover.t
  | Posed of { obligations : posed_obligation list; failed_evaluations : Catalog.Prover.t list }

let pose ~runs proof =
  let runs = Evaluation_table.of_seq (List.to_seq runs) in
  match proof with
  | Not_proven_here -> Posed { obligations = []; failed_evaluations = [] }
  | Unsupported { location; construct; foreign } ->
      Unreadable (Unreadable { location; construct; foreign })
  | Obligations outcome ->
      Posed
        {
          obligations =
            List.map
              (fun (obligation : Obligation.t) ->
                pose_obligation runs
                  (Proves
                     {
                       location = obligation.location;
                       instance = obligation.instance;
                       obligation = obligation.obligation;
                     })
                  obligation)
              outcome.obligations;
          failed_evaluations =
            List.filter_map
              (fun path ->
                match Evaluation_table.find_opt runs (Constant_value path) with
                | Some (Failed stop) -> Some (Catalog.Prover.Unevaluated { path; stop })
                | Some (Evaluated _ | Unfinished _) | None -> None)
              outcome.evaluated_constants;
        }

let list_posed = function Unreadable _ -> [] | Posed { obligations; _ } -> obligations
let list_requests posed = List.map make_request (list_posed posed)

let find_refutation (posed : posed_obligation) : Solver.answer -> Logic.term option = function
  | Proven -> None
  | Falsifiable | Unknown _ -> posed.obligation.refutation

let list_refutation_requests posed answers =
  List.filter_map
    (fun ((posed : posed_obligation), answer) ->
      Option.map
        (fun refutation -> Solver.make_refutation_request { posed.query with goal = refutation })
        (find_refutation posed answer))
    (List.combine (list_posed posed) answers)

let explain_failure (posed : posed_obligation) answer ~is_refuted : Catalog.Prover.failure option =
  match answer with
  | Solver.Proven -> None
  | (Falsifiable | Unknown _) when is_refuted -> Some Refuted
  | Falsifiable -> Some (Falsifiable { failed_runs = posed.failed_runs })
  | Unknown unknown ->
      Some
        (Undecided
           {
             unknown =
               (match unknown with
               | Solver.Out_of_steps -> Out_of_steps
               | Incomplete reason -> Incomplete reason);
             has_untriggered_fact = posed.obligation.has_untriggered_written_fact;
             failed_runs = posed.failed_runs;
           })

let fail_site failure =
  { site = failure; is_proven = false; trusts_compiled_code = false; failure = Some failure }

let list_states posed ~answers ~refutations =
  match posed with
  | Unreadable failure -> [ fail_site failure ]
  | Posed { obligations; failed_evaluations } ->
      let refutations = Queue.of_seq (List.to_seq refutations) in
      List.map2
        (fun (posed : posed_obligation) answer ->
          let { site; obligation; _ } = posed in
          let is_refuted =
            Option.is_some (find_refutation posed answer) && Queue.pop refutations = Solver.Proven
          in
          let explained = explain_failure posed answer ~is_refuted in
          {
            site;
            is_proven = explained = None;
            trusts_compiled_code = answer = Solver.Proven && posed.has_run_result;
            failure =
              Option.map
                (fun failure ->
                  Catalog.Prover.Unproven
                    {
                      location = obligation.location;
                      instance = obligation.instance;
                      obligation = obligation.obligation;
                      failure;
                      withheld = obligation.withheld;
                      cited =
                        Option.map
                          (fun ((key : Resolve.Names.key), origin) : Catalog.Prover.quoted ->
                            { key; origin })
                          obligation.cited;
                    })
                explained;
          })
        obligations answers
      @ List.map fail_site failed_evaluations

module For_testing = struct
  let list_queries posed =
    List.map
      (fun (obligation : posed_obligation) ->
        (obligation.site, Solver.show_input (make_request obligation)))
      (list_posed posed)
end
