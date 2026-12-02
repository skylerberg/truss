type checked = {
  form : Core.t;
  tables : Tables.published;
  used_packages : Path.package list;
  places_without_keyword : (Syntax.id * Language.Mode.t) list;
  mode_keywords : (Source.node_id * Source.node_id) list;
  capability_uses : Types.capability_set;
}

type contract = { checked : checked; counts : Form.counts }

let no_output : State.env =
  {
    output = None;
    specification = false;
    self = None;
    self_mode = Language.Mode.Read;
    loop_element = None;
    compile_time = false;
    in_quantifier = false;
    binds_view = false;
  }

let constant_expression : State.env = { no_output with compile_time = true }

let check_block state (env : State.env) (written : Syntax.block) =
  let rec check_statements = function
    | [] -> (
        match env.output with
        | Some (Returns output) ->
            if not (State.unify state output Types.unit) then
              State.report state
                (Body_ends_without_value
                   { body = Written written.id; output = State.normalize_known state output })
        | _ -> ())
    | [ (last : Syntax.statement) ] ->
        Solver.run_in_statement state env (Written last.id) (fun () ->
            match (last.kind, env.output) with
            | Expression _, Some (Returns output) when State.resolve state output = Types.unit ->
                Statements.check_statement state env last ~last:false
            | Expression value, Some (Returns output) -> Expressions.check state env value output
            | Expression value, Some (Lends part) ->
                State.mark_lent_tails state value;
                Expressions.check state env value part
            | _, Some (Returns output) ->
                Statements.check_statement state env last ~last:true;
                if
                  not
                    (Statements.statement_diverges state last || State.unify state output Types.unit)
                then
                  State.report state
                    (Last_statement_without_value
                       { statement = Written last.id; output = State.normalize_known state output })
            | _ -> Statements.check_statement state env last ~last:false)
    | (first : Syntax.statement) :: rest ->
        Solver.run_in_statement state env (Written first.id) (fun () ->
            Statements.check_statement state env first ~last:false);
        check_statements rest
  in
  Solver.run_in_statement state env (Written written.id) (fun () ->
      check_statements written.statements)

let declare_parameters state (written : Syntax.parameter list) (signature : Types.signature) =
  List.iter
    (fun (parameter : Syntax.parameter) ->
      match parameter.kind with
      | Named_parameter { name; _ } -> (
          match
            List.find_opt
              (fun (info : Types.parameter_info) -> info.name = name.text)
              signature.parameters
          with
          | Some info -> State.declare state name info.type_ ~binding:Parameter ~mode:info.mode
          | None -> ())
      | Self_parameter _ | Parameter_error -> ())
    written

let classify_self_mode (signature : Types.signature) =
  match signature.receiver with Some (mode, _) -> mode | None -> Language.Mode.Read

let check_clauses state env ~uses (clauses : Syntax.clause list) =
  List.iter
    (fun (clause : Syntax.clause) ->
      Clauses.check_under_condition state ~id:clause.id clause.condition (fun () ->
          match clause.kind with
          | Requires value | Ensures value -> Clauses.check_condition state env value
          | Decreases measures -> Clauses.check_measures state env measures
          | Cost cost ->
              Clauses.check_cost state env cost;
              if cost.resource = Metric Time then Clauses.check_time_terminates state clause ~uses
          | Uses uses ->
              List.iter
                (fun (use : Syntax.capability_use) ->
                  List.iter (Clauses.check_condition state env) use.unless_values)
                uses
          | Modifies _ | Clause_error -> ()))
    clauses

let check_callback_contracts state env (written : Syntax.parameter list)
    (signature : Types.signature) =
  let env = { env with State.specification = true } in
  List.iter
    (fun (parameter : Syntax.parameter) ->
      match parameter.kind with
      | Named_parameter { name; type_ = { kind = Function_type { inputs; clauses; _ }; _ }; _ }
        when List.for_all (fun (input : Syntax.function_input) -> Option.is_some input.name) inputs
             && List.exists
                  (fun (clause : Syntax.clause) ->
                    match clause.kind with Requires _ | Ensures _ -> true | _ -> false)
                  clauses -> (
          match
            List.find_opt
              (fun (info : Types.parameter_info) -> info.name = name.text)
              signature.parameters
          with
          | Some { type_ = Types.Function elaborated; _ } ->
              List.iter2
                (fun (input : Syntax.function_input) (mode, type_) ->
                  Option.iter
                    (fun input_name -> State.declare state input_name type_ ~binding:Let ~mode)
                    input.name)
                inputs elaborated.inputs;
              let check_clause env (value : Syntax.expression) =
                Solver.run_in_statement state env (Written value.id) (fun () ->
                    Expressions.check state env value Types.bool)
              in
              List.iter
                (fun (clause : Syntax.clause) ->
                  match clause.kind with
                  | Requires value -> check_clause env value
                  | Ensures value ->
                      check_clause { env with output = Some (Returns elaborated.output) } value
                  | _ -> ())
                clauses
          | _ -> ())
      | _ -> ())
    written

let check_defaults state env (written : Syntax.parameter list) (signature : Types.signature) =
  List.iter
    (fun (parameter : Syntax.parameter) ->
      match parameter.kind with
      | Named_parameter { name; default; _ } -> (
          match
            ( List.find_opt
                (fun (info : Types.parameter_info) -> info.name = name.text)
                signature.parameters,
              default )
          with
          | Some info, Some value ->
              Solver.run_in_statement state env (Written value.id) (fun () ->
                  let actual = Expressions.check_expression state env ~expected:info.type_ value in
                  Conversions.coerce state env ~argument:info.mode value ~actual
                    ~expected:info.type_);
              Constant.check_value state value
          | Some { has_default = true; _ }, None ->
              State.raise_bug "`%s` has no default, and its signature has one" name.text
          | (Some _ | None), _ -> ())
      | Self_parameter _ | Parameter_error -> ())
    written

let make_function_env (signature : Types.signature) : State.env =
  {
    output = Some signature.output;
    specification = signature.specification_only;
    self = Option.map snd signature.receiver;
    self_mode = classify_self_mode signature;
    loop_element = None;
    compile_time = false;
    in_quantifier = false;
    binds_view = false;
  }

let proof_env : State.env =
  { no_output with specification = true; output = Some (Returns Types.unit) }

let read_effective_signature (state : State.state) =
  match Signatures.read state.signatures state.lookups.interface state.key.path with
  | Some signature -> signature
  | None -> State.raise_bug "a function with an interface has no signature"

let check_function_contract state (written : Syntax.signature) (signature : Types.signature) =
  let env = make_function_env signature in
  declare_parameters state written.parameters signature;
  check_defaults state
    { constant_expression with specification = signature.specification_only }
    written.parameters signature;
  check_callback_contracts state env written.parameters signature;
  check_clauses state env ~uses:signature.uses written.clauses

let make_bit_vector_check state : Core_walk.visit =
  let check_names (value : Core.expression) =
    Core_walk.walk_expression
      {
        Core_walk.ignore_all with
        place =
          (function
          | Local { type_; origin; _ }
            when not (Types.is_builtin Bool type_ || Types.find_integer_range type_ <> None) ->
              State.report state (Not_bit_vector { at = origin; type_ })
          | _ -> ());
      }
      value
  in
  {
    Core_walk.ignore_all with
    statement =
      (function
      | { kind = Assert { condition; by = Some Bit_vector }; _ } -> check_names condition.value
      | _ -> ());
  }

let check_contract_parts (state : State.state)
    (elaborated : Interface.Environment.elaborated_interface)
    ~(has_syntax_error : Names.Parts.part -> bool) =
  match (state.definition.kind, elaborated.interface) with
  | (Function { signature; _ } | Method_declaration signature), Function_interface _ ->
      check_function_contract state signature (read_effective_signature state)
  | Type_definition { body = type_body; clauses; _ }, Type_interface interface -> (
      let self =
        Types.Named
          {
            path = state.key.path;
            arguments = Types.list_generic_arguments interface.type_generics;
          }
      in
      let env : State.env = { no_output with specification = true; self = Some self } in
      List.iter
        (fun (clause : Syntax.type_clause) ->
          match clause.kind with
          | Type_invariant value ->
              Solver.run_in_statement state env (Written value.id) (fun () ->
                  Expressions.check state env value Types.bool)
          | Potential value -> Clauses.check_integer state env value ~subject:Potential
          | Derives _ -> ())
        clauses;
      let check_defaults (fields : Syntax.field list) (lowered_fields : Types.field list) =
        List.iter
          (fun (field : Syntax.field) ->
            match field.kind with
            | Field_declaration { name; default = Some value; _ } -> (
                match
                  List.find_opt
                    (fun (elaborated : Types.field) -> elaborated.field_name = name.text)
                    lowered_fields
                with
                | Some elaborated ->
                    Solver.run_in_statement state constant_expression (Written value.id) (fun () ->
                        Expressions.check state constant_expression value elaborated.field_type);
                    Constant.check_value state value
                | None -> ())
            | _ -> ())
          fields
      in
      match (type_body, interface.shape) with
      | Fields fields, Record lowered_fields -> check_defaults fields lowered_fields
      | Variants variants, Sum lowered_variants ->
          List.iter
            (fun (variant : Syntax.variant) ->
              match
                ( variant.fields,
                  List.find_opt
                    (fun (elaborated : Types.variant) ->
                      elaborated.variant_name = variant.name.text)
                    lowered_variants )
              with
              | Some fields, Some { fields = Some lowered_fields; _ } ->
                  check_defaults fields lowered_fields
              | _ -> ())
            variants
      | _ -> ())
  | Trait { members; _ }, Trait_interface _ ->
      let self = Types.Parameter (Types.make_self_parameter state.key.path) in
      List.iteri
        (fun index (line : Syntax.trait_member Syntax.node) ->
          match line.kind with
          | Law law ->
              let env : State.env = { no_output with specification = true; self = Some self } in
              List.iter
                (fun (parameter : Syntax.parameter) ->
                  match parameter.kind with
                  | Named_parameter { name; type_; _ } ->
                      State.declare state name
                        (Interface.Elaborator.elaborate_type (State.read_context state) type_)
                        ~binding:Let ~mode:Language.Mode.Read
                  | _ -> ())
                law.parameters;
              List.iter
                (fun (requirement : Syntax.expression) ->
                  Solver.run_in_statement state env (Written requirement.id) (fun () ->
                      Expressions.check state env requirement Types.bool))
                law.requires;
              if not (has_syntax_error (Member_body index)) then
                check_block state { env with output = Some (Returns Types.bool) } law.body
          | Associated_type _ | Associated_capability _ | Trait_member_error -> ())
        members
  | Constant { value; _ }, Constant_interface constant -> begin
      let env =
        {
          constant_expression with
          specification = Option.is_some (Types.find_specification_only_type constant.constant_type);
        }
      in
      Solver.run_in_statement state env (Written value.id) (fun () ->
          Expressions.check state env value constant.constant_type);
      Constant.check_value state value
    end
  | Theorem { parameters; clauses; _ }, Theorem_interface signature ->
      declare_parameters state parameters signature;
      check_clauses state proof_env ~uses:Types.no_capabilities clauses
  | _ -> ()

type body_part = { written : Syntax.block; parameters : Syntax.parameter list; is_proof : bool }

let find_body_part (definition : Syntax.definition) =
  match definition.kind with
  | Function { signature; body = written } ->
      Some { written; parameters = signature.parameters; is_proof = false }
  | Test { body = written; _ } -> Some { written; parameters = []; is_proof = false }
  | Theorem { parameters; body = written; _ } -> Some { written; parameters; is_proof = true }
  | Law_proof { body = written; _ } -> Some { written; parameters = []; is_proof = true }
  | Method_declaration _ | Type_definition _ | Trait _ | Constant _ | Impl _ | Capability _
  | Definition_error _ ->
      None

let check_body_part state (part : body_part) (signature : Types.signature option) =
  match signature with
  | Some signature ->
      declare_parameters state part.parameters signature;
      check_block state (make_function_env signature) part.written
  | None -> check_block state proof_env part.written

let list_used_packages (resolved : Resolve.resolved) ~evidence_packages (form : Core.t) =
  let named =
    List.filter_map
      (function
        | Some (Resolve.Definition (_, path) | Variant (path, _)) -> Some (Path.locate_package path)
        | Some (Module { module_; _ }) -> Some module_.package
        | _ -> None)
      (Array.to_list resolved.names)
  in
  let called = ref evidence_packages in
  Core_walk.walk_definition
    {
      Core_walk.ignore_all with
      callee =
        (fun callee ->
          match callee.target with
          | Trait_method { trait; evidence; _ } ->
              called :=
                Path.locate_package trait.trait
                ::
                (match evidence with
                | Impl { impl; _ } -> [ Path.locate_package impl ]
                | _ -> [])
                @ !called
          | _ -> ());
    }
    form.definition;
  List.sort_uniq compare (named @ !called)

let list_law_parameters (lookups : Lookups.t) (interface : Interface.Environment.interface) =
  match interface with
  | Law_proof_interface { trait; law; for_type; _ } -> (
      match Interface.Definition.find_trait_interface lookups.interface trait.trait with
      | Some trait_interface ->
          let substitution =
            Types.make_trait_substitution trait_interface.trait_generics ~self:for_type trait
          in
          List.map
            (fun (name, type_) -> (name, Types.substitute substitution type_))
            (Option.value ~default:[] (List.assoc_opt law trait_interface.laws))
      | None -> [])
  | _ -> []

let start (lookups : Lookups.t) (key : Names.key) (definition : Syntax.definition) ~sections =
  let resolved =
    Resolve.merge (List.map (fun section -> lookups.read_resolved section key) sections)
  in
  let elaborated = lookups.read_elaborated_interface key in
  let module_ = key.module_ in
  let context =
    Interface.Elaborator.create lookups.elaboration resolved
      (Interface.Impls.read_scope lookups.interface key)
  in
  let state : State.state =
    {
      lookups;
      key;
      package = module_.package;
      definition;
      resolved;
      order = lookups.names.read_order key;
      signatures = Signatures.create ();
      visible_packages = lazy (Names.list_visible_packages lookups.names module_.package);
      tables = Tables.create (definition.id + 1);
      diagnostics = [];
      unifier =
        Unify.create ~context ~list_rigid_members:(fun context rigid ->
            Interface.Properties.list_rigid_members lookups.interface
              ~list_bounds:(Interface.Elaborator.list_known_bounds context)
              rigid);
      locals = Hashtbl.create 32;
      law_parameters = list_law_parameters lookups elaborated.interface;
      frames = [];
      locals_read = [];
      keyword_modes = [];
      places_without_keyword = [];
      mode_keywords = [];
      lent_parts = Hashtbl.create 4;
      lent_tails = Hashtbl.create 4;
      lambdas = [];
      unsolved = None;
      capability_constraints = [];
      capability_solution = None;
      evidence_packages = [];
      final_type_checks = [];
      log = [];
      annotatable = Hashtbl.create 8;
      goals = [];
    }
  in
  (state, elaborated, context)

let infer (state : State.state) context check =
  Solver.run_in_statement state no_output (Written state.definition.id) check;
  List.iter (fun check -> check ()) (List.rev state.final_type_checks);
  let report_interface_diagnostics diagnostics =
    state.diagnostics <-
      List.rev_map (fun diagnostic -> Catalog.Inference (Interface diagnostic)) diagnostics
      @ state.diagnostics
  in
  report_interface_diagnostics (Interface.Elaborator.list_diagnostics context);
  report_interface_diagnostics
    (Interface.Check.list_application_diagnostics state.lookups.interface ~from:state.key.module_
       ~list_bounds:(State.lookup_bounds state)
       (Interface.Elaborator.list_applications context))

let list_distinct_diagnostics (state : State.state) =
  let reported = Hashtbl.create 16 in
  List.filter
    (fun diagnostic ->
      let description = Catalog.describe diagnostic in
      (not (Hashtbl.mem reported description))
      && begin
        Hashtbl.add reported description ();
        true
      end)
    (List.rev state.diagnostics)

let complete (state : State.state) ~build ~check_built =
  let finalize () =
    Tables.map ~map_type:(State.finalize_type state) ~map_argument:(State.finalize_argument state)
      ~map_capabilities:(State.finalize_capabilities state)
      state.tables
  in
  let is_clean tables = state.diagnostics = [] && not (Tables.exists_type Types.is_error tables) in
  let tables = finalize () in
  let built = if is_clean tables then Some (build tables) else None in
  let capability_uses =
    match built with
    | Some built -> Some (check_built built)
    | None ->
        state.capability_solution <- Some (Hashtbl.create 1);
        None
  in
  let has_capability_variables = state.unifier.capability_variable_count > 0 in
  let tables = if has_capability_variables then finalize () else tables in
  match (built, capability_uses) with
  | Some built, Some capability_uses when is_clean tables ->
      Ok
        ( (if has_capability_variables then build tables else built),
          Tables.publish tables,
          capability_uses )
  | _ -> Error (list_distinct_diagnostics state)

let reject_pattern_errors (warnings : Catalog.diagnostic list) checked =
  if List.exists Catalog.is_error warnings then Error warnings else Ok (checked, warnings)

let check_contract (lookups : Lookups.t) (key : Names.key) =
  let definition = lookups.names.read_definition key in
  let is_constant = Names.is_constant (lookups.names.read_declaration key).kind in
  let broken_parts = lookups.names.list_broken_parts key in
  let has_syntax_error part = List.mem part broken_parts in
  if has_syntax_error Header || (is_constant && has_syntax_error Body) then Error []
  else
    let state, elaborated, context =
      start lookups key definition
        ~sections:(if is_constant then Resolve.sections else [ Interface; Contract ])
    in
    infer state context (fun () -> check_contract_parts state elaborated ~has_syntax_error);
    Exported_parts.check state;
    Result.bind
      (complete state
         ~build:(fun tables ->
           Form.build_contract lookups ~signatures:state.signatures ~resolved:state.resolved ~tables
             ~context ~package:state.package ~key ~definition ~elaborated
             ~law_parameters:state.law_parameters ~has_syntax_error)
         ~check_built:(fun ((form : Core.t), _) ->
           Core_walk.walk_definition (make_bit_vector_check state) form.definition;
           Capabilities.check_contract state form))
      (fun ((form, counts), tables, capability_uses) ->
        reject_pattern_errors
          (Patterns.check_contract lookups key form)
          {
            checked =
              {
                form;
                tables;
                used_packages =
                  list_used_packages state.resolved ~evidence_packages:state.evidence_packages form;
                places_without_keyword = state.places_without_keyword;
                mode_keywords = state.mode_keywords;
                capability_uses;
              };
            counts;
          })

let check_body (lookups : Lookups.t) (key : Names.key) (contract : contract) =
  let definition = lookups.names.read_definition key in
  match find_body_part definition with
  | None -> Ok (contract.checked, [])
  | Some _ when List.mem Names.Parts.Body (lookups.names.list_broken_parts key) -> Error []
  | Some part ->
      let state, _, context = start lookups key definition ~sections:Resolve.sections in
      let signature = Signatures.read state.signatures lookups.interface key.path in
      infer state context (fun () -> check_body_part state part signature);
      Result.bind
        (complete state
           ~build:(fun tables ->
             Form.build_body lookups ~signatures:state.signatures ~resolved:state.resolved ~tables
               ~context ~package:state.package ~law_parameters:state.law_parameters
               ~counts:contract.counts ~signature part.written)
           ~check_built:(fun body ->
             Core_walk.walk_block (make_bit_vector_check state) body;
             Capabilities.check_body state ~is_proof:part.is_proof body))
        (fun (body, tables, capability_uses) ->
          let form = Form.attach_body contract.checked.form body in
          reject_pattern_errors
            (Patterns.check_body lookups key body)
            {
              form;
              tables = Tables.union_published tables contract.checked.tables;
              used_packages =
                List.sort_uniq compare
                  (contract.checked.used_packages
                  @ list_used_packages state.resolved ~evidence_packages:state.evidence_packages
                      form);
              places_without_keyword =
                state.places_without_keyword @ contract.checked.places_without_keyword;
              mode_keywords = state.mode_keywords @ contract.checked.mode_keywords;
              capability_uses =
                Types.union_capabilities capability_uses contract.checked.capability_uses;
            })
