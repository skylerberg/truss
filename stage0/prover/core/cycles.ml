let make_call_edges_lookups (env : Env.t) : Mir.Call_edges.lookups =
  { interface = env.lookups.interface; mir = env.lookups.mir }

let classify_omitted (env : Env.t) (default : Path.t option) : Catalog.Prover.omitted option =
  Option.map
    (fun (default : Path.t) : Catalog.Prover.omitted ->
      match default with
      | Default { owner; variant = None; name }
        when Option.is_none (Interface.Definition.find_type_interface env.lookups.interface owner)
        ->
          Omitted_argument name
      | _ -> Omitted_field (Path.show_name default))
    default

let make_dependency (env : Env.t) (dep : Mir.Call_edges.dependency) : Catalog.Prover.dependency =
  let kind : Catalog.Prover.dependency_kind =
    match dep.kind with Read -> Reads | Direct_call -> Calls | Passed _ -> Uses
  in
  { kind; path = dep.path; omitted = classify_omitted env dep.default }

let has_proof_cycle (env : Env.t) =
  List.exists
    (fun member -> not (Env.is_in_recursion_group env member))
    (env.lookups.list_proof_group env.node)

let is_proven_by_induction (env : Env.t) (impl : Path.t) =
  match Interface.Definition.find_impl_interface env.lookups.interface impl with
  | Some { for_type = Named { path; _ }; _ } -> List.exists (Path.equal path) env.inductive_heads
  | Some _ | None -> false

let list_impls_of_required_traits (env : Env.t) =
  match Interface.Definition.find_impl_interface env.lookups.interface env.node with
  | Some impl ->
      List.filter_map
        (fun required -> Option.map fst (Encoding.find_impl env required impl.for_type))
        (Interface.Properties.list_bound_closure env.lookups.interface ~self:impl.for_type
           impl.implements)
  | None -> []

let proves_laws (env : Env.t) =
  match Interface.Definition.find_interface env.lookups.interface env.node with
  | Some (Interface.Environment.Law_proof_interface _) -> true
  | Some _ | None ->
      Option.is_some (Interface.Definition.find_impl_interface env.lookups.interface env.node)

let check_constant (env : Env.t) (source : Env.source) (path : Path.t) (code : Mir.t) : Vc.block =
  if env.lookups.list_recursion_group env.node = [] then []
  else
    let dependencies =
      Mir.Call_edges.list_dependencies (make_call_edges_lookups env) Types.no_substitution code
    in
    List.concat_map
      (fun (dep : Mir.Call_edges.dependency) ->
        if not (Env.is_in_recursion_group env dep.path) then []
        else
          let location = Env.locate env source dep.origin in
          Vc.assert_check
            (Vc.make_check location
               (Constant_cycle { cyclic = path; dependency = make_dependency env dep })
               (Logic.Boolean false)))
      dependencies

let check_instance_uses (env : Env.t) (source : Env.source) (path : Path.t) : Vc.block =
  let uses = Mir.Call_edges.list_instance_uses (make_call_edges_lookups env) env.node in
  let reported = ref [] in
  List.concat_map
    (fun ({ used; dependencies } : Mir.Call_edges.instance_use) ->
      match List.find_opt (Env.is_in_proof_cycle env) dependencies with
      | Some dependency when not (List.exists (Path.equal dependency) !reported) ->
          reported := dependency :: !reported;
          let location =
            match used.origin with
            | Some origin -> Env.locate env source origin
            | None -> Obligation.Whole_definition
          in
          Vc.assert_check
            (Vc.make_check location
               (Circular_proof (Circular_instance { type_ = used.type_; dependency; cyclic = path }))
               (Logic.Boolean false))
      | Some _ | None -> [])
    uses

let check_assumed_laws (env : Env.t) (source : Env.source) : Vc.block =
  let required = list_impls_of_required_traits env in
  let assumes_its_own = proves_laws env in
  let laws = Mir.Call_edges.list_assumed_laws (make_call_edges_lookups env) env.node in
  List.concat_map
    (fun (assumed : Mir.Call_edges.assumed_laws) ->
      if
        Env.is_in_proof_cycle env assumed.impl
        && (not (is_proven_by_induction env assumed.impl))
        && (assumed.is_assumed_by_the_callee
           || (assumes_its_own && not (List.exists (Path.equal assumed.impl) required)))
      then
        let location =
          match assumed.origin with
          | Some origin -> Env.locate env source origin
          | None -> Obligation.Whole_definition
        in
        Vc.assert_check
          (Vc.make_check location
             (Circular_proof (Circular_laws { trait = assumed.trait; type_ = assumed.type_ }))
             (Logic.Boolean false))
      else [])
    laws

let has_circular_clause lookups group member =
  List.exists
    (fun (dep : Mir.Call_edges.dependency) -> List.exists (Path.equal dep.path) group)
    (Mir.Call_edges.list_invariant_dependencies lookups member
    @ Mir.Call_edges.list_potential_dependencies lookups member)

let check_function (env : Env.t) (source : Env.source) (path : Path.t) : Vc.block =
  let laws = check_assumed_laws env source in
  let default_cycles =
    if env.lookups.list_recursion_group env.node = [] then []
    else
      match Mir.find_code (env.lookups.mir.read_body_part source.key) with
      | None -> []
      | Some code ->
          let dependencies =
            Mir.Call_edges.list_dependencies (make_call_edges_lookups env) Types.no_substitution
              code
          in
          List.concat_map
            (fun (dep : Mir.Call_edges.dependency) ->
              if Option.is_some dep.default && Env.is_in_recursion_group env dep.path then
                let location = Env.locate env source dep.origin in
                Vc.assert_check
                  (Vc.make_check location
                     (Constant_cycle { cyclic = path; dependency = make_dependency env dep })
                     (Logic.Boolean false))
              else [])
            dependencies
  in
  let contracts =
    if (not (has_proof_cycle env)) || proves_laws env then []
    else
      let lookups = make_call_edges_lookups env in
      let written = Mir.Call_edges.list_contract_dependencies lookups env.node in
      let is_written (inherited : Mir.Call_edges.dependency) =
        List.exists
          (fun (dep : Mir.Call_edges.dependency) -> Path.equal dep.path inherited.path)
          written
      in
      let own_contract =
        List.concat_map
          (fun (dep : Mir.Call_edges.dependency) ->
            if not (Env.is_in_proof_cycle env dep.path) then []
            else
              let location = Env.locate env source dep.origin in
              Vc.assert_check
                (Vc.make_check location
                   (Circular_proof
                      (Circular_contract { cyclic = path; dependency = make_dependency env dep }))
                   (Logic.Boolean false)))
          written
      in
      let inherited_contract =
        List.concat_map
          (fun (dep : Mir.Call_edges.dependency) ->
            if (not (Env.is_in_proof_cycle env dep.path)) || is_written dep then []
            else
              Vc.assert_check
                (Vc.make_check Obligation.Whole_definition
                   (Circular_proof
                      (Circular_inherited_contract
                         { cyclic = path; dependency = make_dependency env dep }))
                   (Logic.Boolean false)))
          (Mir.Call_edges.list_inherited_contract_dependencies lookups env.node)
      in
      let instances = check_instance_uses env source path in
      match own_contract @ inherited_contract @ instances with
      | [] -> []
      | circular ->
          let group = env.lookups.list_proof_group env.node in
          if List.exists (has_circular_clause lookups group) group then [] else circular
  in
  laws @ default_cycles @ contracts

let check_type (env : Env.t) (source : Env.source) (path : Path.t) (ty : Types.ty) : Vc.block =
  if not (has_proof_cycle env) then []
  else
    let lookups = make_call_edges_lookups env in
    let check_deps clause deps =
      List.concat_map
        (fun (dep : Mir.Call_edges.dependency) ->
          if not (Env.is_in_proof_cycle env dep.path) then []
          else
            let location = Env.locate env source dep.origin in
            Vc.assert_check
              (Vc.make_check location
                 (Circular_proof
                    (Circular_clause { clause; type_ = ty; dependency = make_dependency env dep }))
                 (Logic.Boolean false)))
        deps
    in
    check_deps Invariant_clause (Mir.Call_edges.list_invariant_dependencies lookups env.node)
    @ check_deps Potential_clause (Mir.Call_edges.list_potential_dependencies lookups env.node)
    @ check_instance_uses env source path

let check_impl (env : Env.t) (source : Env.source) (_path : Path.t) : Vc.block =
  check_assumed_laws env source
