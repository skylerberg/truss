let allows (env : Env.t) capability = Types.may_use capability env.available

let allows_panic (env : Env.t) =
  List.exists
    (function
      | Types.Built_in Language.Builtin_capability.Panic
      | Types.Capability_unless { capability = Built_in Panic; _ }
      | Types.Capability_unless_values (Built_in Panic) ->
          true
      | _ -> false)
    (Types.list_capabilities env.available)

let may_use_unconditionally (env : Env.t) capability (uses : Types.capability_set) =
  List.exists
    (function
      | Types.Capability_unless_values _ -> false
      | cap ->
          Types.may_use capability
            (Conditions.decide_available env.lookups ~current:env.current ~condition:env.condition
               (Types.make_capability_set [ cap ])))
    (Types.list_capabilities uses)

let requires_conditional_check (env : Env.t) ~is_spec (callee_uses : Types.capability_set) cap =
  if is_spec then true
  else
    let base = Types.find_base cap in
    Types.may_use base callee_uses && not (allows env base)

let enter_pure (runner : Spec.runner) : Spec.runner =
  {
    runner with
    env =
      {
        runner.env with
        available = Types.no_capabilities;
        declared_uses = None;
        ruled_out = None;
        terminates = true;
      };
  }

let enter_capabilities (runner : Spec.runner) (uses : Types.capability_set) : Spec.runner =
  let env = runner.env in
  let available =
    Conditions.decide_available env.lookups ~current:env.current ~condition:env.condition uses
  in
  let terminates = not (Types.may_use (Built_in Run_forever) available) in
  { runner with env = { env with available; declared_uses = None; ruled_out = None; terminates } }

let make_panic_check location obligation goal =
  Vc.make_check ~guarded_by:(Built_in Panic) location obligation goal

let check_panic (env : Env.t) location obligation goal =
  if allows_panic env then [] else [ make_panic_check location obligation goal ]

let make_termination_check location obligation goal =
  Vc.make_check ~guarded_by:(Built_in Run_forever) location obligation goal

let check_ruled_out_call vc (env : Env.t) location (callee : Callee.t) =
  match env.ruled_out with
  | Some { capability; condition }
    when (not (allows env capability)) && may_use_unconditionally env capability callee.uses ->
      Vc.emit_assert vc
        (Vc.make_check ~guarded_by:capability location
           (Uses_where_ruled_out { capability; call = { at = location; callee = None }; condition })
           (Logic.Boolean false))
  | Some _ | None -> ()

let check_unmeasured_loop vc (env : Env.t) location =
  match env.ruled_out with
  | Some { capability = Built_in Run_forever; condition } ->
      Vc.emit_assert vc
        (make_termination_check location
           (Unmeasured_loop_where_ruled_out { condition })
           (Logic.Boolean false))
  | Some _ | None ->
      Vc.emit_assert vc
        (make_termination_check location Loop_measure_may_not_decrease (Logic.Boolean false))
