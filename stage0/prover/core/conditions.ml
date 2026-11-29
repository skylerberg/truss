type decision = Always | In_run of Types.condition | Elsewhere of Types.condition option

let implies (lookups : Lookups.t) ~current premise conclusion =
  Interface.Impls.implies_condition lookups.interface
    ~list_bounds:(Env.list_definition_bounds lookups ~current ~condition:[])
    premise conclusion

let decide_available lookups ~current ~condition (uses : Types.capability_set) =
  Types.make_capability_set
    (List.filter
       (function
         | Types.Capability_unless { unless; _ } -> not (implies lookups ~current condition unless)
         | _ -> true)
       (Types.list_capabilities uses))

let decide (env : Env.t) ~substitution (holds_when : Types.condition) =
  match holds_when with
  | [] -> Always
  | _ -> (
      match
        Interface.Impls.decide_condition env.lookups.interface
          ~list_bounds:(Env.list_definition_bounds env.lookups ~current:env.current ~condition:[])
          (Types.substitute_condition substitution holds_when)
      with
      | None -> Elsewhere None
      | Some [] -> Always
      | Some undecided ->
          if implies env.lookups ~current:env.current env.condition undecided then In_run undecided
          else Elsewhere (if env.condition = [] then Some undecided else None))

let find_obligation_condition = function
  | Always -> Some []
  | In_run undecided -> Some undecided
  | Elsewhere _ -> None
