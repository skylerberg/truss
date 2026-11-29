type call_kind =
  | Contract_call of {
      source : Env.source;
      origin : Core.origin;
      definition : Callee.definition;
      contract : Contracts.contract;
      changed : (int * Logic.term) list;
      result : Logic.term;
      result_type : Types.ty;
      final : Logic.term option;
      is_recursive : bool;
      eval_clause : Contracts.clauses -> Mir.formula -> Logic.term;
    }
  | Without_contract

val spend_call :
  Vc.builder ->
  Charges.tracker ->
  Store.t ->
  Callee.t ->
  Store.passed_arg list ->
  call_kind ->
  Store.t

val spend_indirect_call :
  Vc.builder ->
  Charges.tracker ->
  Store.t ->
  location:Obligation.location ->
  Types.function_type ->
  Logic.term ->
  Store.passed_arg list ->
  changed:(int * Logic.term) list ->
  result_type:Types.ty ->
  result:Logic.term ->
  Store.t

val spend_intrinsic :
  Vc.builder ->
  Charges.tracker ->
  Store.t ->
  Intrinsic.operation ->
  Store.passed_arg list ->
  changed:(int * Logic.term) list ->
  result_type:Types.ty ->
  result:Logic.term ->
  Store.t
