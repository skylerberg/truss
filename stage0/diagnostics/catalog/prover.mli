type quoted = { key : Path.key; origin : Core.origin }
type location = Node of Core.origin | Whole_definition
type call = { at : location; callee : Path.t option }
type returning = This_method | Named_function of Path.t | This_lambda
type counting = Upper_bound | Exact
type moment = On_entry | After_iteration | Where_left
type value = Named of string | Quoted of quoted | Temporary | Self_value | Compiler_local
type changed_part = { root : value; fields : string list }
type unstated_length = { part : changed_part; loop : Core.origin }

type invariant_moment =
  | When_lend_ends
  | When_passed of call
  | Lambda_result
  | Lambda_mut_parameter
  | Returned_value
  | Mut_parameter_at_return of string
  | Self_at_return
  | Built_here
  | At_scope_end of value
  | Element_changed
  | Part_lent

type requirement =
  | Room_written
  | Elements_mutated
  | Elements_read
  | Ends_with_zero
  | Element_at_index

type recursion_impl = Derives | Inherits

type incomparable =
  | Makes_values of { parameter : string; maker : Path.t }
  | Holds_out_of_reach of { parameter : string; type_ : Types.ty }
  | Assumed_by_impl of Path.t

type passage =
  | Direct_call
  | Dictionary of { owner : Path.t; incomparable : incomparable option }
  | Function_value of Path.t

type higher_order_recursion =
  | Function_value of Path.t
  | Dictionary_through_call of { call : call; owner : Path.t }
  | Dictionary_through_name of { path : Path.t; owner : Path.t }
  | Handler of Path.t

type dependency_kind = Reads | Calls | Uses
type omitted = Omitted_field of string | Omitted_argument of string
type dependency = { kind : dependency_kind; path : Path.t; omitted : omitted option }
type type_clause = Invariant_clause | Potential_clause

type circular_proof =
  | Circular_clause of { clause : type_clause; type_ : Types.ty; dependency : dependency }
  | Circular_contract of { cyclic : Path.t; dependency : dependency }
  | Circular_inherited_contract of { cyclic : Path.t; dependency : dependency }
  | Circular_instance of { type_ : Types.ty; dependency : Path.t; cyclic : Path.t }
  | Circular_laws of { trait : Types.trait_reference; type_ : Types.ty }

type unbounded =
  | Changing_cost of { is_amortized : bool; call : quoted; values : changed_part list }
  | Uncounted_potential of {
      metric : Language.Metric.t;
      callee : Path.t;
      call : quoted;
      is_editable : bool;
    }
  | Unbounded_iteration

type postcondition_moment = At_return | Where_lent | At_lend_end

type promise =
  | Own_promise of { counting : counting; clause : quoted }
  | Inherited_promise of { counting : counting; promiser : Path.t; clause : quoted }

type function_value = Named_function of Path.t | Callback_parameter of string
type function_use = Passed_for_parameter | Used_as_value of Types.ty

type unpromised =
  | Nothing_promises
  | Type_may_not_promise of string
  | Ensures_may_not_promise of Path.t

type obligation =
  | Assertion_may_fail of { clause : quoted }
  | Bit_vector_assertion_may_fail of { clause : quoted }
  | Desugared_assertion_may_fail of { call : call }
  | Recursion_without_smaller_part of { call : call; passage : passage; is_self_call : bool }
  | Recursion_may_not_end of { call : call; is_self_call : bool }
  | Uncompared_recursion of { call : call }
  | Measure_may_not_decrease of { call : call; measures : quoted list }
  | Recursion_through_impl of { call : call; impl : recursion_impl }
  | Recursion_through_argument of higher_order_recursion
  | Constant_cycle of { cyclic : Path.t; dependency : dependency }
  | Circular_proof of circular_proof
  | Precondition_may_fail of { clause : quoted; call : call }
  | Precondition_may_use of { capability : Types.capability; clause : quoted; call : call }
  | Unmeasured_loop_where_ruled_out of { condition : quoted list }
  | Uses_where_ruled_out of { capability : Types.capability; call : call; condition : quoted list }
  | Upper_bound_in_exact_cost of { metric : Language.Metric.t; call : call }
  | Out_of_bounds of { at : quoted }
  | Intrinsic_requirement of { at : quoted; requirement : requirement }
  | Invariant_may_fail of { type_ : Types.ty; moment : invariant_moment }
  | Preserved_invariant of { type_ : Types.ty; value : value }
  | Derived_default_invariant
  | Loop_invariant of { clause : quoted; moment : moment }
  | Lambda_promise of { promise : quoted }
  | Lambda_cost of { counting : counting; type_ : Types.ty }
  | Lambda_call_above_bound of { metric : Language.Metric.t }
  | Callback_precondition of { clause : quoted; call : call; name : string }
  | Loop_cost_clause of { clause : quoted; moment : moment }
  | Iteration_above_inferred_bound
  | Unbounded_iteration_cost of unbounded
  | Visited_out_of_order
  | Loop_measure_may_not_decrease
  | Element_count_changes
  | Out_of_range of { at : quoted; type_ : Types.ty }
  | Divisor_may_be_zero of { at : quoted }
  | Division_overflow of { at : quoted; type_ : Types.ty }
  | Overflow of { at : quoted; type_ : Types.ty }
  | Shift_amount of { amount : quoted; is_operand : bool; bits : int }
  | Float_conversion of { at : quoted; target : Types.ty }
  | Not_a_scalar_value of { at : quoted }
  | Unreachable_reached
  | May_not_return_under_no_allocation of returning
  | Cost_promise of { promise : promise; unstated : (Path.t * Types.ty) list }
  | Unstated_callee_cost of {
      metric : Language.Metric.t;
      callee : Path.t;
      is_editable : bool;
      counts_units : bool;
    }
  | Impl_precondition of { clause : quoted }
  | Trait_precondition of { clause : quoted }
  | Impl_capability_condition of { capability : Types.capability; clause : quoted }
  | Postcondition of { clause : quoted; promiser : Path.t option; moment : postcondition_moment }
  | Law_may_fail of { trait : Types.trait_reference; law : string; for_type : Types.ty }
  | Negative_potential of { type_ : Types.ty }
  | May_alias of { first : quoted; second : quoted }
  | Function_requirement of { function_ : function_value; use : function_use; clause : quoted }
  | Callback_promise of { promise : quoted; unpromised : unpromised }
  | Duplicate_key of { key : quoted option }

type construct =
  | Potential_of_elements
  | Metric_of_non_trait_method of Language.Metric.t
  | Calls_target
  | Unsolved_size
  | Elements_of of Types.ty
  | Sequence_elements
  | Function_value_costs
  | Intrinsic_at_parameter of { operation : Intrinsic.operation; parameter : Types.ty }
  | Negation_of of Types.ty
  | Shift_of of Types.ty
  | Range_of of Types.ty
  | Unreadable_cursor of Types.ty
  | Field of string
  | Alternatives_binding_mut
  | Hidden_field_of of Types.ty
  | Fields_of of Types.ty
  | Constant_assignment
  | Float_literal_without_type
  | Lent_part_outside_lending_method
  | Hidden_variant_of of Types.ty
  | Nonreturning_specification_call
  | Literal_of of Types.ty
  | Unreadable_function_value
  | String_pattern_on of Types.ty
  | Specification_function

type failed_run =
  | Constant_run of { path : Path.t; stop : Codegen.stop }
  | Assertion_run of Codegen.stop

type unknown = Out_of_steps | Incomplete of string

type failure =
  | Refuted
  | Falsifiable of { failed_runs : failed_run list }
  | Undecided of { unknown : unknown; has_untriggered_fact : bool; failed_runs : failed_run list }

type required =
  | Clause of Code.t
  | Substituted_clause of {
      clause : quoted;
      replacements : (Core.origin * Code.t) list;
      type_names : (string * Types.ty) list;
    }

type clause_place = Before_clause of Core.origin | Before_body of Core.origin

type fix =
  | Add_requires of {
      place : clause_place;
      required : required list;
      premise : Code.t option;
      condition : Types.condition;
    }
  | Add_uses of { capability : Types.capability; place : clause_place }
  | Add_to_uses of { capability : Types.capability; uses : Core.origin }

type citation = Cited_here | Cited_at of { path : string; line : int }
type instance = { builtins : (string * Language.Builtin_type.t) list; condition : Types.condition }

type t =
  | Proves of { location : location; instance : instance; obligation : obligation }
  | Unproven of {
      location : location;
      instance : instance;
      obligation : obligation;
      failure : failure;
      fixes : fix list;
      withheld : Path.t list;
      unstated_lengths : unstated_length list;
      cited : quoted option;
    }
  | Unreadable of { location : location; construct : construct; foreign : Path.t option }
  | Unevaluated of { path : Path.t; stop : Codegen.stop }
