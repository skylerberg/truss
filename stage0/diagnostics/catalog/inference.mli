type shown = Some_integer | Some_float | Exactly of Types.ty
type decision_site = Use | Statement_end | Actual_head | Method_call
type mutation = Assignment | Passed_mut
type modifying_function_copy = Bound_copy of string | Computed_copy | Type_argument_copy of string

type decision = {
  name : Source.origin;
  decided : Types.ty;
  site : decision_site;
  decided_at : Source.origin;
  declares : bool;
}

type impl_need = { needing : Types.ty; condition : Types.trait_reference }

type unmet_bound =
  | Does_not_hold
  | Does_not_hold_for_view
  | Associated_differs of { name : string; found : Types.ty }

type mismatch =
  | Expected of { expected : shown; actual : shown; holds_view : bool }
  | Loop_element of { element : shown; annotated : shown }
  | Lambda_parameter_type of { passed : shown; annotated : shown }
  | Mismatched_integers of { left : Types.ty; right : Types.ty }
  | Unsatisfied_bound of {
      of_type : Types.ty option;
      subject : Types.ty;
      bound : Types.trait_reference;
      unmet : unmet_bound;
      impl_need : impl_need option;
    }

type integer_subject = Potential | Decreases_measure | Cost_bound | Log_argument | Power_argument
type range_owner = Range_of_loop | Range_of_quantifier

type formula_construct =
  | Unreachable_expression
  | Break_expression
  | Continue_expression
  | Return_expression
  | Try_expression
  | Var_binding
  | For_statement
  | While_statement
  | Concurrent_block
  | Parallel_block

type owner = Variant_name of string | Type_named of Types.ty
type recipient = Named_parameter of string | Function_value
type counted_callee = Fields_of of owner | Method_besides_self | Plain_function

type bare_owner =
  | Pattern_owner of { owner : owner; is_tuple_type : bool }
  | Construction_owner of owner

type method_owner =
  | Type_owner of { type_ : Types.ty; list : Types.ty option }
  | Named_owner of string
  | Path_owner of Path.t

type cost_callee =
  | Function_parameter of string
  | Bound_method of { self_type : Types.ty; method_ : string }
  | Unknown_callee

type cost_operand = { cost_function : Language.Metric.t; callee : cost_callee }

type not_callee =
  | Operand_is_neither
  | Local_of_type of { name : string; type_ : Types.ty }
  | Name_is_neither of string

type not_data = Function_type | Handle | Shared_state | Type_parameter
type empty_literal = Empty_list | Empty_map
type integer_operator = Bitwise | Shift | Complement
type specification_call = Theorem_call | Mentions of Types.ty | Specification_function_call
type specification_subject = Binding_subject of Source.origin | Value_subject

type undetermined =
  | Binding_type
  | Generic_argument of { parameter : string; is_type : bool; declared_on : Path.t }
  | List_element
  | Map_entries
  | Lambda_parameter

type subject =
  | Call of Source.origin
  | Unmeasured_loop
  | Conditionally_measured_loop of Types.condition
  | Failing_operation
  | Concurrent_block
  | Concurrent_for_loop
  | Implementation

type alternative =
  | Add_decreases
  | Add_decreases_or_bound of Types.ty
  | Add_decreases_or_implement of Types.ty

type restriction =
  | Parallel_branch
  | Parallel_for
  | Proof
  | Specification
  | Law
  | Quantifier_body
  | Constant_expression

type declaring_clause =
  | Own_uses
  | Impl_uses
  | Associated_capability_set of { name : string; is_defined : bool; is_named : bool }

type declaration =
  | Declared_by of declaring_clause
  | Fixed_by_trait of { trait : Types.trait_reference; method_name : string }

type witness =
  | Any
  | Boolean of bool
  | Integers of { low : Z.t; high : Z.t }
  | Variant of { variant : string; fields : field_witness list }
  | Record of field_witness list

and field_witness = { field : string; witness : witness }

type t =
  | Mismatch of { at : Source.origin; mismatch : mismatch; decision : decision option }
  | Integer_for_float of {
      at : Source.origin;
      wanted : shown;
      literals : (Source.origin * Z.t) list;
    }
  | Decided_in_specification of { at : Source.origin; local : Source.origin option }
  | Operator_output of {
      at : Source.origin;
      found : Types.ty;
      wanted : Types.ty;
      impl_need : impl_need option;
    }
  | Operator_not_implemented of {
      at : Source.origin;
      subject : Types.ty;
      trait : Types.trait_reference;
      impl_need : impl_need option;
    }
  | Not_implemented of {
      at : Source.origin;
      subject : Types.ty;
      trait : Types.trait_reference;
      is_iteration : bool;
      impl_need : impl_need option;
    }
  | Body_ends_without_value of { body : Source.origin; output : Types.ty }
  | Last_statement_without_value of { statement : Source.origin; output : Types.ty }
  | Not_bit_vector of { at : Source.origin; type_ : Types.ty }
  | Argument_count of { at : Source.origin; callee : counted_callee; expected : int; given : int }
  | Label_in_indirect_call of { label : Source.origin }
  | Not_callable of { at : Source.origin; callee : shown }
  | Missing_parameter of { at : Source.origin; parameter : string }
  | Unknown_variant of { at : Source.origin; type_ : Types.ty; variant : string }
  | Variant_without_fields of { at : Source.origin; variant : string }
  | Not_a_record_construction of { at : Source.origin; type_ : Types.ty }
  | Opaque_construction of { at : Source.origin; type_ : Types.ty; boundary : Types.field_boundary }
  | Mut_base_of_with of { at : Source.origin }
  | Unknown_label of { label : Source.origin; written : string; owner : owner option }
  | Positional_after_labeled of { argument : Source.origin }
  | Tuple_argument_out_of_order of {
      argument : Source.origin;
      owner : owner;
      filled : string;
      field : string;
    }
  | Bare_value of { argument : Source.origin; owner : bare_owner; fields : string list }
  | Repeated_argument of { at : Source.origin; name : string; is_pattern : bool }
  | Not_an_integer of { at : Source.origin; subject : integer_subject; excluded : shown }
  | No_method of { at : Source.origin; owner : method_owner; name : string }
  | Counted_not_a_capability of { at : Source.origin; written : Source.origin Description.range }
  | Counted_not_a_function of { at : Source.origin; name : string; type_ : Types.ty }
  | Counted_neither of { at : Source.origin; name : string }
  | Cost_of_other_metric of {
      at : Source.origin;
      operand : cost_operand;
      bounded : Language.Metric.t;
    }
  | Cost_of_calls of { at : Source.origin; operand : cost_operand }
  | Upper_bound_in_exact_bound of { at : Source.origin; operand : cost_operand }
  | Unbounded_time of { clause : Source.origin; condition : Types.condition }
  | Clause_never_holds of { at : Source.origin }
  | Constant_out_of_range of {
      at : Source.origin;
      constant : Z.t;
      type_ : Types.ty;
      low : Z.t;
      high : Z.t;
    }
  | Division_by_zero of { at : Source.origin }
  | Not_constant of { at : Source.origin }
  | Condition_names_parameter of { at : Source.origin }
  | Constant_not_data of { at : Source.origin; part : not_data }
  | Hidden_in_public_clause of { at : Source.origin; name : string; hidden : Path.t }
  | Float_too_large of { at : Source.origin; target : shown }
  | Runs_in_formula of { at : Source.origin; construct : formula_construct }
  | Self_outside_method of { at : Source.origin }
  | Self_type_as_value of { at : Source.origin }
  | Quantifier_over_type_in_code of { at : Source.origin; quantifier : Language.Quantifier.t }
  | Static_method_as_value of { at : Source.origin; name : string }
  | Method_with_type_arguments_as_value of { at : Source.origin }
  | String_indexed of { at : Source.origin }
  | Not_sliceable of { at : Source.origin; base : shown }
  | Not_indexable of { at : Source.origin; base : shown }
  | Several_indexes of { at : Source.origin }
  | Parameter_with_arguments of { at : Source.origin; name : string }
  | Type_arity of { at : Source.origin; type_path : Path.t; expected : int; given : int }
  | Not_a_type_argument of { at : Source.origin }
  | Hidden_member of { at : Source.origin; hidden : Path.t; visibility : Language.Visibility.t }
  | Old_arity of { at : Source.origin; given : int }
  | Final_misused of { at : Source.origin }
  | Identical_arity of { at : Source.origin; given : int }
  | Not_a_function_or_type of { at : Source.origin; name : string }
  | Callback_ensures_in_code of { at : Source.origin; name : string }
  | Callback_ensures_label of { at : Source.origin; name : string }
  | Callback_ensures_arity of {
      at : Source.origin;
      name : string;
      inputs : Language.Mode.t list;
      has_result : bool;
      given : int;
    }
  | Ensures_of_non_parameter of { at : Source.origin; name : string }
  | Ensures_without_function of { at : Source.origin; base : shown }
  | Cost_operand_not_callee of {
      at : Source.origin;
      metric : Language.Metric.t;
      operand : not_callee;
    }
  | No_bound_method of { at : Source.origin; type_ : Types.ty; name : string }
  | Ambiguous_cost_method of {
      at : Source.origin;
      type_ : Types.ty;
      name : string;
      metric : Language.Metric.t;
    }
  | New_on_literal_type of { at : Source.origin; type_ : Types.ty; literal : empty_literal }
  | Ambiguous_static_method of {
      at : Source.origin;
      type_ : Types.ty;
      name : string;
      traits : Types.trait_reference list;
    }
  | Trait_arity of {
      at : Source.origin;
      trait : Types.trait_reference;
      expected : int;
      given : int;
    }
  | Receiver_missing_in_full_call of { at : Source.origin }
  | Wrong_receiver of {
      at : Source.origin;
      name : string;
      wanted : Language.Mode.t;
      expected : Language.Mode.t option;
    }
  | Missing_receiver_mode of { receiver : Source.origin; name : string }
  | Ambiguous_method_call of { at : Source.origin; type_ : Types.ty; name : string }
  | Index_not_mutable of { at : Source.origin; by : mutation; self_type : Types.ty; assigns : bool }
  | View_written of { at : Source.origin; by : mutation; view : Source.origin }
  | Mutation_in_formula of { at : Source.origin; by : mutation }
  | Captured_mutation of { at : Source.origin; by : mutation; name : string }
  | Unmodifiable_capture of { at : Source.origin; name : string; is_captured : bool }
  | Modified_view_capture of { at : Source.origin; name : string; type_ : Types.ty }
  | Misplaced_modifying_lambda of { at : Source.origin }
  | Unlisted_modifying_capture of { at : Source.origin; name : string }
  | Copied_modifying_function of { at : Source.origin; copy : modifying_function_copy }
  | Read_only_mutation of { at : Source.origin; by : mutation; name : string }
  | Mode_on_assignment_target of {
      at : Source.origin;
      inner : Source.origin;
      keyword : Language.Mode.t;
    }
  | Not_assignable_place of { at : Source.origin }
  | Not_a_place of { at : Source.origin }
  | Mode_on_read_argument of { at : Source.origin; recipient : recipient }
  | Missing_mut_argument of { at : Source.origin; recipient : recipient }
  | Temporary_passed_mut of { at : Source.origin; recipient : recipient }
  | Redundant_own of { at : Source.origin; type_ : Types.ty }
  | Mut_for_own of { at : Source.origin; recipient : recipient }
  | Lambda_parameter_mode of {
      at : Source.origin;
      passed : Language.Mode.t;
      annotated : Language.Mode.t;
    }
  | Type_parameter_as_value of { at : Source.origin; name : string }
  | Theorem_as_value of { at : Source.origin; name : string }
  | Type_as_value of { at : Source.origin; name : string }
  | Trait_as_value of { at : Source.origin; name : string }
  | Specification_function_as_value of { at : Source.origin; name : string }
  | Variant_with_fields_as_function of {
      at : Source.origin;
      variant : string;
      fields : string list;
    }
  | No_variants of { at : Source.origin; type_ : Types.ty }
  | Unknown_field of { at : Source.origin; base : shown; name : string }
  | Opaque_field_read of { at : Source.origin; type_ : Types.ty; boundary : Types.field_boundary }
  | Method_as_field of { at : Source.origin; name : string }
  | Lending_function_value of { at : Source.origin }
  | View_passed_mut of { at : Source.origin }
  | Lent_value of { at : Source.origin }
  | View_receiver of { at : Source.origin; name : string; receiver : Language.Mode.t }
  | No_member of { at : Source.origin; type_ : Types.ty; name : string; list : string option }
  | Type_argument_count of { at : Source.origin; expected : int; given : int }
  | Type_for_value_argument of { at : Source.origin }
  | Value_for_type_argument of { at : Source.origin }
  | Specification_call_in_code of { at : Source.origin; callee : Path.t; call : specification_call }
  | Not_an_integer_operand of { at : Source.origin; operator : integer_operator; excluded : shown }
  | Shift_amount_not_unsigned of { at : Source.origin; excluded : shown }
  | Try_error_mismatch of { at : Source.origin; output_error : Types.ty; error : Types.ty }
  | Try_misused of { at : Source.origin }
  | String_addition of { at : Source.origin }
  | Alternative_type_mismatch of {
      at : Source.origin;
      name : string;
      first : Types.ty;
      here : Types.ty;
    }
  | Range_pattern_type of { at : Source.origin; excluded : shown }
  | Variant_pattern_without_fields of { at : Source.origin; variant : string }
  | Parenthesized_tuple_pattern of {
      at : Source.origin;
      patterns : Source.origin Description.range;
      type_ : Types.ty;
    }
  | Not_a_record_pattern of { at : Source.origin; type_ : shown }
  | Not_a_tuple_type_pattern of { at : Source.origin; type_ : shown }
  | Tuple_pattern_arity of {
      at : Source.origin;
      type_ : Types.ty;
      fields : string list;
      given : int;
    }
  | Tuple_pattern_for_record of {
      at : Source.origin;
      type_ : Types.ty;
      fields : string list;
      form : (string option * Source.origin) list option;
    }
  | Opaque_pattern of { at : Source.origin; type_ : Types.ty; boundary : Types.field_boundary }
  | Tuple_pattern_out_of_order of {
      at : Source.origin;
      type_ : Types.ty;
      name : string;
      bound_field : string;
    }
  | Unmatched_fields of { at : Source.origin; missing : string list }
  | Not_structural of { at : Source.origin; type_ : Types.ty }
  | Not_a_constant of { at : Source.origin }
  | Literal_does_not_fit of {
      at : Source.origin;
      number : Z.t;
      excluded : shown;
      low : Z.t;
      high : Z.t;
    }
  | Negated_unsigned of { at : Source.origin; excluded : shown; is_unsigned : bool }
  | Literal_fits_no_integer of { at : Source.origin; number : Z.t }
  | Character_literal of { at : Source.origin; tag : Language.Builtin_type.t }
  | Integer_pattern_type of { at : Source.origin; excluded : shown }
  | String_pattern_type of { at : Source.origin; type_ : Types.ty }
  | Capability_mismatch of {
      at : Source.origin;
      left : Types.capability_set;
      right : Types.capability_set;
    }
  | Undetermined of { at : Source.origin; undetermined : undetermined }
  | Types_undetermined of { at : Source.origin }
  | Trait_arguments_undetermined of { at : Source.origin; trait : Path.t }
  | Range_not_integer of { at : Source.origin; owner : range_owner; element : Types.ty }
  | Unused_value of { at : Source.origin; type_ : Types.ty }
  | Let_else_falls_through of { at : Source.origin }
  | Not_iterable_loop of {
      at : Source.origin;
      mode : Language.Mode.t;
      is_view : bool;
      type_ : shown;
    }
  | Cursor_not_cursor of { at : Source.origin; type_ : Types.ty; cursor : Types.ty }
  | Not_displayable of { at : Source.origin; type_ : Types.ty }
  | Interpolation_not_convertible of {
      at : Source.origin;
      interpolated_type : Types.ty;
      interpolation_type : Types.ty;
      tag_type : Types.ty;
    }
  | Not_a_tag of { at : Source.origin; tag_type : Types.ty }
  | Tag_not_a_type of { at : Source.origin }
  | Array_length of { at : Source.origin; given : int; count : Z.t }
  | Lambda_arity of { at : Source.origin; given : int; function_type : Types.ty; expected : int }
  | Arm_pattern_count of { at : Source.origin; given : int; expected : int }
  | Not_iterable_quantifier of { at : Source.origin; type_ : shown }
  | Specification_only_type of {
      at : Source.origin;
      subject : specification_subject;
      type_ : Types.ty;
      specification_type : Types.ty;
    }
  | Lambda_uses of {
      lambda : Source.origin;
      capability : Types.capability;
      use : (Source.origin * subject) option;
    }
  | Must_terminate of {
      at : Source.origin;
      subject : subject;
      restriction : restriction;
      alternative : alternative option;
    }
  | Not_in_restriction of {
      at : Source.origin;
      subject : subject;
      capability : Types.capability;
      restriction : restriction;
      allowed : Types.capability list;
    }
  | Not_available of {
      at : Source.origin;
      subject : subject;
      capability : Types.capability;
      declaration : declaration option;
      can_provide : bool;
      alternative : alternative option;
    }
  | Not_an_implementation of { implementation : Source.origin; type_ : Types.ty }
  | Provide_missing_mut of { implementation : Source.origin }
  | Provide_needless_mut of { implementation : Source.origin }
  | Monitor_needs_tasks of { implementation : Source.origin; type_ : Types.ty }
  | Callback_may_deadlock of {
      implementation : Source.origin;
      capability : Path.t;
      method_name : string;
      parameter : string;
    }
  | Shadowing_arm of { arm : Source.origin; name : string; constant : Path.t }
  | Unreachable_arm of { arm : Source.origin }
  | Unreachable_alternative of { alternative : Source.origin; is_after_alternatives : bool }
  | Not_covered of {
      match_ : Source.origin;
      witness : witness list;
      other_count : int;
      may_have_more : bool;
    }
  | Refutable of { pattern : Source.origin; witness : witness }
  | Interface of Interface.t
