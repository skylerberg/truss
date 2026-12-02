type recursion =
  | Property of { type_ : Types.ty; property : Types.property }
  | Contents of { type_ : Types.ty }
  | Evidence of { type_ : Types.ty; trait : Types.trait_reference }
  | Capability_set of Types.capability

type count_error = Not_uint64 | Computed_by_call | Computed_from_itself
type associated = Types.associated_kind = Associated_type | Associated_capability_set
type kind_mismatch = Value_for_type | Type_for_value
type value_condition = In_capability_method | Joined_with_bound
type recipient = Main | Test
type view_by_value_failure = Held_by_opaque_type | Not_held_by_wrapper | Viewed_by_pointer

type member_kind =
  | Field_member
  | Variant_member
  | Associated_type_member
  | Capability_set_member
  | Law_member

type granted =
  | Function of Path.t
  | Trait_method of { trait : Path.t; name : string }
  | Implemented_method of { implements : Types.trait_reference; for_type : Types.ty }
  | Provided_implementation of { capability : Path.t; for_type : Types.ty }

type t =
  | Recursion_limit of { limit : int; recursion : recursion }
  | Misplaced_self_type of { at : Source.origin }
  | Self_outside_trait of { at : Source.origin; name : string; associated : associated }
  | Undeclared_associated of {
      at : Source.origin;
      trait : Types.trait_reference;
      name : string;
      associated : associated;
    }
  | Ambiguous_associated of {
      at : Source.origin;
      base : Types.ty;
      name : string;
      associated : associated;
      traits : Types.trait_reference list;
    }
  | Unbounded_associated of {
      at : Source.origin;
      parameter : string;
      name : string;
      associated : associated;
    }
  | Self_defined_associated of { at : Source.origin; name : string; associated : associated }
  | Arity of {
      at : Source.origin;
      written : Source.origin Description.range;
      expected : int;
      given : int;
    }
  | Head_arity of {
      at : Source.origin;
      written : Source.origin Description.range;
      expected : int;
      given : int;
    }
  | Argument_kind of {
      at : Source.origin;
      written : Source.origin Description.range;
      parameter : string;
      mismatch : kind_mismatch;
    }
  | Arguments_to_parameter of { at : Source.origin; written : Source.origin Description.range }
  | Constraint_in_type_arguments of { at : Source.origin }
  | Count_error of { at : Source.origin; error : count_error }
  | Trait_as_type of { at : Source.origin; written : Source.origin Description.range }
  | Capability_as_type of { at : Source.origin; written : Source.origin Description.range }
  | Head_not_a_type of {
      at : Source.origin;
      written : Source.origin Description.range;
      kind : Language.Definition_kind.t;
    }
  | Not_a_trait of {
      at : Source.origin;
      written : Source.origin Description.range;
      is_parameter : bool;
    }
  | Decided_condition of { at : Source.origin; subject : Types.ty }
  | Decided_projection_condition of {
      at : Source.origin;
      subject : Types.ty;
      base : Types.ty;
      trait : Types.trait_reference;
      name : string;
    }
  | Not_a_capability of {
      at : Source.origin;
      written : Source.origin Description.range;
      is_type_parameter : bool;
    }
  | Calls_not_a_capability of { at : Source.origin; written : Source.origin Description.range }
  | Calls_through_parameter of { at : Source.origin; name : string }
  | Unknown_capability_method of {
      at : Source.origin;
      written : Source.origin Description.range;
      method_ : string;
    }
  | Time_of_run_forever of { at : Source.origin }
  | Time_of_unbounded_parameter of { at : Source.origin; name : string }
  | Misplaced_value_condition of { at : Source.origin; condition : value_condition }
  | Wrong_value_parameter_type of { at : Source.origin; parameter : string; type_ : Types.ty }
  | Specification_only_field of { at : Source.origin; type_ : Types.ty }
  | Missing_associated_type of { at : Source.origin; name : string; trait : Path.t }
  | Missing_method of {
      at : Source.origin;
      name : string;
      signature : Types.signature;
      trait : Path.t;
    }
  | Implements_built_in_capability of {
      at : Source.origin;
      capability : Language.Builtin_capability.t;
    }
  | Implements_built_in of { at : Source.origin; trait : Path.t }
  | Associated_bound_unmet of {
      at : Source.origin;
      trait : Path.t;
      name : string;
      bound : Types.trait_reference;
      chosen : Types.ty;
    }
  | Extra_associated of {
      at : Source.origin;
      trait : Path.t;
      name : string;
      associated : associated;
    }
  | Defined_twice of { at : Source.origin; name : string; associated : associated }
  | Missing_required_impl of {
      at : Source.origin;
      trait : Path.t;
      required : Types.trait_reference;
      for_type : Types.ty;
    }
  | Uses_on_trait_impl of { at : Source.origin }
  | Restated_without_own of {
      at : Source.origin;
      trait : Path.t;
      declared_by : Path.t;
      name : string;
      for_type : Types.ty;
    }
  | Restated_apart_from_method of {
      at : Source.origin;
      trait : Path.t;
      declared : Types.trait_reference;
      name : string;
      for_type : Types.ty;
    }
  | Undeclared_method of { at : Source.origin; trait : Path.t; name : string }
  | Capability_method_receiver of { at : Source.origin }
  | Overridden_default of { at : Source.origin; trait : Path.t; name : string }
  | Impl_signature_mismatch of {
      at : Source.origin;
      name : string;
      signature : Types.signature;
      trait : Path.t;
    }
  | Uses_beyond_impl of { at : Source.origin; name : string }
  | Uses_beyond_trait of { at : Source.origin; name : string; trait : Path.t }
  | Use_beyond_condition of {
      at : Source.origin;
      name : string;
      trait : Path.t;
      capability : Types.capability;
    }
  | Bound_unmet of {
      at : Source.origin;
      definition : Path.t;
      arguments : Types.argument list;
      argument : Types.ty;
      bound : Types.trait_reference;
    }
  | Private_in_public of { at : Source.origin; path : Path.t }
  | Method_outside_package of { at : Source.origin; owner : Path.t; package : Path.package }
  | Method_outside_module of { at : Source.origin; owner : Path.t }
  | System_not_provided of { at : Source.origin; recipient : recipient }
  | No_real_implementation of {
      at : Source.origin;
      written : Source.origin Description.range;
      recipient : recipient;
    }
  | Main_signature of { at : Source.origin }
  | Duplicate_member of { at : Source.origin; member_kind : member_kind; name : string }
  | Derives_inferred of { at : Source.origin; written : Source.origin Description.range }
  | Field_not_derivable of { at : Source.origin; written : Source.origin Description.range }
  | Potential_not_plain of { at : Source.origin }
  | View_by_value_field of {
      at : Source.origin;
      field : string;
      field_type : Types.ty;
      failure : view_by_value_failure;
    }
  | View_by_value_indirect_variant of { at : Source.origin; variant : string }
  | Field_lacks_impl of {
      at : Source.origin;
      type_ : Types.ty;
      written : Source.origin Description.range;
    }
  | Trait_cycle of { at : Source.origin }
  | Restated_requires of { at : Source.origin; name : string; declared_by : Path.t }
  | Restated_decreases of { at : Source.origin; name : string; declared_by : Path.t }
  | Restated_modifies of { at : Source.origin; name : string; declared_by : Path.t }
  | Misplaced_captures_clause of { at : Source.origin }
  | Indexed_modified_part of { at : Source.origin }
  | Not_a_modified_part of { at : Source.origin }
  | Modified_non_parameter of { at : Source.origin; name : string }
  | Modified_whole_parameter of { at : Source.origin; parameter : string }
  | Read_only_part of { at : Source.origin; parameter : string; part : Types.modified }
  | Repeated_part of {
      at : Source.origin;
      parameter : string;
      part : Types.modified;
      container : Types.modified;
    }
  | Fieldless_part of {
      at : Source.origin;
      parameter : string;
      prefix : string list;
      fields : string list;
      type_ : Types.ty;
      has_variants : bool;
    }
  | Opaque_part of { at : Source.origin; type_ : Types.ty; boundary : Types.field_boundary }
  | Unknown_part_field of { at : Source.origin; type_ : Types.ty; field : string }
  | Part_without_elements of {
      at : Source.origin;
      parameter : string;
      fields : string list;
      type_ : Types.ty;
    }
  | Impl_modifies of {
      at : Source.origin;
      name : string;
      parameter : string;
      part : Types.modified;
      trait : Path.t;
    }
  | Restated_default of { at : Source.origin; name : string; declared_by : Path.t }
  | Restated_body of { at : Source.origin; name : string; declared_by : Path.t }
  | Redeclared_method of { at : Source.origin; declared_by : Path.t; name : string }
  | Restated_signature of {
      at : Source.origin;
      name : string;
      declared_by : Path.t;
      signature : Types.signature;
    }
  | Default_without_body of { at : Source.origin; name : string }
  | Proof_bound_unmet of { at : Source.origin; generic : string; bound : Types.trait_reference }
  | Unknown_law of { at : Source.origin; trait : Types.trait_reference; law : string }
  | Law_without_impl of { at : Source.origin; for_type : Types.ty; trait : Types.trait_reference }
  | Not_granted of {
      at : Source.origin;
      granted : granted;
      package : Path.package;
      capability : Path.t;
    }
