let lookup_member (state : State.state) member =
  Names.lookup_member state.lookups.names ~from:state.key.module_ member

let lookup_method state owner name : Path.t Names.lookup =
  lookup_member state (Method { owner; name })

let has_visible_method state owner name =
  match lookup_method state owner name with Visible _ -> true | Hidden _ | Absent -> false

let make_hidden_error state at (hidden, visibility) =
  State.make_error_type state (Hidden_member { at; hidden; visibility })

let find_fields (lookups : Lookups.t) path arguments =
  Option.bind (Interface.Definition.find_type_interface lookups.interface path) (fun interface ->
      Types.instantiate_fields interface arguments)

let find_variants (lookups : Lookups.t) path arguments =
  Option.bind (Interface.Definition.find_type_interface lookups.interface path) (fun interface ->
      Types.instantiate_variants interface arguments)

let find_hidden_field_boundary (state : State.state) (path : Path.t) =
  Interface.Definition.find_hidden_field_boundary state.lookups.interface ~from:state.key.module_
    path

let is_tuple_type (lookups : Lookups.t) (path : Path.t) =
  match Interface.Definition.find_type_interface lookups.interface path with
  | Some { is_tuple; _ } -> is_tuple
  | None -> false

let list_trait_generics (lookups : Lookups.t) trait =
  match Interface.Definition.find_trait_interface lookups.interface trait with
  | Some interface -> interface.trait_generics
  | None -> []

let read_method_signature signatures (lookups : Lookups.t) trait name =
  Signatures.read_of_method signatures lookups.interface ~owner:trait ~name
