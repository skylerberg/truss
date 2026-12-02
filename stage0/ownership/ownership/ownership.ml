module Lookups = Lookups

type result = {
  diagnostics : Catalog.diagnostic list;
  must_be_disjoint : (Mir.node list * Mir.node list) list;
}

let implements_capability (lookups : Lookups.t) key =
  match lookups.interface.find_container key with
  | Some (container : Path.key) -> (
      match Interface.Definition.find_impl_interface lookups.interface container.path with
      | Some impl ->
          (Interface.Definition.read_trait_interface lookups.interface impl.implements.trait)
            .is_capability
      | None -> false)
  | None -> false

let check_definition (lookups : Lookups.t) (key : Path.key) : result =
  let interface = lookups.interface.read_interface key in
  let scope = Interface.Impls.read_scope lookups.interface key in
  let context : Context.context =
    {
      lookups;
      module_ = key.module_;
      list_bounds = Interface.Properties.Bounds.of_known scope.bounds;
      mode_keywords = Hashtbl.create 8;
      places_without_keyword = Hashtbl.create 8;
      names = Context.Local_table.create 32;
      origins = Context.Local_table.create 32;
      binding_modes = Context.Local_table.create 32;
      literal_views = Context.Local_table.create 4;
      owned_scrutinees = Context.Local_table.create 4;
      types = Context.Local_table.create 32;
      decided_types = Context.Type_table.create 16;
      parameters = [];
      implements_capability = implements_capability lookups key;
      is_constant = (match interface with Constant_interface _ -> true | _ -> false);
      mutable_locals = [];
      diagnostics = [];
      must_be_disjoint = [];
    }
  in
  let check_graph (mir : Mir.Graph.t) ~returns_to_caller =
    Context.collect context mir ~mode_keywords:(lookups.list_mode_keywords key);
    let move_analyses =
      List.map
        (fun body -> (body, Move_rules.analyse context body))
        (mir.body :: Array.to_list mir.lambdas)
    in
    let read_moves body = List.assq body move_analyses in
    Move_rules.check context mir ~read_moves ~returns_to_caller;
    Borrows.check context ~read_moves ~returns_to_caller mir;
    Task_loops.check context mir
  in
  Option.iter
    (fun (code : Mir.code) ->
      List.iter
        (fun (origin, needs) -> Hashtbl.replace context.places_without_keyword origin needs)
        (lookups.list_places_without_keyword key);
      if not (Interface.Definition.is_specification interface) then begin
        check_graph code.graph
          ~returns_to_caller:
            (match interface with
            | Function_interface _ | Constant_interface _ -> true
            | _ -> false);
        Modified_parts.check context key code.tree;
        Modified_parts.check_ranges context code.tree
      end;
      List.iter
        (fun (_, asserted) -> check_graph asserted ~returns_to_caller:false)
        code.evaluated_asserts)
    (lookups.find_code key);
  {
    diagnostics = List.rev context.diagnostics;
    must_be_disjoint = List.sort_uniq compare context.must_be_disjoint;
  }

let check (lookups : Lookups.t) key =
  try check_definition lookups key
  with Interface.Properties.Recursion_limit diagnostic ->
    { diagnostics = [ Catalog.Ownership (Interface diagnostic) ]; must_be_disjoint = [] }
