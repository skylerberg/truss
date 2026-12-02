type ty =
  | Named of { path : Path.t; arguments : argument list }
  | Function of function_type
  | Never

and argument = Type of ty | Value of Z.t
and function_type = { parameters : (Language.Mode.t * ty) list; result : ty; uses : Path.t list }

type instantiation = {
  type_arguments : argument list;
  capability_arguments : (string * Path.t list) list;
}

let no_instantiation = { type_arguments = []; capability_arguments = [] }
let compare = Stdlib.compare

let make_builtin ?(arguments = []) builtin =
  Named { path = Well_known.make_builtin_type_path builtin; arguments }

let find_viewed = function
  | Named { path; arguments = [ Type viewed ] } when Well_known.find_builtin_type path = Some View
    ->
      Some viewed
  | Named _ | Function _ | Never -> None

let rec erase_views ty =
  match find_viewed ty with
  | Some viewed -> erase_views viewed
  | None -> (
      match ty with
      | Named { path; arguments } ->
          Named
            {
              path;
              arguments =
                List.map
                  (function
                    | Type argument -> Type (erase_views argument) | Value _ as value -> value)
                  arguments;
            }
      | Function _ | Never -> ty)

let rec show_type ~show_path = function
  | Named { path; arguments = [ Type viewed ] } when Well_known.find_builtin_type path = Some View
    ->
      "view " ^ show_type ~show_path viewed
  | Named { path; arguments = [] } -> show_path path
  | Named { path; arguments } -> show_path path ^ show_type_arguments ~show_path arguments
  | Function function_type ->
      let parameters =
        List.map
          (fun (mode, ty) -> Language.Mode.show_prefix mode ^ show_type ~show_path ty)
          function_type.parameters
      in
      let result =
        match function_type.result with
        | Named { path; arguments = [] } when Well_known.find_builtin_type path = Some Unit -> ""
        | ty -> " -> " ^ show_type ~show_path ty
      in
      let text = "fn(" ^ String.concat ", " parameters ^ ")" ^ result in
      if function_type.uses = [] then text
      else "(" ^ text ^ " uses " ^ String.concat ", " (List.map show_path function_type.uses) ^ ")"
  | Never -> "Never"

and show_type_argument ~show_path = function
  | Type ty -> show_type ~show_path ty
  | Value value -> Z.to_string value

and show_type_arguments ~show_path arguments =
  "[" ^ String.concat ", " (List.map (show_type_argument ~show_path) arguments) ^ "]"

let to_string ?(show_path = Path.show_name) ty = show_type ~show_path ty
let show_argument argument = show_type_argument ~show_path:Path.show_name argument
