(* The DIMACS parser and output validator are outside the Rocq proof. *)
type instance = { variables : int; clauses : Solver.cnf }

exception Input_error of string

let fail fmt = Printf.ksprintf (fun s -> raise (Input_error s)) fmt

let tokens line =
  let whitespace = function ' ' | '\t' | '\r' | '\n' -> true | _ -> false in
  let n = String.length line in
  let rec scan i acc =
    if i >= n then List.rev acc
    else if whitespace line.[i] then scan (i + 1) acc
    else
      let j = ref i in
      while !j < n && not (whitespace line.[!j]) do incr j done;
      scan !j (String.sub line i (!j - i) :: acc)
  in
  scan 0 []

let decimal what text =
  if text = "" || not (String.for_all (function '0' .. '9' -> true | _ -> false) text)
  then fail "invalid %s: %s" what text;
  try int_of_string text with Failure _ -> fail "%s out of range: %s" what text

let max_variables = 1_000_000

let parse filename =
  let input = open_in filename in
  Fun.protect ~finally:(fun () -> close_in_noerr input) (fun () ->
    let header = ref None in
    let clauses = ref [] in
    let current = ref [] in
    let count = ref 0 in
    let line_no = ref 0 in
    (try
       while true do
         let line = input_line input in
         incr line_no;
         match tokens line with
         | [] | "c" :: _ -> ()
         | "p" :: rest ->
             if !header <> None then fail "line %d: duplicate header" !line_no;
             (match rest with
              | ["cnf"; vars; declared] ->
                  let vars = decimal "variable count" vars in
                  let declared = decimal "clause count" declared in
                  if vars > max_variables then
                    fail "variable count exceeds resource limit (%d)" max_variables;
                  header := Some (vars, declared)
              | _ -> fail "line %d: expected p cnf <variables> <clauses>" !line_no)
         | values ->
             let vars, declared =
               match !header with
               | None -> fail "line %d: clause before header" !line_no
               | Some pair -> pair
             in
             List.iter (fun text ->
               let value =
                 try int_of_string text with Failure _ -> fail "line %d: invalid literal %s" !line_no text
               in
               (* Reject OCaml's alternate integer syntaxes and overflow. *)
               let magnitude = if String.length text > 0 && text.[0] = '-' then
                   String.sub text 1 (String.length text - 1) else text in
               ignore (decimal "literal" magnitude);
               if value = 0 then (
                 if !count >= declared then fail "line %d: too many clauses" !line_no;
                 clauses := List.rev !current :: !clauses;
                 current := [];
                 incr count
               ) else (
                 if value < -vars || value > vars then
                   fail "line %d: variable outside declared range" !line_no;
                 current := (if value > 0 then Solver.Pos value else Solver.Neg (-value))
                            :: !current
               )) values
       done
     with End_of_file -> ());
    match !header with
    | None -> fail "missing p cnf header"
    | Some (vars, declared) ->
        if !current <> [] then fail "unterminated clause (missing 0)";
        if !count <> declared then fail "expected %d clauses, read %d" declared !count;
        { variables = vars; clauses = List.rev !clauses })

let check_model instance model =
  let values = Array.init (instance.variables + 1) (Solver.complete model) in
  let eval = function Solver.Pos x -> values.(x) | Solver.Neg x -> not values.(x) in
  if not (List.for_all (fun clause -> List.exists eval clause) instance.clauses)
  then fail "solver returned a model that does not satisfy the input";
  values

let run filename =
  let instance = parse filename in
  match Solver.solve instance.clauses with
  | Solver.Unsat -> print_endline "s UNSATISFIABLE"
  | Solver.Sat model ->
      let values = check_model instance model in
      print_endline "s SATISFIABLE";
      print_string "v";
      for i = 1 to instance.variables do
        Printf.printf " %d" (if values.(i) then i else -i)
      done;
      print_endline " 0"

let () =
  try
    if Array.length Sys.argv <> 2 then fail "usage: coqsat FILE.cnf";
    run Sys.argv.(1)
  with
  | Input_error message ->
      prerr_endline ("error: " ^ message); exit 2
  | Sys_error message ->
      prerr_endline ("I/O error: " ^ message); exit 2
  | Out_of_memory | Stack_overflow ->
      prerr_endline "resource limit: memory or stack exhausted"; exit 2
