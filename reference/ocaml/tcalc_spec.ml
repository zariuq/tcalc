(* tcalc_spec.ml: Didactic executable oracle for the first-order + Miller-pattern
 * instance of the Transform Calculus (transform-calculus.tex, Sections 2-4, 6-9;
 * normative step defined by Lean's RuleSyntax.step):
 *   - Hash-free algebraic terms with APP, CODE (int64), STR, generative NAME,
 *     frame VAR, firing/schema LOCAL, minted FRESH, and de Bruijn binders
 *     (LAM / BVAR) with capture-avoiding substitution and Miller higher-order
 *     pattern unification. (Concrete frame action; the paper's abstract step
 *     generalizes to arbitrary frame actions up to dependent frames.)
 *   - Frames with equation stores (MGU settlement), frame disequations (apart),
 *     born-identity ledgers, named spaces with per-space rights and tickets,
 *     and pluggable equational-theory normalization (e.g. rho channel quotient).
 *   - The single Fire transition rule with universal-over-all-solutions checks
 *     (Equal, Different, Less, LessEq, Any, None, Count, Collect, RegionQuery,
 *     Aggregate, Best/argmax; Host is provided as an explicit syntax-inspecting
 *     escape hatch outside the pure solution-observing query contract),
 *     AfterTells/BeforeTells ask cuts, and explicit BudgetExhausted vs Refused
 *     vs NoVerdict verdicts.
 *   - Multi-step engine: stored-schema rules in W, StepOne (the calculus's step)
 *     plus six experimental firing-size lab disciplines, round serializability
 *     and hollow-cube detection, snapshot/eligibility/maximality commit
 *     validation, grades/meters/stochastic races/shared vs independent draws,
 *     and multi-world constrained answer bags with reflection.
 *   - All 10 worked examples from transform-calculus.tex (E1-E10) plus Worker
 *     (S11) and Names/Spaces/Draws (S12), and a differential-oracle mode for
 *     multi-way conformance testing.
 *)

(* ========================================================================== *)
(* 1. Terms, De Bruijn Binders, and Miller Higher-Order Pattern Renaming      *)
(* ========================================================================== *)

type term =
  | App of string * term list
  | Code of int64
  | Str of string
  | Name of int
  | Var of int
  | Local of int
  | Fresh of int
  | BVar of int
  | Lam of term

let rec string_of_term = function
  | App (f, []) -> f
  | App (f, args) ->
      "(" ^ f ^ " " ^ String.concat " " (List.map string_of_term args) ^ ")"
  | Code n -> Int64.to_string n
  | Str s -> "\"" ^ String.escaped s ^ "\""
  | Name i -> Printf.sprintf "@%d" i
  | Var i -> Printf.sprintf "?%d" i
  | Local i -> Printf.sprintf "$%d" i
  | Fresh i -> Printf.sprintf "#%d" i
  | BVar i -> Printf.sprintf "^%d" i
  | Lam body -> "(lam " ^ string_of_term body ^ ")"

let rec shift_bvar delta cutoff = function
  | BVar i -> if i >= cutoff then BVar (i + delta) else BVar i
  | Lam b -> Lam (shift_bvar delta (cutoff + 1) b)
  | App (f, args) -> App (f, List.map (shift_bvar delta cutoff) args)
  | t -> t

let rec subst_bvar idx replacement = function
  | BVar i ->
      if i = idx then replacement
      else if i > idx then BVar (i - 1)
      else BVar i
  | Lam b -> Lam (subst_bvar (idx + 1) (shift_bvar 1 0 replacement) b)
  | App (f, args) -> App (f, List.map (subst_bvar idx replacement) args)
  | t -> t

let rec beta_apply fn args =
  match (fn, args) with
  | Lam body, a :: rest -> beta_apply (subst_bvar 0 a body) rest
  | t, [] -> t
  | App ("@apply", xs), rest when xs <> [] -> App ("@apply", xs @ rest)
  | t, rest -> App ("@apply", t :: rest)

let rec wrap_lams n body =
  if n <= 0 then body else wrap_lams (n - 1) (Lam body)

let build_proj head wrap_arity bvars =
  let body =
    match bvars with
    | [] -> head
    | _ -> App ("@apply", head :: List.map (fun b -> BVar b) bvars)
  in
  wrap_lams wrap_arity body

let is_pair_term = function
  | App ("pair", [ _; _ ]) -> true
  | _ -> false

(* Check whether a list of arguments is a Miller pattern spine:
   distinct bound variables [BVar y0; ...; BVar y_{a-1}] all < depth. *)
let miller_spine depth args =
  let rec go seen acc = function
    | [] -> Some (List.rev acc)
    | BVar y :: rest ->
        if y < depth && not (List.mem y seen) then go (y :: seen) (y :: acc) rest
        else None
    | _ -> None
  in
  if args = [] then None else go [] [] args

(* Apply Miller renaming rho to term t at binder depth d with spine ys of length a:
   bound variable k < extra_depth stays k;
   bound variable extra_depth + i (i < d) maps to extra_depth + (a - 1 - j) if i = ys[j],
   else fails (forbidden bound variable escape!);
   bound variable >= extra_depth + d shifts down by d and up by a. *)
let miller_rename depth ys term =
  let arity = List.length ys in
  let rec find_pos j = function
    | [] -> None
    | y :: rest -> if y = j then Some 0 else Option.map (( + ) 1) (find_pos j rest)
  in
  let rec go extra = function
    | BVar k ->
        if k < extra then Some (BVar k)
        else
          let i = k - extra in
          if i < depth then
            match find_pos i ys with
            | Some pos -> Some (BVar (extra + (arity - 1 - pos)))
            | None -> None
          else Some (BVar (k - depth + arity))
    | Lam b -> Option.map (fun b' -> Lam b') (go (extra + 1) b)
    | App (f, args) ->
        let rec map_all acc = function
          | [] -> Some (App (f, List.rev acc))
          | x :: xs -> (
              match go extra x with
              | None -> None
              | Some x' -> map_all (x' :: acc) xs)
        in
        map_all [] args
    | t -> Some t
  in
  let rec wrap_lams n body =
    if n <= 0 then body else wrap_lams (n - 1) (Lam body)
  in
  Option.map (wrap_lams arity) (go 0 term)

(* ========================================================================== *)
(* 2. Spaces, Rights, Frames, Occurrences, and States                         *)
(* ========================================================================== *)

type space_id = int
type occ_id = int

type perm = {
  receive : bool; (* take *)
  peek : bool;    (* read *)
  send : bool;    (* make *)
  observe : bool; (* queries: any, none, count, collect, aggregate, best *)
  tickets : int option; (* optional upper bound on makes in this firing *)
}

let perm_all =
  { receive = true; peek = true; send = true; observe = true; tickets = None }

type occ_entry = {
  id : occ_id;
  space : space_id;
  label : term;
  schema_locals : int; (* > 0: stored schema whose Local 0..n-1 are private *)
}

type theory = {
  normalize : term -> term;
}

let syntactic_theory = { normalize = Fun.id }

type state = {
  theory : theory;
  nvars : int;
  nnames : int;
  next_id : occ_id;
  born : occ_id list;               (* C.7 born ledger: never reused *)
  binds : (int * term) list;        (* settled frame variable bindings *)
  apart : (term * term) list;       (* frame disequations *)
  occs : occ_entry list;            (* present occurrences in creation order *)
  rev : int;                        (* monotonic publication revision *)
  grade : float;                    (* multiplicative/accumulated run account *)
  draws : (int * int) list;         (* explicit random-source draw ledger *)
  eta_enabled : bool;               (* M2: function eta-equivalence *)
  pair_eta_enabled : bool;          (* M2: product beta/eta-equivalence *)
  rational_enabled : bool;          (* M4: TR_PROFILE_RATIONAL (false = TR_PROFILE_FINITE default) *)
  eq_bubbles : (term * term) list;  (* M4: declarative ground EUF equality bubbles *)
  var_levels : (int * int) list;    (* M2: scope level per frame var (default 0) *)
  name_levels : (int * int) list;   (* M2: scope level per generative name (default 0) *)
}

let empty_state ?(theory = syntactic_theory) () =
  {
    theory;
    nvars = 0;
    nnames = 0;
    next_id = 1;
    born = [];
    binds = [];
    apart = [];
    occs = [];
    rev = 0;
    grade = 1.0;
    draws = [];
    eta_enabled = false;
    pair_eta_enabled = false;
    rational_enabled = false;
    eq_bubbles = [];
    var_levels = [];
    name_levels = [];
  }

let assoc_level idx lst =
  match List.assoc_opt idx lst with Some l -> l | None -> 0

let set_assoc_level idx lvl lst =
  let rest = List.filter (fun (k, _) -> k <> idx) lst in
  if lvl = 0 then rest else (idx, lvl) :: rest

(* ========================================================================== *)
(* 3. Internal Unification Environment (Frame Vars + WAM Locals + Budget)     *)
(* ========================================================================== *)

type var_key = VFrame of int | VLocal of int

let term_of_key = function VFrame i -> Var i | VLocal i -> Local i

type env = {
  mutable vbinds : (var_key * term) list;
  mutable fuel : int option;
  theory : theory;
  mutable ho_top : int;
  mutable local_levels : (int * int) list;
  var_levels : (int * int) list;
  name_levels : (int * int) list;
  eta_enabled : bool;
  pair_eta_enabled : bool;
  rational_enabled : bool;
  eq_bubbles : (term * term) list;
}

exception Budget_out

let tick e =
  match e.fuel with
  | None -> ()
  | Some n ->
      if n <= 0 then raise Budget_out else e.fuel <- Some (n - 1)

let env_var_level e = function
  | VFrame i -> assoc_level i e.var_levels
  | VLocal i -> assoc_level i e.local_levels

let env_name_level e idx = assoc_level idx e.name_levels

let env_fresh_local e lvl =
  let idx = e.ho_top in
  e.ho_top <- idx + 1;
  if lvl <> 0 then e.local_levels <- (idx, lvl) :: e.local_levels;
  Local idx

let rec deref e t =
  tick e;
  let t = e.theory.normalize t in
  match t with
  | Var i -> (
      match List.assoc_opt (VFrame i) e.vbinds with
      | Some t' -> deref e t'
      | None -> t)
  | Local i -> (
      match List.assoc_opt (VLocal i) e.vbinds with
      | Some t' -> deref e t'
      | None -> t)
  | App ("@apply", [ fn ]) -> (
      let fn' = deref e fn in
      match fn' with
      | Var _ | Local _ -> App ("@apply", [ fn' ])
      | _ -> fn')
  | App ("@apply", fn :: args) when args <> [] -> (
      let fn' = deref e fn in
      match fn' with
      | Lam _ -> deref e (beta_apply fn' args)
      | App ("@apply", xs) when xs <> [] -> deref e (beta_apply fn' args)
      | _ -> App ("@apply", fn' :: args))
  | App (("fst" | "snd" as proj), [ p ]) when e.pair_eta_enabled -> (
      match deref e p with
      | App ("pair", [ a; b ]) -> deref e (if proj = "fst" then a else b)
      | _ -> t)
  | _ -> t

let rec resolve_env e t =
  match deref e t with
  | App (f, args) ->
      let args' = List.map (resolve_env e) args in
      let res =
        if f = "@apply" then
          match args' with
          | [ fn' ] -> (
              match fn' with
              | Var _ | Local _ -> App (f, args')
              | _ -> fn')
          | Lam _ :: rest when rest <> [] -> resolve_env e (beta_apply (List.hd args') rest)
          | App ("@apply", xs) :: rest when xs <> [] && rest <> [] ->
              beta_apply (List.hd args') rest
          | _ -> App (f, args')
        else if e.pair_eta_enabled && f = "fst" then
          match args' with [ App ("pair", [ a; _ ]) ] -> a | _ -> App (f, args')
        else if e.pair_eta_enabled && f = "snd" then
          match args' with [ App ("pair", [ _; b ]) ] -> b | _ -> App (f, args')
        else App (f, args')
      in
      e.theory.normalize res
  | Lam b -> Lam (resolve_env e b)
  | other -> other

let bind_first k1 k2 =
  match (k1, k2) with
  | VLocal _, VFrame _ -> true
  | VFrame _, VLocal _ -> false
  | VLocal a, VLocal b -> a > b
  | VFrame a, VFrame b -> a > b

(* ---- M4: Rational-tree coinductive bisimilarity & ground EUF congruence closure ---- *)

let rec term_has_apply = function
  | App ("@apply", _) -> true
  | App (_, args) -> List.exists term_has_apply args
  | Lam b -> term_has_apply b
  | _ -> false

let deref_rat e t =
  let rec go lim t =
    if lim <= 0 then t
    else
      match t with
      | Var i -> (
          match List.assoc_opt (VFrame i) e.vbinds with
          | Some t' -> go (lim - 1) t'
          | None -> t)
      | Local i -> (
          match List.assoc_opt (VLocal i) e.vbinds with
          | Some t' -> go (lim - 1) t'
          | None -> t)
      | _ -> t
  in
  go 1024 t

let cc_build e extra_terms =
  let id_of = Hashtbl.create 64 in
  let terms = ref [] in
  let apps = ref [] in
  let next_id = ref 0 in
  let rec collect t =
    if not (Hashtbl.mem id_of t) then (
      let id = !next_id in
      incr next_id;
      Hashtbl.add id_of t id;
      terms := t :: !terms;
      match t with
      | App (f, args) when args <> [] ->
          List.iter collect args;
          apps := (id, f, List.map (Hashtbl.find id_of) args) :: !apps
      | Lam b -> collect b
      | _ -> ())
  in
  List.iter collect extra_terms;
  List.iter (fun (l, r) -> collect l; collect r) e.eq_bubbles;
  List.iter (fun (k, rhs) -> collect (term_of_key k); collect rhs) e.vbinds;
  let n = !next_id in
  let uf = Array.init n (fun i -> i) in
  let rec find x =
    if x < 0 || x >= n then x
    else
      let p = uf.(x) in
      if p = x then x else find p
  in
  let union x y =
    let rx = find x and ry = find y in
    if rx = ry then false
    else (
      if rx < ry then uf.(ry) <- rx else uf.(rx) <- ry;
      true)
  in
  let union_terms a b =
    match (Hashtbl.find_opt id_of a, Hashtbl.find_opt id_of b) with
    | Some ia, Some ib -> ignore (union ia ib)
    | _ -> ()
  in
  List.iter
    (fun (k, _) ->
      let tk = term_of_key k in
      let d = deref_rat e tk in
      if d <> tk then union_terms tk d)
    e.vbinds;
  List.iter
    (fun (l, r) -> union_terms (deref_rat e l) (deref_rat e r))
    e.eq_bubbles;
  let app_arr = Array.of_list (List.rev !apps) in
  let m = Array.length app_arr in
  let changed = ref true in
  while !changed do
    changed := false;
    for i = 0 to m - 1 do
      let idu, fu, au = app_arr.(i) in
      let ru = ref (find idu) in
      let lu = List.length au in
      for j = i + 1 to m - 1 do
        let idv, fv, av = app_arr.(j) in
        if find idv <> !ru && fu = fv && lu = List.length av then
          if List.for_all2 (fun a b -> find a = find b) au av then
            if union idu idv then (
              changed := true;
              ru := find idu)
      done
    done
  done;
  fun a b ->
    if a = b then true
    else
      match (Hashtbl.find_opt id_of a, Hashtbl.find_opt id_of b) with
      | Some ia, Some ib -> find ia = find ib
      | _ -> false

let same_rational e a b =
  let cc = if e.eq_bubbles <> [] then cc_build e [ a; b ] else fun x y -> x = y in
  let seen = Hashtbl.create 32 in
  let stack = ref [ (a, b) ] in
  let ok = ref true in
  while !ok && !stack <> [] do
    tick e;
    match !stack with
    | [] -> ()
    | (rx, ry) :: rest ->
        stack := rest;
        let x = deref_rat e rx and y = deref_rat e ry in
        if x = y || (e.eq_bubbles <> [] && cc x y) then ()
        else
          let key = if compare x y <= 0 then (x, y) else (y, x) in
          if Hashtbl.mem seen key then ()
          else (
            Hashtbl.add seen key ();
            match (x, y) with
            | Lam bx, Lam by -> stack := (bx, by) :: !stack
            | App (fx, ax), App (fy, ay) when fx = fy && List.length ax = List.length ay ->
                stack := List.rev_append (List.combine ax ay) !stack
            | _ -> ok := false)
  done;
  !ok

let acyclic_rat e =
  let color = Hashtbl.create 32 in
  let rec dfs_key k =
    match Hashtbl.find_opt color k with
    | Some 2 -> true
    | Some 1 -> false
    | _ -> (
        match List.assoc_opt k e.vbinds with
        | None ->
            Hashtbl.replace color k 2;
            true
        | Some rhs ->
            Hashtbl.replace color k 1;
            let ok = dfs_term rhs in
            if ok then Hashtbl.replace color k 2;
            ok)
  and dfs_term = function
    | Var i -> dfs_key (VFrame i)
    | Local i -> dfs_key (VLocal i)
    | Lam b -> dfs_term b
    | App (_, args) -> List.for_all dfs_term args
    | _ -> true
  in
  List.for_all (fun (k, _) -> dfs_key k) e.vbinds

let unify_rational e a b =
  let cc = ref (if e.eq_bubbles <> [] then cc_build e [ a; b ] else fun x y -> x = y) in
  let seen = Hashtbl.create 32 in
  let stack = ref [ (a, b) ] in
  let ok = ref true in
  while !ok && !stack <> [] do
    tick e;
    match !stack with
    | [] -> ()
    | (rx, ry) :: rest ->
        stack := rest;
        let x = deref_rat e rx and y = deref_rat e ry in
        if x = y || (e.eq_bubbles <> [] && !cc x y) then ()
        else
          let as_key = function Var i -> Some (VFrame i) | Local i -> Some (VLocal i) | _ -> None in
          match (as_key x, as_key y) with
          | Some k1, Some k2 ->
              if bind_first k1 k2 then e.vbinds <- (k1, y) :: e.vbinds
              else e.vbinds <- (k2, x) :: e.vbinds
          | Some k1, None -> e.vbinds <- (k1, y) :: e.vbinds
          | None, Some k2 -> e.vbinds <- (k2, x) :: e.vbinds
          | None, None -> (
              let rigid_ok =
                match (x, y) with
                | Lam _, Lam _ -> true
                | App (fx, ax), App (fy, ay) -> fx = fy && List.length ax = List.length ay
                | _ -> false
              in
              if not rigid_ok then (
                if e.eq_bubbles <> [] then (
                  cc := cc_build e [ a; b; x; y ];
                  if !cc x y then () else ok := false)
                else ok := false)
              else
                let key = if compare x y <= 0 then (x, y) else (y, x) in
                if not (Hashtbl.mem seen key) then (
                  Hashtbl.add seen key ();
                  match (x, y) with
                  | Lam bx, Lam by -> stack := (bx, by) :: !stack
                  | App (_, ax), App (_, ay) ->
                      stack := List.rev_append (List.combine ax ay) !stack
                  | _ -> ()))
  done;
  if !ok && not e.rational_enabled then acyclic_rat e else !ok

let resolve_rational_env e t =
  let rec go act_var depth t =
    if depth > 256 then t
    else
      match t with
      | Var v ->
          if List.mem v act_var then t
          else (
            match List.assoc_opt (VFrame v) e.vbinds with
            | Some b -> go (v :: act_var) (depth + 1) b
            | None -> t)
      | Lam b -> Lam (go act_var (depth + 1) b)
      | App (f, args) -> App (f, List.map (go act_var (depth + 1)) args)
      | other -> other
  in
  go [] 0 t

let rec same e a b =
  if
    (e.rational_enabled || e.eq_bubbles <> [])
    && not e.eta_enabled
    && not e.pair_eta_enabled
    && not (term_has_apply a)
    && not (term_has_apply b)
  then same_rational e a b
  else
  let x = deref e a and y = deref e b in
  if x = y then true
  else
    match (x, y) with
    | Lam bx, Lam by -> same e bx by
    | Lam bx, _ when e.eta_enabled ->
        let y_exp = beta_apply (shift_bvar 1 0 y) [ BVar 0 ] in
        same e bx y_exp
    | _, Lam _ when e.eta_enabled -> same e y x
    | App ("pair", [ a0; a1 ]), _ when e.pair_eta_enabled && not (is_pair_term y) ->
        same e a0 (App ("fst", [ y ])) && same e a1 (App ("snd", [ y ]))
    | _, App ("pair", [ _; _ ]) when e.pair_eta_enabled && not (is_pair_term x) ->
        same e y x
    | App (fx, ax), App (fy, ay) when fx = fy && List.length ax = List.length ay ->
        List.for_all2 (same e) ax ay
    | _ -> false

let as_miller_flex e depth t =
  match t with
  | Var i -> Some (VFrame i, [], false)
  | Local i -> Some (VLocal i, [], false)
  | App ("@apply", fn :: args) when List.length args <= 32 -> (
      match deref e fn with
      | (Var _ | Local _) as fv ->
          let key = match fv with Var i -> VFrame i | Local i -> VLocal i | _ -> assert false in
          let rec parse_sp seen acc = function
            | [] -> Some (key, List.rev acc, true)
            | a :: rest -> (
                match deref e a with
                | BVar y when y < depth && not (List.mem y seen) ->
                    parse_sp (y :: seen) (y :: acc) rest
                | _ -> None)
          in
          parse_sp [] [] args
      | _ -> None)
  | _ -> None

(* 0 = none, 1 = guarded (only directly inside fst(var)/snd(var)), 2 = bare occurs *)
let rec occurs_pair_mode e key term =
  let t = deref e term in
  match t with
  | Var i when key = VFrame i -> 2
  | Local i when key = VLocal i -> 2
  | Lam b -> occurs_pair_mode e key b
  | App (("fst" | "snd"), [ arg ]) -> (
      let a = deref e arg in
      match a with
      | Var i when key = VFrame i -> 1
      | Local i when key = VLocal i -> 1
      | _ -> occurs_pair_mode e key a)
  | App (_, args) ->
      List.fold_left
        (fun best a ->
          if best = 2 then 2 else max best (occurs_pair_mode e key a))
        0 args
  | _ -> 0

let find_index_opt x xs =
  let rec go i = function
    | [] -> None
    | y :: rest -> if y = x then Some i else go (i + 1) rest
  in
  go 0 xs

let rec prune_rename e depth fn_key fn_level ys extra term =
  let arity = List.length ys in
  let t = deref e term in
  match t with
  | Var i when fn_key = VFrame i -> None
  | Local i when fn_key = VLocal i -> None
  | Name idx -> if env_name_level e idx > fn_level then None else Some t
  | BVar k ->
      if k < extra then Some t
      else
        let i = k - extra in
        if i < depth then
          match find_index_opt i ys with
          | Some pos -> Some (BVar (extra + (arity - 1 - pos)))
          | None -> None
        else Some (BVar (k - depth + arity))
  | Var i ->
      let kv = VFrame i in
      if env_var_level e kv <= fn_level then Some t
      else
        let z = env_fresh_local e fn_level in
        e.vbinds <- (kv, z) :: e.vbinds;
        Some z
  | Local i ->
      let kv = VLocal i in
      if env_var_level e kv <= fn_level then Some t
      else
        let z = env_fresh_local e fn_level in
        e.vbinds <- (kv, z) :: e.vbinds;
        Some z
  | Lam b ->
      Option.map (fun b' -> Lam b')
        (prune_rename e depth fn_key fn_level ys (extra + 1) b)
  | App (sym, args) ->
      let pruned =
        if sym = "@apply" then
          match args with
          | g :: sp_args when sp_args <> [] && List.length sp_args <= 32 -> (
              let g' = deref e g in
              match g' with
              | Var i when fn_key = VFrame i -> Some None
              | Local i when fn_key = VLocal i -> Some None
              | (Var _ | Local _) as gv -> (
                  let kg = match gv with Var i -> VFrame i | Local i -> VLocal i | _ -> assert false in
                  let b = List.length sp_args in
                  let rec parse_u seen acc = function
                    | [] -> Some (List.rev acc)
                    | a :: rest -> (
                        match deref e a with
                        | BVar u when u < extra + depth && not (List.mem u seen) ->
                            parse_u (u :: seen) (u :: acc) rest
                        | _ -> None)
                  in
                  match parse_u [] [] sp_args with
                  | None -> None
                  | Some us ->
                      let keep_info =
                        List.mapi
                          (fun j uj ->
                            if uj < extra then Some (b - 1 - j, uj)
                            else
                              match find_index_opt (uj - extra) ys with
                              | Some pos -> Some (b - 1 - j, extra + (arity - 1 - pos))
                              | None -> None)
                          us
                      in
                      let any_dropped = List.exists Option.is_none keep_info in
                      let lvl_g = env_var_level e kg in
                      if any_dropped || lvl_g > fn_level then (
                        let min_lvl = min lvl_g fn_level in
                        let h = env_fresh_local e min_lvl in
                        let kept_g = List.filter_map (Option.map fst) keep_info in
                        let mapped = List.filter_map (Option.map snd) keep_info in
                        e.vbinds <- (kg, build_proj h b kept_g) :: e.vbinds;
                        Some (Some (build_proj h 0 mapped)))
                      else None)
              | _ -> None)
          | _ -> None
        else None
      in
      (match pruned with
      | Some res -> res
      | None ->
          let rec map_all acc = function
            | [] ->
                let args' = List.rev acc in
                if sym = "@apply" then
                  match args' with
                  | [ fn' ] -> (
                      match fn' with
                      | Var _ | Local _ -> Some (App (sym, args'))
                      | _ -> Some fn')
                  | Lam _ :: rest when rest <> [] -> Some (beta_apply (List.hd args') rest)
                  | App ("@apply", xs) :: rest when xs <> [] && rest <> [] ->
                      Some (beta_apply (List.hd args') rest)
                  | _ -> Some (App (sym, args'))
                else Some (App (sym, args'))
            | a :: rest -> (
                match prune_rename e depth fn_key fn_level ys extra a with
                | None -> None
                | Some a' -> map_all (a' :: acc) rest)
          in
          map_all [] args)
  | other -> Some other

let occurs_fast e key term =
  let seen = Hashtbl.create 64 in
  let rec go t =
    let t = deref e t in
    match t with
    | Var i -> key = VFrame i
    | Local i -> key = VLocal i
    | App (_, args) ->
        if Hashtbl.mem seen t then false
        else (
          Hashtbl.add seen t ();
          List.exists go args)
    | Lam b ->
        if Hashtbl.mem seen t then false
        else (
          Hashtbl.add seen t ();
          go b)
    | _ -> false
  in
  go term

let rec unify_depth e depth a b =
  if
    depth = 0
    && (e.rational_enabled || e.eq_bubbles <> [])
    && not e.eta_enabled
    && not e.pair_eta_enabled
    && not (term_has_apply a)
    && not (term_has_apply b)
  then unify_rational e a b
  else
  let x = deref e a and y = deref e b in
  if x = y then true
  else if (e.eta_enabled || e.pair_eta_enabled) && same e x y then true
  else
    match (as_miller_flex e depth x, as_miller_flex e depth y) with
    | Some (k1, ys, true), Some (k2, zs, true)
    | Some (k1, ys, false), Some (k2, zs, false) ->
        let ar1 = List.length ys and ar2 = List.length zs in
        if k1 = k2 then
          if ar1 <> ar2 then false
          else
            let p1 =
              List.mapi (fun i yv -> if yv = List.nth zs i then Some (ar1 - 1 - i) else None) ys
              |> List.filter_map Fun.id
            in
            if List.length p1 = ar1 then true
            else
              let h = env_fresh_local e (env_var_level e k1) in
              e.vbinds <- (k1, build_proj h ar1 p1) :: e.vbinds;
              true
        else
          let p1_opt =
            List.fold_right
              (fun zv acc ->
                match (acc, find_index_opt zv ys) with
                | Some ps, Some i -> Some ((ar1 - 1 - i) :: ps)
                | _ -> None)
              zs (Some [])
          in
          let p2_opt =
            List.fold_right
              (fun yv acc ->
                match (acc, find_index_opt yv zs) with
                | Some ps, Some j -> Some ((ar2 - 1 - j) :: ps)
                | _ -> None)
              ys (Some [])
          in
          let l1 = env_var_level e k1 and l2 = env_var_level e k2 in
          let can1 = Option.is_some p1_opt && l2 <= l1 in
          let can2 = Option.is_some p2_opt && l1 <= l2 in
          if can1 && (not can2 || bind_first k1 k2) then (
            e.vbinds <- (k1, build_proj (term_of_key k2) ar1 (Option.get p1_opt)) :: e.vbinds;
            true)
          else if can2 then (
            e.vbinds <- (k2, build_proj (term_of_key k1) ar2 (Option.get p2_opt)) :: e.vbinds;
            true)
          else
            let h = env_fresh_local e (min l1 l2) in
            let common =
              List.mapi
                (fun i yv ->
                  match find_index_opt yv zs with
                  | Some j -> Some (ar1 - 1 - i, ar2 - 1 - j)
                  | None -> None)
                ys
              |> List.filter_map Fun.id
            in
            let p1 = List.map fst common and p2 = List.map snd common in
            e.vbinds <- (k1, build_proj h ar1 p1) :: e.vbinds;
            e.vbinds <- (k2, build_proj h ar2 p2) :: e.vbinds;
            true
    | Some (_, _, true), Some (_, _, false) | None, Some _ -> unify_depth e depth y x
    | Some (k1, ys, m1), (Some (_, _, true) | None) -> (
        let eff_depth = if m1 then depth else 0 in
        if e.pair_eta_enabled && ys = [] && is_pair_term y then
          match occurs_pair_mode e k1 y with
          | 2 -> false
          | 1 ->
              let lvl = env_var_level e k1 in
              let z0 = env_fresh_local e lvl in
              let z1 = env_fresh_local e lvl in
              let pz = App ("pair", [ z0; z1 ]) in
              e.vbinds <- (k1, pz) :: e.vbinds;
              unify_depth e depth pz y
          | _ -> (
              match prune_rename e eff_depth k1 (env_var_level e k1) ys 0 y with
              | Some body ->
                  e.vbinds <- (k1, wrap_lams (List.length ys) body) :: e.vbinds;
                  true
              | None -> false)
        else if
          eff_depth = 0 && ys = [] && e.var_levels = [] && e.name_levels = [] && e.local_levels = []
        then
          if occurs_fast e k1 y then false
          else (
            e.vbinds <- (k1, y) :: e.vbinds;
            true)
        else
          match prune_rename e eff_depth k1 (env_var_level e k1) ys 0 y with
          | Some body ->
              e.vbinds <- (k1, wrap_lams (List.length ys) body) :: e.vbinds;
              true
          | None -> false)
    | None, None -> (
        match (x, y) with
        | Lam bx, Lam by -> unify_depth e (depth + 1) bx by
        | Lam bx, _ when e.eta_enabled ->
            let y_exp = beta_apply (shift_bvar 1 0 y) [ BVar 0 ] in
            unify_depth e (depth + 1) bx y_exp
        | _, Lam _ when e.eta_enabled -> unify_depth e depth y x
        | App ("pair", [ a0; a1 ]), _ when e.pair_eta_enabled && not (is_pair_term y) ->
            unify_depth e depth a0 (App ("fst", [ y ]))
            && unify_depth e depth a1 (App ("snd", [ y ]))
        | _, App ("pair", [ _; _ ]) when e.pair_eta_enabled && not (is_pair_term x) ->
            unify_depth e depth y x
        | App (fx, ax), App (fy, ay) when fx = fy && List.length ax = List.length ay ->
            List.for_all2 (unify_depth e depth) ax ay
        | _ -> false)

let unify e a b =
  let saved_binds = e.vbinds and saved_top = e.ho_top and saved_lvls = e.local_levels in
  let ok = unify_depth e 0 a b in
  if not ok then (
    e.vbinds <- saved_binds;
    e.ho_top <- saved_top;
    e.local_levels <- saved_lvls);
  ok

let separated e apart_list =
  List.for_all (fun (l, r) -> not (same e l r)) apart_list

let possible e apart_list a b =
  let saved_binds = e.vbinds and saved_top = e.ho_top and saved_lvls = e.local_levels in
  let ok = unify e a b && separated e apart_list in
  e.vbinds <- saved_binds;
  e.ho_top <- saved_top;
  e.local_levels <- saved_lvls;
  ok

(* ========================================================================== *)
(* 4. Checks, Queries, Aggregates, Maximality, and Firing Verdicts            *)
(* ========================================================================== *)

type member_tri = MemOut | MemIn | MemDepends
type tri = TriTrue | TriFalse | TriUnknown

type agg_kind =
  | AggSize of int
  | AggSum of int64
  | AggMin of int64
  | AggMax of int64
  | AggBag of term list

type check =
  | CEqual of term * term
  | CDifferent of term * term
  | CLess of term * term
  | CLessEq of term * term
  | CAny of space_id * term
  | CNone of space_id * term
  | CCount of space_id * term * int
  | CCollect of space_id * term * occ_id list
  | CDeclQuery of space_id * term * occ_id list
  | CDeclAgg of space_id * term * int * agg_kind
  | CDeclBest of {
      d_space : space_id;
      d_pattern : term;
      d_candidate : occ_id;
      d_score_arg : int;
      d_strict_unique : bool;
    }
  | CRegionQuery of space_id * (env -> term -> member_tri) * occ_id list
  | CAggregate of space_id * (env -> term -> member_tri) * (env -> term -> int64 option) * agg_kind
  | CBest of {
      space : space_id;
      region : env -> term -> member_tri;
      score : env -> term -> int64 option;
      candidate : occ_id;
      strict_unique : bool;
    }
  | CHost of (env -> tri)

type make_spec = {
  m_label : term;
  m_id : occ_id option;
  m_space : space_id;
  m_schema_locals : int;
}

type ask_cut = AskAfterTells | AskBeforeTells

type firing = {
  locals : int;
  fresh : int;
  takes : (term * occ_id) list;
  reads : (term * occ_id) list;
  makes : make_spec list;
  tells : (term * term) list;
  apart : (term * term) list;
  checks : check list;
  ask_cut : ask_cut;
  rights : space_id -> perm;
  budget : int option;
  grade_factor : float;
  allow_read_of_taken : bool;
  local_levels : int list;
  fresh_levels : int list;
}

let default_firing =
  {
    locals = 0;
    fresh = 0;
    takes = [];
    reads = [];
    makes = [];
    tells = [];
    apart = [];
    checks = [];
    ask_cut = AskAfterTells;
    rights = (fun _ -> perm_all);
    budget = None;
    grade_factor = 1.0;
    allow_read_of_taken = false;
    local_levels = [];
    fresh_levels = [];
  }

type reason = RShapes | RFits | RPermissions | RUnsolvable | RGuard of int

type step_result = {
  next_state : state;
  made_ids : occ_id list;
  local_values : term list;
  first_name : int;
}

type verdict =
  | Admitted of step_result
  | Refused of reason
  | NoVerdict
  | BudgetExhausted

(* Scope validation & fresh-name opening *)
let rec open_term ~nvars ~nnames ~locals ~fresh ~base_name t =
  match t with
  | Var i -> if i >= 0 && i < nvars then Some t else None
  | Name i -> if i >= 0 && i < nnames then Some t else None
  | Local i -> if i >= 0 && i < locals then Some t else None
  | Fresh j ->
      if j >= 0 && j < fresh then Some (Name (base_name + j)) else None
  | Code _ | Str _ | BVar _ -> Some t
  | Lam b ->
      Option.map (fun b' -> Lam b')
        (open_term ~nvars ~nnames ~locals ~fresh ~base_name b)
  | App (f, args) ->
      let rec map_all acc = function
        | [] -> Some (App (f, List.rev acc))
        | x :: xs -> (
            match open_term ~nvars ~nnames ~locals ~fresh ~base_name x with
            | None -> None
            | Some x' -> map_all (x' :: acc) xs)
      in
      map_all [] args

(* Open a stored schema's private Local 0..k-1 into fresh local slots base..base+k-1,
   preserving all captured caller frame Vars! *)
let rec open_schema ~base t =
  match t with
  | Local i -> Local (base + i)
  | Lam b -> Lam (open_schema ~base b)
  | App (f, args) -> App (f, List.map (open_schema ~base) args)
  | other -> other

type arith_result = ArithOk of int64 | ArithNotInt | ArithOverflow

let checked_add_i64 va vb =
  if
    (vb > 0L && va > Int64.sub Int64.max_int vb)
    || (vb < 0L && va < Int64.sub Int64.min_int vb)
  then None
  else Some (Int64.add va vb)

(* Rule-level arithmetic evaluation: integer Code or rule-written (+ A B).
   Declines with ArithOverflow whenever the exact sum leaves signed 64-bit range. *)
let eval_arith e t =
  let eval_atom x =
    match deref e x with Code v -> ArithOk v | _ -> ArithNotInt
  in
  match t with
  | App ("+", [ a; b ]) -> (
      match (eval_atom a, eval_atom b) with
      | ArithOk va, ArithOk vb -> (
          match checked_add_i64 va vb with
          | Some s -> ArithOk s
          | None -> ArithOverflow)
      | _ -> ArithNotInt)
  | _ -> eval_atom t

type match_class = MCDefinite | MCImpossible | MCPossible | MCUndetermined

let classify_occ e apart_list scratch pattern occ =
  if occ.schema_locals > 0 then
    let opened = open_schema ~base:scratch occ.label in
    if possible e apart_list pattern opened then MCUndetermined else MCImpossible
  else if same e pattern occ.label then MCDefinite
  else if possible e apart_list pattern occ.label then MCPossible
  else MCImpossible

let rec has_wild = function
  | App ("_", []) -> true
  | App (_, args) -> List.exists has_wild args
  | Lam b -> has_wild b
  | _ -> false

let inst_wilds base term =
  let next = ref base in
  let rec go = function
    | App ("_", []) ->
        let idx = !next in
        incr next;
        Local idx
    | App (f, args) -> App (f, List.map go args)
    | Lam b -> Lam (go b)
    | other -> other
  in
  (go term, !next)

let rec m3_pat_match e pat lbl =
  let dp = deref e pat in
  match dp with
  | App ("_", []) -> true
  | _ -> (
      let dl = deref e lbl in
      if dp = dl then true
      else
        match (dp, dl) with
        | App (fp, ap), App (fl, al) when fp = fl && List.length ap = List.length al ->
            List.for_all2 (m3_pat_match e) ap al
        | Lam bp, Lam bl -> m3_pat_match e bp bl
        | _ -> same e dp dl)

let classify_m3_occ e apart_list scratch pat pat_wild use_wild occ =
  if occ.schema_locals > 0 then
    let opened = open_schema ~base:scratch occ.label in
    if possible e apart_list pat_wild opened then MCUndetermined else MCImpossible
  else
    let def = if use_wild then m3_pat_match e pat occ.label else same e pat occ.label in
    if def then MCDefinite
    else if possible e apart_list pat_wild occ.label then MCPossible
    else MCImpossible

let sort_occs xs = List.sort compare xs
let uniq_occs xs =
  let rec go = function
    | a :: (b :: _ as rest) when a = b -> go rest
    | a :: rest -> a :: go rest
    | [] -> []
  in
  go (sort_occs xs)

let check_entailed st e apart_list scratch rights = function
  | CEqual (a, b) -> if same e a b then TriTrue else TriFalse
  | CDifferent (a, b) -> if possible e apart_list a b then TriFalse else TriTrue
  | CLess (a, b) -> (
      match eval_arith e a with
      | ArithNotInt -> TriFalse
      | ArithOverflow -> TriUnknown
      | ArithOk va -> (
          match eval_arith e b with
          | ArithNotInt -> TriFalse
          | ArithOverflow -> TriUnknown
          | ArithOk vb -> if va < vb then TriTrue else TriFalse))
  | CLessEq (a, b) -> (
      match eval_arith e a with
      | ArithNotInt -> TriFalse
      | ArithOverflow -> TriUnknown
      | ArithOk va -> (
          match eval_arith e b with
          | ArithNotInt -> TriFalse
          | ArithOverflow -> TriUnknown
          | ArithOk vb -> if va <= vb then TriTrue else TriFalse))
  | CAny (sp, pat) ->
      if not (rights sp).observe then TriFalse
      else
        let occs = List.filter (fun o -> o.space = sp) st.occs in
        if List.exists (fun o -> classify_occ e apart_list scratch pat o = MCDefinite) occs
        then TriTrue
        else TriFalse
  | CNone (sp, pat) ->
      if not (rights sp).observe then TriFalse
      else
        let occs = List.filter (fun o -> o.space = sp) st.occs in
        let rec go undet = function
          | [] -> if undet then TriUnknown else TriTrue
          | o :: rest -> (
              match classify_occ e apart_list scratch pat o with
              | MCDefinite | MCPossible -> TriFalse
              | MCUndetermined -> go true rest
              | MCImpossible -> go undet rest)
        in
        go false occs
  | CCount (sp, pat, expected) ->
      if not (rights sp).observe then TriFalse
      else
        let occs = List.filter (fun o -> o.space = sp) st.occs in
        let rec go def undet = function
          | [] ->
              if undet then TriUnknown
              else if def = expected then TriTrue
              else TriFalse
          | o :: rest -> (
              match classify_occ e apart_list scratch pat o with
              | MCPossible -> TriFalse
              | MCDefinite -> go (def + 1) undet rest
              | MCUndetermined -> go def true rest
              | MCImpossible -> go def undet rest)
        in
        go 0 false occs
  | CCollect (sp, pat, seen) ->
      if not (rights sp).observe then TriFalse
      else
        let occs = List.filter (fun o -> o.space = sp) st.occs in
        let rec go acc undet = function
          | [] ->
              if undet then TriUnknown
              else if sort_occs acc = uniq_occs seen then TriTrue
              else TriFalse
          | o :: rest -> (
              match classify_occ e apart_list scratch pat o with
              | MCPossible -> TriFalse
              | MCDefinite -> go (o.id :: acc) undet rest
              | MCUndetermined -> go acc true rest
              | MCImpossible -> go acc undet rest)
        in
        go [] false occs
  | CDeclQuery (sp, pat, seen) ->
      if sp <> 0xffffffff && not (rights sp).observe then TriFalse
      else if List.exists (fun id -> id <= 0) seen then TriFalse
      else
        let u_seen = uniq_occs seen in
        let occs = List.filter (fun o -> sp = 0xffffffff || o.space = sp) st.occs in
        let use_wild = has_wild pat in
        let max_sch = List.fold_left (fun acc o -> max acc o.schema_locals) 0 st.occs in
        let pat_wild, next_wild = if use_wild then inst_wilds (scratch + max_sch) pat else (pat, scratch + max_sch) in
        let e = { e with ho_top = max e.ho_top next_wild } in
        let rec go matched undet = function
          | [] ->
              if undet then TriUnknown
              else if matched = List.length u_seen then TriTrue
              else TriFalse
          | o :: rest -> (
              match classify_m3_occ e apart_list scratch pat pat_wild use_wild o with
              | MCImpossible -> go matched undet rest
              | MCPossible -> TriFalse
              | MCUndetermined -> go matched true rest
              | MCDefinite ->
                  if not (List.mem o.id u_seen) then TriFalse
                  else go (matched + 1) undet rest)
        in
        go 0 false occs
  | CDeclAgg (sp, pat, score_arg, agg) ->
      if sp <> 0xffffffff && not (rights sp).observe then TriFalse
      else
        let occs = List.filter (fun o -> sp = 0xffffffff || o.space = sp) st.occs in
        let use_wild = has_wild pat in
        let max_sch = List.fold_left (fun acc o -> max acc o.schema_locals) 0 st.occs in
        let pat_wild, next_wild = if use_wild then inst_wilds (scratch + max_sch) pat else (pat, scratch + max_sch) in
        let e = { e with ho_top = max e.ho_top next_wild } in
        let eval_score lbl =
          if score_arg < 0 then eval_arith e lbl
          else
            match deref e lbl with
            | App (_, args) when score_arg < List.length args ->
                eval_arith e (List.nth args score_arg)
            | _ -> ArithNotInt
        in
        let bag_arr = match agg with AggBag xs -> Array.of_list xs | _ -> [||] in
        let bag_used = Array.make (Array.length bag_arr) false in
        let rec go count accum has_val undet = function
          | [] -> (
              if undet then TriUnknown
              else
                match agg with
                | AggSize n -> if n >= 0 && count = n then TriTrue else TriFalse
                | AggSum exp -> if accum = exp then TriTrue else TriFalse
                | AggMin exp | AggMax exp ->
                    if has_val && accum = exp then TriTrue else TriFalse
                | AggBag _ -> if count = Array.length bag_arr then TriTrue else TriFalse)
          | o :: rest -> (
              match classify_m3_occ e apart_list scratch pat pat_wild use_wild o with
              | MCImpossible -> go count accum has_val undet rest
              | MCPossible -> TriFalse
              | MCUndetermined -> go count accum has_val true rest
              | MCDefinite -> (
                  let count' = count + 1 in
                  match agg with
                  | AggSize _ -> go count' accum has_val undet rest
                  | AggBag _ ->
                      let rec find_slot j =
                        if j >= Array.length bag_arr then false
                        else if (not bag_used.(j)) && same e o.label bag_arr.(j) then (
                          bag_used.(j) <- true;
                          true)
                        else find_slot (j + 1)
                      in
                      if not (find_slot 0) then TriFalse
                      else go count' accum has_val undet rest
                  | AggSum _ -> (
                      match eval_score o.label with
                      | ArithNotInt -> TriFalse
                      | ArithOverflow -> go count' accum has_val true rest
                      | ArithOk v -> (
                          match checked_add_i64 accum v with
                          | None -> go count' accum has_val true rest
                          | Some s' -> go count' s' has_val undet rest))
                  | AggMin _ -> (
                      match eval_score o.label with
                      | ArithNotInt -> TriFalse
                      | ArithOverflow -> go count' accum has_val true rest
                      | ArithOk v ->
                          let a' = if (not has_val) || v < accum then v else accum in
                          go count' a' true undet rest)
                  | AggMax _ -> (
                      match eval_score o.label with
                      | ArithNotInt -> TriFalse
                      | ArithOverflow -> go count' accum has_val true rest
                      | ArithOk v ->
                          let a' = if (not has_val) || v > accum then v else accum in
                          go count' a' true undet rest)))
        in
        go 0 0L false false occs
  | CDeclBest { d_space = sp; d_pattern = pat; d_candidate = cand_occ; d_score_arg = score_arg; d_strict_unique = strict_unique } ->
      if sp <> 0xffffffff && not (rights sp).observe then TriFalse
      else
        let occs = List.filter (fun o -> sp = 0xffffffff || o.space = sp) st.occs in
        let use_wild = has_wild pat in
        let max_sch = List.fold_left (fun acc o -> max acc o.schema_locals) 0 st.occs in
        let pat_wild, next_wild = if use_wild then inst_wilds (scratch + max_sch) pat else (pat, scratch + max_sch) in
        let e = { e with ho_top = max e.ho_top next_wild } in
        let eval_score lbl =
          if score_arg < 0 then eval_arith e lbl
          else
            match deref e lbl with
            | App (_, args) when score_arg < List.length args ->
                eval_arith e (List.nth args score_arg)
            | _ -> ArithNotInt
        in
        let rec go cand_score best_other undet = function
          | [] -> (
              match (cand_score, best_other) with
              | Some cs, Some bo
                when (if strict_unique then cs <= bo else cs < bo) ->
                  TriFalse
              | _ ->
                  if undet then TriUnknown
                  else if cand_score <> None then TriTrue
                  else TriFalse)
          | o :: rest -> (
              match classify_m3_occ e apart_list scratch pat pat_wild use_wild o with
              | MCImpossible -> go cand_score best_other undet rest
              | MCPossible -> TriFalse
              | MCUndetermined -> go cand_score best_other true rest
              | MCDefinite -> (
                  match eval_score o.label with
                  | ArithNotInt -> TriFalse
                  | ArithOverflow -> go cand_score best_other true rest
                  | ArithOk v ->
                      if o.id = cand_occ then go (Some v) best_other undet rest
                      else
                        let bo' =
                          match best_other with
                          | None -> Some v
                          | Some b -> Some (if v > b then v else b)
                        in
                        go cand_score bo' undet rest))
        in
        go None None false occs
  | CRegionQuery (sp, region, seen) ->
      if not (rights sp).observe then TriFalse
      else
        let occs = List.filter (fun o -> o.space = sp) st.occs in
        let rec go acc = function
          | [] -> if sort_occs acc = uniq_occs seen then TriTrue else TriFalse
          | o :: rest -> (
              let lbl = if o.schema_locals > 0 then o.label else resolve_env e o.label in
              match region e lbl with
              | MemDepends -> TriFalse
              | MemOut -> go acc rest
              | MemIn -> go (o.id :: acc) rest)
        in
        go [] occs
  | CAggregate (sp, region, val_of, agg) ->
      if not (rights sp).observe then TriFalse
      else
        let occs = List.filter (fun o -> o.space = sp) st.occs in
        let rec collect_in acc = function
          | [] -> Some (List.rev acc)
          | o :: rest -> (
              let lbl = if o.schema_locals > 0 then o.label else resolve_env e o.label in
              match region e lbl with
              | MemDepends -> None
              | MemOut -> collect_in acc rest
              | MemIn -> collect_in (lbl :: acc) rest)
        in
        (match collect_in [] occs with
        | None -> TriFalse
        | Some members -> (
            match agg with
            | AggSize n -> if List.length members = n then TriTrue else TriFalse
            | AggBag expected ->
                let norm xs = List.sort compare xs in
                if norm members = norm expected then TriTrue else TriFalse
            | AggSum expected ->
                let vals = List.filter_map (val_of e) members in
                if List.length vals <> List.length members then TriFalse
                else
                  let rec sum_all acc = function
                    | [] -> if acc = expected then TriTrue else TriFalse
                    | v :: rest -> (
                        match checked_add_i64 acc v with
                        | None -> TriUnknown
                        | Some acc' -> sum_all acc' rest)
                  in
                  sum_all 0L vals
            | AggMin expected ->
                let vals = List.filter_map (val_of e) members in
                if vals = [] || List.length vals <> List.length members then TriFalse
                else if List.fold_left min (List.hd vals) (List.tl vals) = expected then TriTrue
                else TriFalse
            | AggMax expected ->
                let vals = List.filter_map (val_of e) members in
                if vals = [] || List.length vals <> List.length members then TriFalse
                else if List.fold_left max (List.hd vals) (List.tl vals) = expected then TriTrue
                else TriFalse))
  | CBest { space = sp; region; score; candidate; strict_unique } ->
      if not (rights sp).observe then TriFalse
      else
        let occs = List.filter (fun o -> o.space = sp) st.occs in
        let rec gather cand_score others = function
          | [] -> (
              match cand_score with
              | None -> TriFalse
              | Some cs ->
                  let dominated =
                    List.exists
                      (fun s -> if strict_unique then s >= cs else s > cs)
                      others
                  in
                  if dominated then TriFalse else TriTrue)
          | o :: rest -> (
              let lbl = if o.schema_locals > 0 then o.label else resolve_env e o.label in
              match region e lbl with
              | MemDepends -> TriFalse
              | MemOut -> gather cand_score others rest
              | MemIn -> (
                  match score e lbl with
                  | None -> TriFalse
                  | Some sc ->
                      if o.id = candidate then gather (Some sc) others rest
                      else gather cand_score (sc :: others) rest))
        in
        gather None [] occs
  | CHost fn -> fn e

(* ========================================================================== *)
(* 5. The Single Fire Transition Rule (Shapes, Fits, Solvable, Entails)       *)
(* ========================================================================== *)

let has_dups xs =
  let rec go = function
    | [] -> false
    | x :: rest -> List.mem x rest || go rest
  in
  go xs

let step_decide ~commit ?(want_locals = false) st (f : firing) : verdict =
  try
    let nvars = st.nvars and nnames = st.nnames in
    let base_name = nnames in
    let open_f t =
      open_term ~nvars ~nnames ~locals:f.locals ~fresh:f.fresh ~base_name t
    in
    (* ---- 1. Shapes ---- *)
    let take_ids = List.map snd f.takes in
    if has_dups take_ids || List.exists (( <= ) 0 |> fun p x -> p x |> not) take_ids then
      Refused RShapes
    else
      let explicit_make_ids = List.filter_map (fun m -> m.m_id) f.makes in
      if has_dups explicit_make_ids || List.exists (fun id -> id <= 0) explicit_make_ids then
        Refused RShapes
      else
        let open_opt_list fn xs =
          let rec go acc = function
            | [] -> Some (List.rev acc)
            | x :: rest -> (
                match fn x with None -> None | Some y -> go (y :: acc) rest)
          in
          go [] xs
        in
        let opened_takes =
          open_opt_list (fun (p, id) -> Option.map (fun p' -> (p', id)) (open_f p)) f.takes
        and opened_reads =
          open_opt_list (fun (p, id) -> Option.map (fun p' -> (p', id)) (open_f p)) f.reads
        and opened_makes =
          open_opt_list
            (fun m ->
              let loc_limit = if m.m_schema_locals > 0 then m.m_schema_locals else f.locals in
              Option.map
                (fun l' -> { m with m_label = l' })
                (open_term ~nvars ~nnames ~locals:loc_limit ~fresh:f.fresh ~base_name m.m_label))
            f.makes
        and opened_tells =
          open_opt_list
            (fun (a, b) ->
              match (open_f a, open_f b) with
              | Some a', Some b' -> Some (a', b')
              | _ -> None)
            f.tells
        and opened_apart =
          open_opt_list
            (fun (a, b) ->
              match (open_f a, open_f b) with
              | Some a', Some b' -> Some (a', b')
              | _ -> None)
            f.apart
        and opened_checks =
          open_opt_list
            (function
              | CEqual (a, b) -> (
                  match (open_f a, open_f b) with
                  | Some a', Some b' -> Some (CEqual (a', b'))
                  | _ -> None)
              | CDifferent (a, b) -> (
                  match (open_f a, open_f b) with
                  | Some a', Some b' -> Some (CDifferent (a', b'))
                  | _ -> None)
              | CLess (a, b) -> (
                  match (open_f a, open_f b) with
                  | Some a', Some b' -> Some (CLess (a', b'))
                  | _ -> None)
              | CLessEq (a, b) -> (
                  match (open_f a, open_f b) with
                  | Some a', Some b' -> Some (CLessEq (a', b'))
                  | _ -> None)
              | CAny (sp, p) -> Option.map (fun p' -> CAny (sp, p')) (open_f p)
              | CNone (sp, p) -> Option.map (fun p' -> CNone (sp, p')) (open_f p)
              | CCount (sp, p, n) -> Option.map (fun p' -> CCount (sp, p', n)) (open_f p)
              | CCollect (sp, p, s) -> Option.map (fun p' -> CCollect (sp, p', s)) (open_f p)
              | CDeclQuery (sp, p, s) -> Option.map (fun p' -> CDeclQuery (sp, p', s)) (open_f p)
              | CDeclAgg (sp, p, sa, agg) -> (
                  match open_f p with
                  | None -> None
                  | Some p' -> (
                      match agg with
                      | AggBag xs ->
                          Option.map (fun xs' -> CDeclAgg (sp, p', sa, AggBag xs'))
                            (open_opt_list open_f xs)
                      | _ -> Some (CDeclAgg (sp, p', sa, agg))))
              | CDeclBest b ->
                  Option.map (fun p' -> CDeclBest { b with d_pattern = p' }) (open_f b.d_pattern)
              | (CRegionQuery _ | CAggregate _ | CBest _ | CHost _) as c -> Some c)
            f.checks
        in
        match
          (opened_takes, opened_reads, opened_makes, opened_tells, opened_apart, opened_checks)
        with
        | Some otakes, Some oreads, Some omakes, Some otells, Some oapart, Some ochecks -> (
            let init_local_levels =
              List.mapi (fun i l -> (i, l)) f.local_levels
              |> List.filter (fun (i, l) -> i < f.locals && l <> 0)
            in
            let init_name_levels =
              List.fold_left
                (fun acc (j, l) ->
                  if j < f.fresh then set_assoc_level (base_name + j) l acc else acc)
                st.name_levels
                (List.mapi (fun j l -> (j, l)) f.fresh_levels)
            in
            let init_env =
              {
                vbinds = List.map (fun (v, t) -> (VFrame v, t)) st.binds;
                fuel = f.budget;
                theory = st.theory;
                ho_top = f.locals;
                local_levels = init_local_levels;
                var_levels = st.var_levels;
                name_levels = init_name_levels;
                eta_enabled = st.eta_enabled;
                pair_eta_enabled = st.pair_eta_enabled;
                rational_enabled = st.rational_enabled;
                eq_bubbles = st.eq_bubbles;
              }
            in
            (* Told disequations must not already be identical in pre-state *)
            if List.exists (fun (l, r) -> same init_env l r) oapart then Refused RShapes
            else
              (* ---- 2. Fits & Permissions & Born Ledger ---- *)
              let find_occ id = List.find_opt (fun o -> o.id = id) st.occs in
              let take_entries = List.filter_map (fun (p, id) -> Option.map (fun o -> (p, o)) (find_occ id)) otakes in
              let read_entries = List.filter_map (fun (p, id) -> Option.map (fun o -> (p, o)) (find_occ id)) oreads in
              let overlap =
                (not f.allow_read_of_taken)
                && List.exists (fun (_, id) -> List.mem id take_ids) oreads
              in
              let make_conflict =
                List.exists
                  (fun id -> List.mem id st.born || find_occ id <> None)
                  explicit_make_ids
              in
              if
                List.length take_entries <> List.length otakes
                || List.length read_entries <> List.length oreads
                || overlap || make_conflict
              then Refused RFits
              else
                (* Check per-space rights and write tickets (C.11) *)
                let takes_ok = List.for_all (fun (_, o) -> (f.rights o.space).receive) take_entries in
                let reads_ok = List.for_all (fun (_, o) -> (f.rights o.space).peek) read_entries in
                let makes_ok =
                  List.for_all (fun m -> (f.rights m.m_space).send) omakes
                  &&
                  let spaces = List.sort_uniq compare (List.map (fun m -> m.m_space) omakes) in
                  List.for_all
                    (fun sp ->
                      match (f.rights sp).tickets with
                      | None -> true
                      | Some cap ->
                          let cnt = List.length (List.filter (fun m -> m.m_space = sp) omakes) in
                          cnt <= cap)
                    spaces
                in
                if not (takes_ok && reads_ok && makes_ok) then Refused RPermissions
                else
                  (* ---- 3. Open stored schemas at distinct per-port scopes ---- *)
                  let next_local = ref f.locals in
                  let open_port_label o =
                    if o.schema_locals > 0 then (
                      let base = !next_local in
                      next_local := base + o.schema_locals;
                      open_schema ~base o.label)
                    else o.label
                  in
                  let take_pairs = List.map (fun (p, o) -> (p, open_port_label o)) take_entries in
                  let read_pairs = List.map (fun (p, o) -> (p, open_port_label o)) read_entries in
                  let max_schema =
                    List.fold_left (fun acc o -> max acc o.schema_locals) 0 st.occs
                  in
                  init_env.ho_top <- !next_local + max_schema;
                  let all_apart = oapart @ st.apart in
                  (* ---- 4. Solvable & Entails (AfterTells vs BeforeTells) ---- *)
                  let run_guards guard_apart =
                    let rec go idx undet = function
                      | [] -> if undet then NoVerdict else Admitted { next_state = st; made_ids = []; local_values = []; first_name = base_name }
                      | c :: rest -> (
                          match check_entailed st init_env guard_apart !next_local f.rights c with
                          | TriFalse -> Refused (RGuard idx)
                          | TriUnknown -> go (idx + 1) true rest
                          | TriTrue -> go (idx + 1) undet rest)
                    in
                    go 0 false ochecks
                  in
                  let match_ok =
                    List.for_all (fun (p, l) -> unify init_env p l) (take_pairs @ read_pairs)
                  in
                  let phase_result =
                    if not match_ok then Refused RUnsolvable
                    else
                      match f.ask_cut with
                      | AskAfterTells ->
                          let tells_ok =
                            List.for_all (fun (a, b) -> unify init_env a b) otells
                          in
                          if not (tells_ok && separated init_env all_apart) then
                            Refused RUnsolvable
                          else run_guards all_apart
                      | AskBeforeTells ->
                          if not (separated init_env st.apart) then Refused RUnsolvable
                          else (
                            match run_guards st.apart with
                            | Admitted _ ->
                                let tells_ok =
                                  List.for_all (fun (a, b) -> unify init_env a b) otells
                                in
                                if tells_ok && separated init_env all_apart then
                                  Admitted { next_state = st; made_ids = []; local_values = []; first_name = base_name }
                                else Refused RUnsolvable
                            | other -> other)
                  in
                  match phase_result with
                  | (Refused _ | NoVerdict | BudgetExhausted) as v -> v
                  | Admitted _ when not commit ->
                      Admitted { next_state = st; made_ids = []; local_values = []; first_name = base_name }
                  | Admitted _ ->
                      (* ---- 5. Atomic Settlement & Publication ---- *)
                      let promoted = Hashtbl.create 16 in
                      let cyclic_binds = Hashtbl.create 16 in
                      let next_var = ref st.nvars in
                      let new_var_levels = ref st.var_levels in
                      let promote_local i =
                        match Hashtbl.find_opt promoted i with
                        | Some v -> v
                        | None ->
                            let v = !next_var in
                            incr next_var;
                            Hashtbl.add promoted i v;
                            let lvl = env_var_level init_env (VLocal i) in
                            if lvl <> 0 then
                              new_var_levels := set_assoc_level v lvl !new_var_levels;
                            v
                      in
                      let rec settle_rat ~keep_locals act_var act_loc depth t =
                        if depth > 256 then t
                        else
                          match t with
                          | Var v ->
                              if List.mem v act_var then Var v
                              else (
                                match List.assoc_opt (VFrame v) init_env.vbinds with
                                | Some b -> settle_rat ~keep_locals:false (v :: act_var) act_loc (depth + 1) b
                                | None -> Var v)
                          | Local i ->
                              if keep_locals then Local i
                              else (
                                match List.assoc_opt (VLocal i) init_env.vbinds with
                                | None -> Var (promote_local i)
                                | Some b ->
                                    if List.mem i act_loc then Var (promote_local i)
                                    else
                                      let r = settle_rat ~keep_locals:false act_var (i :: act_loc) (depth + 1) b in
                                      match Hashtbl.find_opt promoted i with
                                      | Some v ->
                                          Hashtbl.replace cyclic_binds v r;
                                          Var v
                                      | None -> r)
                          | Lam b -> Lam (settle_rat ~keep_locals act_var act_loc (depth + 1) b)
                          | App (fn, args) ->
                              App (fn, List.map (settle_rat ~keep_locals act_var act_loc (depth + 1)) args)
                          | other -> other
                      in
                      let rec settle ~keep_locals t =
                        if st.rational_enabled then settle_rat ~keep_locals [] [] 0 t
                        else
                        let t = if keep_locals then t else deref init_env t in
                        match t with
                        | Local i ->
                            if keep_locals then Local i
                            else Var (promote_local i)
                        | Var i -> (
                            match List.assoc_opt (VFrame i) init_env.vbinds with
                            | Some t' -> settle ~keep_locals:false t'
                            | None -> Var i)
                        | Lam b -> Lam (settle ~keep_locals b)
                        | App (fn, args) ->
                            let args' = List.map (settle ~keep_locals) args in
                            let res =
                              if fn = "@apply" then
                                match args' with
                                | [ fn' ] -> (
                                    match fn' with
                                    | Var _ | Local _ -> App (fn, args')
                                    | _ -> fn')
                                | Lam _ :: rest when rest <> [] ->
                                    settle ~keep_locals:false (beta_apply (List.hd args') rest)
                                | App ("@apply", xs) :: rest when xs <> [] && rest <> [] ->
                                    beta_apply (List.hd args') rest
                                | _ -> App (fn, args')
                              else if st.pair_eta_enabled && fn = "fst" then
                                match args' with
                                | [ App ("pair", [ a; _ ]) ] -> a
                                | _ -> App (fn, args')
                              else if st.pair_eta_enabled && fn = "snd" then
                                match args' with
                                | [ App ("pair", [ _; b ]) ] -> b
                                | _ -> App (fn, args')
                              else App (fn, args')
                            in
                            st.theory.normalize res
                        | other -> other
                      in
                      let existing_binds =
                        List.init st.nvars (fun v ->
                            match List.assoc_opt (VFrame v) init_env.vbinds with
                            | Some t ->
                                let b =
                                  if st.rational_enabled then settle_rat ~keep_locals:false [ v ] [] 0 t
                                  else settle ~keep_locals:false t
                                in
                                Some (v, b)
                            | None -> None)
                        |> List.filter_map Fun.id
                      in
                      let settled_makes =
                        List.map
                          (fun m ->
                            {
                              m with
                              m_label =
                                settle ~keep_locals:(m.m_schema_locals > 0) m.m_label;
                            })
                          omakes
                      in
                      let rec has_var = function
                        | Var _ -> true
                        | Lam b -> has_var b
                        | App (_, args) -> List.exists has_var args
                        | _ -> false
                      in
                      let rec has_apply = function
                        | App ("@apply", _) -> true
                        | App (_, args) -> List.exists has_apply args
                        | Lam b -> has_apply b
                        | _ -> false
                      in
                      let rec structurally_apart a b =
                        if st.eta_enabled || st.pair_eta_enabled || a = b || has_apply a || has_apply b then false
                        else
                          match (a, b) with
                          | Var _, _ | _, Var _ | Local _, _ | _, Local _ -> false
                          | Lam ba, Lam bb -> structurally_apart ba bb
                          | App (fa, xa), App (fb, xb) ->
                              if fa <> fb || List.length xa <> List.length xb then true
                              else List.exists2 structurally_apart xa xb
                          | _ -> true
                      in
                      let settled_apart =
                        List.filter_map
                          (fun (l, r) ->
                            let l' = settle ~keep_locals:false l
                            and r' = settle ~keep_locals:false r in
                            if st.rational_enabled || st.eq_bubbles <> [] then Some (l', r')
                            else if (has_var l' || has_var r') && not (structurally_apart l' r') then
                              Some (l', r')
                            else None)
                          (st.apart @ oapart)
                      in
                      let local_values =
                        if want_locals then
                          List.init f.locals (fun i -> settle ~keep_locals:false (Local i))
                        else []
                      in
                      let promoted_binds =
                        Hashtbl.fold (fun v r acc -> (v, r) :: acc) cyclic_binds []
                        |> List.sort (fun (a, _) (b, _) -> compare a b)
                      in
                      let new_binds = existing_binds @ promoted_binds in
                      let kept_occs =
                        List.filter (fun o -> not (List.mem o.id take_ids)) st.occs
                      in
                      let next_id_ref = ref st.next_id in
                      let new_occs_rev = ref [] in
                      let made_ids_rev = ref [] in
                      let born_ref = ref st.born in
                      let reserved = List.filter_map (fun m -> m.m_id) settled_makes in
                      List.iter
                        (fun m ->
                          let id =
                            match m.m_id with
                            | Some explicit -> explicit
                            | None ->
                                let rec fresh_auto n =
                                  if List.mem n reserved || List.mem n !born_ref then
                                    fresh_auto (n + 1)
                                  else n
                                in
                                fresh_auto !next_id_ref
                          in
                          if id >= !next_id_ref then next_id_ref := id + 1;
                          born_ref := id :: !born_ref;
                          made_ids_rev := id :: !made_ids_rev;
                          new_occs_rev :=
                            {
                              id;
                              space = m.m_space;
                              label = m.m_label;
                              schema_locals = m.m_schema_locals;
                            }
                            :: !new_occs_rev)
                        settled_makes;
                      let next_state =
                        {
                          theory = st.theory;
                          nvars = !next_var;
                          nnames = st.nnames + f.fresh;
                          next_id = !next_id_ref;
                          born = !born_ref;
                          binds = new_binds;
                          apart = settled_apart;
                          occs = kept_occs @ List.rev !new_occs_rev;
                          rev = st.rev + 1;
                          grade = st.grade *. f.grade_factor;
                          draws = st.draws;
                          eta_enabled = st.eta_enabled;
                          pair_eta_enabled = st.pair_eta_enabled;
                          rational_enabled = st.rational_enabled;
                          eq_bubbles = st.eq_bubbles;
                          var_levels = !new_var_levels;
                          name_levels = init_name_levels;
                        }
                      in
                      Admitted
                        {
                          next_state;
                          made_ids = List.rev !made_ids_rev;
                          local_values;
                          first_name = base_name;
                        })
        | _ -> Refused RShapes
  with Budget_out -> BudgetExhausted

let admits st f = step_decide ~commit:false st f
let fire st f = step_decide ~commit:true st f

let resolve_in_state st t =
  let e =
    {
      vbinds = List.map (fun (v, x) -> (VFrame v, x)) st.binds;
      fuel = None;
      theory = st.theory;
      ho_top = 0;
      local_levels = [];
      var_levels = st.var_levels;
      name_levels = st.name_levels;
      eta_enabled = st.eta_enabled;
      pair_eta_enabled = st.pair_eta_enabled;
      rational_enabled = st.rational_enabled;
      eq_bubbles = st.eq_bubbles;
    }
  in
  if st.rational_enabled then resolve_rational_env e t else resolve_env e t

(* ========================================================================== *)
(* 6. Multi-Step Engine: Rules, Disciplines, Snapshots, Races, Answer Bags    *)
(* ========================================================================== *)

type rule = {
  r_name : string;
  r_locals : int;
  r_fresh : int;
  r_takes : (space_id * term) list;
  r_reads : (space_id * term) list;
  r_makes : (space_id * term * int) list;
  r_tells : (term * term) list;
  r_apart : (term * term) list;
  r_checks : check list;
  r_rate : float;
  r_grade : float;
  r_ask_cut : ask_cut;
}

let simple_rule ?(locals = 0) ?(fresh = 0) ?(takes = []) ?(reads = []) ?(makes = [])
    ?(tells = []) ?(apart = []) ?(checks = []) ?(rate = 1.0) ?(grade = 1.0)
    ?(ask_cut = AskAfterTells) name =
  {
    r_name = name;
    r_locals = locals;
    r_fresh = fresh;
    r_takes = List.map (fun p -> (0, p)) takes;
    r_reads = List.map (fun p -> (0, p)) reads;
    r_makes = List.map (fun l -> (0, l, 0)) makes;
    r_tells = tells;
    r_apart = apart;
    r_checks = checks;
    r_rate = rate;
    r_grade = grade;
    r_ask_cut = ask_cut;
  }

let instantiate_rule r take_ids read_ids =
  {
    default_firing with
    locals = r.r_locals;
    fresh = r.r_fresh;
    takes = List.map2 (fun (_, p) id -> (p, id)) r.r_takes take_ids;
    reads = List.map2 (fun (_, p) id -> (p, id)) r.r_reads read_ids;
    makes =
      List.map
        (fun (sp, l, sl) ->
          { m_label = l; m_id = None; m_space = sp; m_schema_locals = sl })
        r.r_makes;
    tells = r.r_tells;
    apart = r.r_apart;
    checks = r.r_checks;
    ask_cut = r.r_ask_cut;
    grade_factor = r.r_grade;
  }

(* Enumerate all admitted (or structurally solvable when ignore_guards=true) candidate firings *)
let rule_candidate_firings ~ignore_guards st r =
  let occs_in sp = List.filter (fun o -> o.space = sp) st.occs in
  let rec choose_takes used acc = function
    | [] -> [ List.rev acc ]
    | (sp, _) :: rest ->
        List.concat_map
          (fun o ->
            if List.mem o.id used then []
            else choose_takes (o.id :: used) (o.id :: acc) rest)
          (occs_in sp)
  in
  let rec choose_reads taken acc = function
    | [] -> [ List.rev acc ]
    | (sp, _) :: rest ->
        List.concat_map
          (fun o ->
            if List.mem o.id taken then []
            else choose_reads taken (o.id :: acc) rest)
          (occs_in sp)
  in
  let take_tuples = choose_takes [] [] r.r_takes in
  List.concat_map
    (fun tids ->
      let read_tuples = choose_reads tids [] r.r_reads in
      List.filter_map
        (fun rids ->
          let f = instantiate_rule r tids rids in
          let f_try = if ignore_guards then { f with checks = [] } else f in
          match fire st f_try with
          | Admitted res -> Some (r, tids, rids, f, res)
          | _ -> None)
        read_tuples)
    take_tuples

let rule_admitted_firings st r =
  rule_candidate_firings ~ignore_guards:false st r
  |> List.sort (fun (_, t1, r1, _, _) (_, t2, r2, _, _) -> compare (t1, r1) (t2, r2))
  |> List.map (fun (r, _, _, f, res) -> (r, f, res))

let rec shift_term ~keep_locals ~loc_off ~fresh_off = function
  | Local i -> if keep_locals then Local i else Local (i + loc_off)
  | Fresh i -> Fresh (i + fresh_off)
  | Lam b -> Lam (shift_term ~keep_locals ~loc_off ~fresh_off b)
  | App (fn, args) -> App (fn, List.map (shift_term ~keep_locals ~loc_off ~fresh_off) args)
  | other -> other

let shift_check ~loc_off ~fresh_off =
  let sh = shift_term ~keep_locals:false ~loc_off ~fresh_off in
  function
  | CEqual (a, b) -> CEqual (sh a, sh b)
  | CDifferent (a, b) -> CDifferent (sh a, sh b)
  | CLess (a, b) -> CLess (sh a, sh b)
  | CLessEq (a, b) -> CLessEq (sh a, sh b)
  | CAny (sp, p) -> CAny (sp, sh p)
  | CNone (sp, p) -> CNone (sp, sh p)
  | CCount (sp, p, n) -> CCount (sp, sh p, n)
  | CCollect (sp, p, seen) -> CCollect (sp, sh p, seen)
  | other -> other

let rec inst_settled_term ~keep_locals ~locals ~base_name = function
  | Local i -> if keep_locals then Local i else List.nth locals i
  | Fresh i -> Name (base_name + i)
  | Lam b -> Lam (inst_settled_term ~keep_locals ~locals ~base_name b)
  | App (fn, args) ->
      App (fn, List.map (inst_settled_term ~keep_locals ~locals ~base_name) args)
  | other -> other

(* Composite joint firing on entry snapshot st (Lean JointFirings.Bag.Admits / AdmitsSnapshot).
   Snapshot reads of taken occurrences stay in reads so their matching equations run before
   either ask cut, never inside authored tells. *)
let try_bag_firing_verdict ~allow_read_of_taken ~commit ?budget st chosen =
  if chosen = [] then Refused RShapes
  else
    let tot_locals = List.fold_left (fun acc (_, r, _, _) -> acc + r.r_locals) 0 chosen in
    let tot_fresh = List.fold_left (fun acc (_, r, _, _) -> acc + r.r_fresh) 0 chosen in
    let all_before = List.for_all (fun (_, r, _, _) -> r.r_ask_cut = AskBeforeTells) chosen in
    let grade = List.fold_left (fun acc (_, r, _, _) -> acc *. r.r_grade) 1.0 chosen in
    let seen_takes = ref [] in
    let takes_rev = ref [] in
    let fit_ok = ref true in
    let loc_off = ref 0 in
    let fresh_off = ref 0 in
    List.iter
      (fun (_, r, tids, _) ->
        if !fit_ok then (
          List.iter2
            (fun (_, pat) id ->
              if List.mem id !seen_takes then fit_ok := false
              else (
                seen_takes := id :: !seen_takes;
                takes_rev :=
                  (shift_term ~keep_locals:false ~loc_off:!loc_off ~fresh_off:!fresh_off pat, id)
                  :: !takes_rev))
            r.r_takes tids;
          loc_off := !loc_off + r.r_locals;
          fresh_off := !fresh_off + r.r_fresh))
      chosen;
    if not !fit_ok then Refused RFits
    else
      let reads_rev = ref [] in
      let makes_rev = ref [] in
      let tells_rev = ref [] in
      let apart_rev = ref [] in
      let checks_rev = ref [] in
      loc_off := 0;
      fresh_off := 0;
      List.iter
        (fun (_, r, _, rids) ->
          if !fit_ok then (
            let lo = !loc_off and fo = !fresh_off in
            let sh = shift_term ~keep_locals:false ~loc_off:lo ~fresh_off:fo in
            List.iter2
              (fun (_, pat) id ->
                let spat = sh pat in
                if List.mem id !seen_takes && not allow_read_of_taken then fit_ok := false
                else reads_rev := (spat, id) :: !reads_rev)
              r.r_reads rids;
            List.iter
              (fun (sp, l, sl) ->
                makes_rev :=
                  {
                    m_label = shift_term ~keep_locals:(sl > 0) ~loc_off:lo ~fresh_off:fo l;
                    m_id = None;
                    m_space = sp;
                    m_schema_locals = sl;
                  }
                  :: !makes_rev)
              r.r_makes;
            List.iter (fun (a, b) -> tells_rev := (sh a, sh b) :: !tells_rev) r.r_tells;
            List.iter (fun (a, b) -> apart_rev := (sh a, sh b) :: !apart_rev) r.r_apart;
            List.iter
              (fun c -> checks_rev := shift_check ~loc_off:lo ~fresh_off:fo c :: !checks_rev)
              r.r_checks;
            loc_off := lo + r.r_locals;
            fresh_off := fo + r.r_fresh))
        chosen;
      if not !fit_ok then Refused RFits
      else
        let f =
          {
            default_firing with
            locals = tot_locals;
            fresh = tot_fresh;
            takes = List.rev !takes_rev;
            reads = List.rev !reads_rev;
            makes = List.rev !makes_rev;
            tells = List.rev !tells_rev;
            apart = List.rev !apart_rev;
            checks = List.rev !checks_rev;
            ask_cut = (if all_before then AskBeforeTells else AskAfterTells);
            budget;
            grade_factor = grade;
            allow_read_of_taken;
          }
        in
        if commit then fire st f else admits st f

let try_bag_firing ~allow_read_of_taken ~commit st chosen =
  match try_bag_firing_verdict ~allow_read_of_taken ~commit st chosen with
  | Admitted res -> Some res.next_state
  | _ -> None

let joint_ports_fit ~allow_read_of_taken (_, _, tids_a, rids_a) (_, _, tids_b, rids_b) =
  not (List.exists (fun id -> List.mem id tids_b ||
                     (not allow_read_of_taken && List.mem id rids_b)) tids_a)
  && (allow_read_of_taken || not (List.exists (fun id -> List.mem id rids_a) tids_b))

(* Exact paper/Lean pairwise compatibility (AnnotatedRuns.Compatible) *)
let compatible_pair st ((_, ra, tids_a, rids_a) as ma) ((_, rb, tids_b, rids_b) as mb) =
  if not (joint_ports_fit ~allow_read_of_taken:false ma mb) then false
  else
    let lo = ra.r_locals and fo = ra.r_fresh in
    let sh_b = shift_term ~keep_locals:false ~loc_off:lo ~fresh_off:fo in
    let f_cut =
      {
        default_firing with
        locals = ra.r_locals + rb.r_locals;
        fresh = ra.r_fresh + rb.r_fresh;
        reads =
          List.map2 (fun (_, p) id -> (p, id)) ra.r_takes tids_a
          @ List.map2 (fun (_, p) id -> (p, id)) ra.r_reads rids_a
          @ List.map2 (fun (_, p) id -> (sh_b p, id)) rb.r_takes tids_b
          @ List.map2 (fun (_, p) id -> (sh_b p, id)) rb.r_reads rids_b;
        tells = ra.r_tells @ List.map (fun (a, b) -> (sh_b a, sh_b b)) rb.r_tells;
        apart = ra.r_apart @ List.map (fun (a, b) -> (sh_b a, sh_b b)) rb.r_apart;
      }
    in
    match step_decide ~commit:true ~want_locals:true st f_cut with
    | Admitted r_cut ->
        let pair_st = r_cut.next_state in
        let rec split_at n xs =
          if n <= 0 then ([], xs)
          else match xs with [] -> ([], []) | x :: tl -> let l, r = split_at (n - 1) tl in (x :: l, r)
        in
        let loc_a, loc_b = split_at ra.r_locals r_cut.local_values in
        let name_a = r_cut.first_name and name_b = r_cut.first_name + ra.r_fresh in
        let need_cb = ref false in
        let admitted_ok = function Admitted _ -> true | _ -> false in
        let guard_ignores_term pat write_lbl write_sl =
          let f_diff =
            { default_firing with locals = write_sl; checks = [ CDifferent (pat, write_lbl) ] }
          in
          admitted_ok (admits pair_st f_diff)
        in
        let checks_ignore ra' la na rb' tb lb nb =
          List.for_all
            (function
              | CNone (sp, p) | CCount (sp, p, _) | CAny (sp, p) | CCollect (sp, p, _) ->
                  let pat = inst_settled_term ~keep_locals:false ~locals:la ~base_name:na p in
                  let takes_ok =
                    List.for_all
                      (fun id ->
                        match List.find_opt (fun o -> o.id = id) st.occs with
                        | None -> false
                        | Some o ->
                            if o.space <> sp then true
                            else guard_ignores_term pat o.label o.schema_locals)
                      tb
                  in
                  let makes_ok =
                    List.for_all
                      (fun (msp, mlbl, msl) ->
                        if msp <> sp then true
                        else
                          let lbl =
                            inst_settled_term ~keep_locals:(msl > 0) ~locals:lb ~base_name:nb mlbl
                          in
                          guard_ignores_term pat lbl msl)
                      rb'.r_makes
                  in
                  takes_ok && makes_ok
              | CDeclQuery _ | CDeclAgg _ | CDeclBest _
              | CRegionQuery _ | CAggregate _ | CBest _ | CHost _ ->
                  need_cb := true;
                  true
              | CEqual _ | CDifferent _ | CLess _ | CLessEq _ -> true)
            ra'.r_checks
        in
        let ok =
          checks_ignore ra loc_a name_a rb tids_b loc_b name_b
          && checks_ignore rb loc_b name_b ra tids_a loc_a name_a
        in
        if ok && !need_cb then
          let fa = instantiate_rule ra tids_a rids_a and fb = instantiate_rule rb tids_b rids_b in
          match (fire st fa, fire st fb) with
          | Admitted sa, Admitted sb ->
              admitted_ok (admits sa.next_state fb) && admitted_ok (admits sb.next_state fa)
          | _ -> false
        else ok
    | _ -> false

(* Step disciplines (ONE, ROUND, SYNCHRONOUS, BAG, EVERY, MAXIMAL, UNIQUE) & MULTISET/SET *)
type step_discipline =
  | StepOne
  | StepRound
  | StepSynchronous
  | StepBag
  | StepEvery
  | StepMaximal
  | StepUnique

type store_mode = StoreMultiset | StoreSet

let dedup_set_state st =
  let seen = ref [] in
  let keep =
    List.filter
      (fun o ->
        let lbl = if o.schema_locals > 0 then o.label else resolve_in_state st o.label in
        let k = (o.space, o.schema_locals, lbl) in
        if List.mem k !seen then false
        else (
          seen := k :: !seen;
          true))
      st.occs
  in
  { st with occs = keep }

let enumerate_program_matches ~ignore_guards st rules =
  List.mapi
    (fun idx r ->
      rule_candidate_firings ~ignore_guards st r
      |> List.map (fun (r, tids, rids, _, _) -> (idx, r, tids, rids)))
    rules
  |> List.concat
  |> List.sort (fun (i1, _, t1, r1) (i2, _, t2, r2) -> compare (i1, t1, r1) (i2, t2, r2))

let step_maximal_or_sync ~allow_read_of_taken st rules =
  let all_struct = Array.of_list (enumerate_program_matches ~ignore_guards:true st rules) in
  let n = Array.length all_struct in
  if n = 0 then None
  else
    let indiv =
      Array.init n (fun i ->
          try_bag_firing ~allow_read_of_taken:false ~commit:false st [ all_struct.(i) ] <> None)
    in
    let in_wave = Array.make n false in
    let wave = ref [] in
    (* Phase 1: greedily add individually admitted matches *)
    for i = 0 to n - 1 do
      if indiv.(i) then
        let cand = !wave @ [ all_struct.(i) ] in
        if try_bag_firing ~allow_read_of_taken ~commit:false st cand <> None then (
          in_wave.(i) <- true;
          wave := cand)
    done;
    (* Grow the seed with cheap single-member additions. *)
    if !wave <> [] then (
      let changed = ref true in
      while !changed do
        changed := false;
        for i = 0 to n - 1 do
          if not in_wave.(i) then
            let cand = !wave @ [ all_struct.(i) ] in
            if try_bag_firing ~allow_read_of_taken ~commit:false st cand <> None then (
              in_wave.(i) <- true;
              wave := cand;
              changed := true)
        done
      done);
    let remaining = ref [] in
    for i = n - 1 downto 0 do
      if not in_wave.(i) then remaining := all_struct.(i) :: !remaining
    done;
    (* Try inclusion first, skipping port conflicts that no extension can repair. *)
    let rec search reverse_wave = function
      | [] ->
          let chosen = List.rev reverse_wave in
          if try_bag_firing ~allow_read_of_taken ~commit:false st chosen <> None
          then Some chosen else None
      | candidate :: tail ->
          if List.for_all
               (fun member -> joint_ports_fit ~allow_read_of_taken member candidate)
               reverse_wave then
            match search (candidate :: reverse_wave) tail with
            | Some _ as found -> found
            | None -> search reverse_wave tail
          else search reverse_wave tail
    in
    match search (List.rev !wave) !remaining with
    | None -> None
    | Some chosen -> try_bag_firing ~allow_read_of_taken ~commit:true st chosen

(* All-incomparable-maximal-groups enumeration (include-first + reachable-set subsumption).
   Mirrors Lean JointSearch.allMaximalBudgeted and C tc_enumerate_maximal 1-to-1. *)
let enumerate_maximal ~allow_read_of_taken ~store_mode ?budget ?max_evals st rules =
  let finalize s = match store_mode with StoreSet -> dedup_set_state s | StoreMultiset -> s in
  let all_struct = Array.of_list (enumerate_program_matches ~ignore_guards:true st rules) in
  let n = Array.length all_struct in
  if n = 0 then ([], true)
  else
    let evals = ref 0 in
    let finished = ref true in
    let found_rev = ref [] in
    let subset_of xs ys = List.for_all (fun x -> List.mem x ys) xs in
    let subsumed reach = List.exists (fun m -> subset_of reach m) !found_rev in
    let fits_all chosen_idx cand =
      List.for_all
        (fun i -> joint_ports_fit ~allow_read_of_taken all_struct.(i) cand)
        chosen_idx
    in
    let rec dfs pos chosen_rev =
      if not !finished then ()
      else
        let chosen = List.rev chosen_rev in
        let reach_rev = ref chosen_rev in
        for i = pos to n - 1 do
          if fits_all chosen all_struct.(i) then reach_rev := i :: !reach_rev
        done;
        if subsumed !reach_rev then ()
        else if pos = n then (
          if chosen <> [] then (
            match max_evals with
            | Some cap when !evals >= cap -> finished := false
            | _ -> (
                incr evals;
                let chosen_ms = List.map (fun i -> all_struct.(i)) chosen in
                match
                  try_bag_firing_verdict ~allow_read_of_taken ~commit:false ?budget st chosen_ms
                with
                | BudgetExhausted -> finished := false
                | Admitted _ -> found_rev := chosen :: !found_rev
                | _ -> ())))
        else (
          if fits_all chosen all_struct.(pos) then dfs (pos + 1) (pos :: chosen_rev);
          if !finished then dfs (pos + 1) chosen_rev)
    in
    dfs 0 [];
    let states =
      List.filter_map
        (fun grp ->
          let chosen_ms = List.map (fun i -> all_struct.(i)) grp in
          match try_bag_firing_verdict ~allow_read_of_taken ~commit:true ?budget st chosen_ms with
          | Admitted res -> Some (finalize res.next_state)
          | BudgetExhausted ->
              finished := false;
              None
          | _ -> None)
        (List.rev !found_rev)
    in
    (states, !finished)

let step_program ~disc ~store_mode st rules =
  let finalize s = match store_mode with StoreSet -> dedup_set_state s | StoreMultiset -> s in
  let res_opt =
    match disc with
    | StepMaximal -> step_maximal_or_sync ~allow_read_of_taken:false st rules
    | StepSynchronous -> step_maximal_or_sync ~allow_read_of_taken:true st rules
    | _ -> (
        let all = enumerate_program_matches ~ignore_guards:false st rules in
        match (disc, all) with
        | _, [] -> None
        | StepOne, m0 :: _ -> try_bag_firing ~allow_read_of_taken:false ~commit:true st [ m0 ]
        | StepUnique, [ m0 ] -> try_bag_firing ~allow_read_of_taken:false ~commit:true st [ m0 ]
        | StepUnique, _ -> None
        | StepRound, _ ->
            let wave =
              List.fold_left
                (fun acc cand ->
                  if
                    List.for_all (fun w -> compatible_pair st w cand) acc
                    && try_bag_firing ~allow_read_of_taken:false ~commit:false st (acc @ [ cand ])
                       <> None
                  then acc @ [ cand ]
                  else acc)
                [] all
            in
            try_bag_firing ~allow_read_of_taken:false ~commit:true st wave
        | StepBag, _ ->
            let wave =
              List.fold_left
                (fun acc cand ->
                  if try_bag_firing ~allow_read_of_taken:false ~commit:false st (acc @ [ cand ]) <> None
                  then acc @ [ cand ]
                  else acc)
                [] all
            in
            try_bag_firing ~allow_read_of_taken:false ~commit:true st wave
        | StepEvery, _ ->
            let rec try_rules = function
              | [] -> None
              | (ridx, _, _, _) :: _ as rest -> (
                  let group, after = List.partition (fun (i, _, _, _) -> i = ridx) rest in
                  match try_bag_firing ~allow_read_of_taken:false ~commit:true st group with
                  | Some next_st -> Some next_st
                  | None -> try_rules after)
            in
            try_rules all
        | StepMaximal, _ | StepSynchronous, _ -> None)
  in
  Option.map finalize res_opt

(* Stochastic race probabilities: lambda_f / sum_g lambda_g (C.4 / E6) *)
let race_probabilities st rules =
  let all = List.concat_map (rule_admitted_firings st) rules in
  let total = List.fold_left (fun acc (r, _, _) -> acc +. r.r_rate) 0.0 all in
  if total <= 0.0 then []
  else List.map (fun (r, f, res) -> (r.r_name, r.r_rate /. total, f, res)) all

(* Pairwise & joint round executability (C.6 / E3 Hollow Cube) *)
let rec run_sequence st = function
  | [] -> Some st
  | f :: rest -> (
      match fire st f with
      | Admitted res -> run_sequence res.next_state rest
      | _ -> None)

let pairwise_consistent st f1 f2 =
  run_sequence st [ f1; f2 ] <> None && run_sequence st [ f2; f1 ] <> None

let all_permutations_run st fs =
  let rec perms = function
    | [] -> [ [] ]
    | xs ->
        List.concat_map
          (fun x ->
            let rest = List.filter (fun y -> y != x) xs in
            List.map (fun p -> x :: p) (perms rest))
          xs
  in
  List.for_all (fun p -> run_sequence st p <> None) (perms fs)

(* Explicit random-source draws: shared source vs independent sources (S12) *)
let draw_from_source st source_id sample_val =
  match List.assoc_opt source_id st.draws with
  | Some v -> (st, v)
  | None -> ({ st with draws = (source_id, sample_val) :: st.draws }, sample_val)

(* Multi-world constrained answer bags & reflection (E8, E10) *)
type constrained_answer = {
  ans_term : term;
  ans_state : state;
}

let reflect_answer_into_caller (caller_state : state) caller_var (ans : constrained_answer) =
  (* Conjoin caller's knowledge (binds + apart) with answer's knowledge *)
  let combined_apart = caller_state.apart @ ans.ans_state.apart in
  let e =
    {
      vbinds = List.map (fun (v, t) -> (VFrame v, t)) caller_state.binds;
      fuel = None;
      theory = caller_state.theory;
      ho_top = 0;
      local_levels = [];
      var_levels = caller_state.var_levels;
      name_levels = caller_state.name_levels;
      eta_enabled = caller_state.eta_enabled;
      pair_eta_enabled = caller_state.pair_eta_enabled;
      rational_enabled = caller_state.rational_enabled;
      eq_bubbles = caller_state.eq_bubbles;
    }
  in
  let ok =
    List.for_all
      (fun (v, t) -> unify e (Var v) t)
      ans.ans_state.binds
    && unify e (Var caller_var) (resolve_in_state ans.ans_state (Var caller_var))
    && separated e combined_apart
  in
  ok

(* ========================================================================== *)
(* 7. Worked Showcases E1-E10 + S11 (Worker) + S12 (Names/Spaces/Draws)       *)
(* ========================================================================== *)

let assert_true msg cond =
  if not cond then failwith ("OCaml spec assertion failed: " ^ msg)

let is_admitted = function Admitted _ -> true | _ -> false
let is_refused = function Refused _ -> true | _ -> false

let add_ground st ?(space = 0) ?(schema_locals = 0) label =
  let f =
    {
      default_firing with
      makes = [ { m_label = label; m_id = None; m_space = space; m_schema_locals = schema_locals } ];
    }
  in
  match fire st f with
  | Admitted r -> (r.next_state, List.hd r.made_ids)
  | _ -> failwith "add_ground failed"

let run_showcases ~verbose =
  let log fmt = Printf.ksprintf (fun s -> if verbose then print_endline s) fmt in
  let passed = ref 0 in
  let check_case name fn =
    fn ();
    incr passed;
    log "  [PASS] %s" name
  in

  (* E1: Open Unification *)
  check_case "E1  Open unification (shared conflict vs fresh second read)" (fun () ->
      let s0 = empty_state () in
      let s0, o0 = add_ground s0 (App ("p", [ Code 1L ])) in
      let s0, o1 = add_ground s0 (App ("p", [ Code 2L ])) in
      (* Introduce frame variable ?0 via an unbound local *)
      let f_intro = { default_firing with locals = 1; makes = [ { m_label = App ("hold", [ Local 0 ]); m_id = None; m_space = 0; m_schema_locals = 0 } ] } in
      let s1 = match fire s0 f_intro with Admitted r -> r.next_state | _ -> assert false in
      let read_v0 o = { default_firing with reads = [ (App ("p", [ Var 0 ]), o) ] } in
      let s2 = match fire s1 (read_v0 o0) with Admitted r -> r.next_state | _ -> assert false in
      assert_true "shared second read refused" (is_refused (fire s2 (read_v0 o1)));
      let read_fresh = { default_firing with locals = 1; reads = [ (App ("p", [ Local 0 ]), o1) ] } in
      assert_true "fresh second read admitted" (is_admitted (fire s2 read_fresh));
      let tell1 = { default_firing with tells = [ (Var 0, Code 1L) ] } in
      let tell2 = { default_firing with tells = [ (Var 0, Code 2L) ] } in
      let s1a = match fire s1 tell1 with Admitted r -> r.next_state | _ -> assert false in
      assert_true "conflicting tells refused" (is_refused (fire s1a tell2)));

  (* E2: Absence (none) under Open Knowledge *)
  check_case "E2  Predicate query (none) under open knowledge" (fun () ->
      let s0 = empty_state () in
      let s0, _ = add_ground s0 (App ("cancel", [ Code 0L ])) in
      let s0, req1 = add_ground s0 (App ("req1", [])) in
      let s0, req2 = add_ground s0 (App ("req2", [])) in
      let s0 =
        match
          fire s0
            { default_firing with locals = 1; makes = [ { m_label = App ("u", [ Local 0 ]); m_id = None; m_space = 0; m_schema_locals = 0 } ] }
        with
        | Admitted r -> r.next_state
        | _ -> assert false
      in
      let ask =
        {
          default_firing with
          takes = [ (App ("req1", []), req1) ];
          checks = [ CNone (0, App ("cancel", [ Var 0 ])) ];
          makes = [ { m_label = App ("r3", []); m_id = None; m_space = 0; m_schema_locals = 0 } ];
        }
      in
      let bind_u v =
        { default_firing with takes = [ (App ("req2", []), req2) ]; tells = [ (Var 0, Code v) ] }
      in
      assert_true "ask refused while ?0 unknown" (is_refused (admits s0 ask));
      let s_u1 = match fire s0 (bind_u 1L) with Admitted r -> r.next_state | _ -> assert false in
      assert_true "bind 1; ask admitted" (is_admitted (admits s_u1 ask));
      let s_u0 = match fire s0 (bind_u 0L) with Admitted r -> r.next_state | _ -> assert false in
      assert_true "bind 0; ask refused" (is_refused (admits s_u0 ask));
      let s_u1_c1, _ = add_ground s_u1 (App ("cancel", [ Code 1L ])) in
      assert_true "relevant cancel(1) refuses ask" (is_refused (admits s_u1_c1 ask));
      let s_u1_c2, _ = add_ground s_u1 (App ("cancel", [ Code 2L ])) in
      assert_true "unrelated cancel(2) keeps ask admitted" (is_admitted (admits s_u1_c2 ask)));

  (* E3: Tell feeds guard (asymmetry) & Hollow Cube *)
  check_case "E3  Tell-before-guard asymmetry & Hollow Cube (no 3-cell)" (fun () ->
      let s0 = empty_state () in
      let s0 =
        match
          fire s0
            { default_firing with locals = 2; makes = [ { m_label = App ("vars", [ Local 0; Local 1 ]); m_id = None; m_space = 0; m_schema_locals = 0 } ] }
        with
        | Admitted r -> r.next_state
        | _ -> assert false
      in
      let teller = { default_firing with tells = [ (Var 0, Code 1L) ] } in
      let asker = { default_firing with checks = [ CEqual (Var 0, Code 1L) ] } in
      assert_true "teller; asker runs" (run_sequence s0 [ teller; asker ] <> None);
      assert_true "asker; teller refused" (run_sequence s0 [ asker; teller ] = None);
      (* Hollow cube: X=Y, X=1, Y=2 *)
      let f_xy = { default_firing with tells = [ (Var 0, Var 1) ] } in
      let f_x1 = { default_firing with tells = [ (Var 0, Code 1L) ] } in
      let f_y2 = { default_firing with tells = [ (Var 1, Code 2L) ] } in
      assert_true "2-cell (X=Y, X=1)" (pairwise_consistent s0 f_xy f_x1);
      assert_true "2-cell (X=Y, Y=2)" (pairwise_consistent s0 f_xy f_y2);
      assert_true "2-cell (X=1, Y=2)" (pairwise_consistent s0 f_x1 f_y2);
      assert_true "no 3-cell (hollow cube)" (not (all_permutations_run s0 [ f_xy; f_x1; f_y2 ])));

  (* E4: Linear Resources & Occurrence Identities *)
  check_case "E4  Linear resources & distinct occurrence identities" (fun () ->
      let s0 = empty_state () in
      let c = App ("c", []) in
      let s0, o0 = add_ground s0 c in
      let s0, o1 = add_ground s0 c in
      assert_true "take [o0,o1] admitted"
        (is_admitted (admits s0 { default_firing with takes = [ (c, o0); (c, o1) ] }));
      assert_true "take [o0,o0] refused"
        (is_refused (admits s0 { default_firing with takes = [ (c, o0); (c, o0) ] }));
      assert_true "aliased read [o0,o0] admitted"
        (is_admitted (admits s0 { default_firing with reads = [ (c, o0); (c, o0) ] }));
      assert_true "read then take runs"
        (run_sequence s0 [ { default_firing with reads = [ (c, o0) ] }; { default_firing with takes = [ (c, o0) ] } ] <> None);
      assert_true "take then read refused"
        (run_sequence s0 [ { default_firing with takes = [ (c, o0) ] }; { default_firing with reads = [ (c, o0) ] } ] = None));

  (* E5: Unmatched call returns itself (HE rule via none-query) *)
  check_case "E5  Unmatched call returns itself via none-guard (HE semantics)" (fun () ->
      let s0 = empty_state () in
      let s0, _ = add_ground s0 (App ("eq", [ App ("g", [ App ("a", []) ]); App ("b", []) ])) in
      let s0, call_g = add_ground s0 (App ("eval", [ App ("g", [ App ("c", []) ]) ])) in
      let fallback =
        {
          default_firing with
          locals = 2;
          takes = [ (App ("eval", [ Local 0 ]), call_g) ];
          checks = [ CNone (0, App ("eq", [ Local 0; Local 1 ])) ];
          makes = [ { m_label = App ("val", [ Local 0 ]); m_id = None; m_space = 0; m_schema_locals = 0 } ];
        }
      in
      let s1 = match fire s0 fallback with Admitted r -> r.next_state | _ -> assert false in
      assert_true "unmatched (g c) becomes (val (g c))"
        (List.exists (fun o -> o.label = App ("val", [ App ("g", [ App ("c", []) ]) ])) s1.occs));

  (* E6: Inhibition forces a stochastic race *)
  check_case "E6  Inhibition forces a stochastic race (Contention)" (fun () ->
      let s0 = empty_state () in
      let s0, _ = add_ground s0 (App ("a", [])) in
      let racer = simple_rule ~takes:[ App ("a", []) ] ~makes:[ App ("out", []) ] ~rate:2.0 "racer" in
      let vetoed =
        simple_rule ~takes:[ App ("a", []) ] ~checks:[ CNone (0, App ("p", [])) ]
          ~makes:[ App ("out", []) ] ~rate:3.0 "vetoed"
      in
      let probs0 = race_probabilities s0 [ racer; vetoed ] in
      let pr_racer0 = List.find_map (fun (n, p, _, _) -> if n = "racer" then Some p else None) probs0 in
      assert_true "initial Pr(racer) = 2/5" (pr_racer0 = Some 0.4);
      let s1, _ = add_ground s0 (App ("p", [])) in
      let probs1 = race_probabilities s1 [ racer; vetoed ] in
      let pr_racer1 = List.find_map (fun (n, p, _, _) -> if n = "racer" then Some p else None) probs1 in
      assert_true "after p arrives Pr(racer) = 1.0" (pr_racer1 = Some 1.0));

  (* E7: Take race vs Read race (fairness vs reachability) *)
  check_case "E7  Take race consumes goal vs read race preserves goal" (fun () ->
      let s0 = empty_state () in
      let s0, g = add_ground s0 (App ("goal", [])) in
      let take_dead = { default_firing with takes = [ (App ("goal", []), g) ]; makes = [ { m_label = App ("dead", []); m_id = None; m_space = 0; m_schema_locals = 0 } ] } in
      let take_proof = { default_firing with takes = [ (App ("goal", []), g) ]; makes = [ { m_label = App ("proof", []); m_id = None; m_space = 0; m_schema_locals = 0 } ] } in
      let s_dead = match fire s0 take_dead with Admitted r -> r.next_state | _ -> assert false in
      assert_true "after take_dead, proof unreachable" (is_refused (admits s_dead take_proof));
      let read_dead = { default_firing with reads = [ (App ("goal", []), g) ]; makes = [ { m_label = App ("dead", []); m_id = None; m_space = 0; m_schema_locals = 0 } ] } in
      let s_rdead = match fire s0 read_dead with Admitted r -> r.next_state | _ -> assert false in
      assert_true "after read_dead, proof still enabled" (is_admitted (admits s_rdead take_proof)));

  (* E8: Hosted second-order Miller pattern under a binder *)
  check_case "E8  Second-order Miller pattern under binder (beta via Transform)" (fun () ->
      let s0 = empty_state () in
      (* Stored schema: (= (app (lam x. ($F x)) $a) ($F $a)) *)
      let beta_schema =
        App
          ( "eq",
            [
              App ("app", [ Lam (App ("@apply", [ Local 0; BVar 0 ])); Local 1 ]);
              App ("@apply", [ Local 0; Local 1 ]);
            ] )
      in
      let s0, eq_occ = add_ground s0 ~schema_locals:2 beta_schema in
      (* Choice 1: (app (lam x. (s x)) zero) -> (s zero) *)
      let c1 = App ("app", [ Lam (App ("s", [ BVar 0 ])); App ("zero", []) ]) in
      let c2 = App ("app", [ Lam (App ("pair", [ BVar 0; BVar 0 ])); App ("one", []) ]) in
      let s0, o1 = add_ground s0 (App ("call", [ c1 ])) in
      let s0, o2 = add_ground s0 (App ("call", [ c2 ])) in
      let fire_beta call_occ =
        {
          default_firing with
          locals = 2;
          reads = [ (App ("eq", [ Local 0; Local 1 ]), eq_occ) ];
          takes = [ (App ("call", [ Local 0 ]), call_occ) ];
          makes = [ { m_label = App ("ans", [ Local 1 ]); m_id = None; m_space = 0; m_schema_locals = 0 } ];
        }
      in
      let s1 = match fire s0 (fire_beta o1) with Admitted r -> r.next_state | _ -> assert false in
      let s2 = match fire s1 (fire_beta o2) with Admitted r -> r.next_state | _ -> assert false in
      assert_true "beta 1 => (ans (s zero))"
        (List.exists (fun o -> o.label = App ("ans", [ App ("s", [ App ("zero", []) ]) ])) s2.occs);
      assert_true "beta 2 => (ans (pair one one))"
        (List.exists (fun o -> o.label = App ("ans", [ App ("pair", [ App ("one", []); App ("one", []) ]) ])) s2.occs);
      (* Normal form refused *)
      let s3, onf = add_ground s2 (App ("call", [ App ("pair", [ App ("one", []); App ("one", []) ]) ])) in
      assert_true "normal form refused by beta schema" (is_refused (admits s3 (fire_beta onf)));
      (* Negative Miller scope-escape control: lam x. lam y. ($F x) MUST NOT unify with lam x. lam y. y *)
      let escape_pat = Lam (Lam (App ("@apply", [ Local 0; BVar 1 ]))) in
      let escape_tgt = Lam (Lam (BVar 0)) in
      assert_true "Miller scope escape refused"
        (is_refused (admits s0 { default_firing with locals = 1; tells = [ (escape_pat, escape_tgt) ] })));

  (* E9: Rho-calculus with semantic channel equivalence quote(drop(quote(0))) == quote(0) *)
  check_case "E9  Reflective rho-calculus (semantic channel quotient & comm)" (fun () ->
      let rec rho_norm = function
        | App ("quote", [ App ("drop", [ App ("quote", [ p ]) ]) ]) -> rho_norm (App ("quote", [ p ]))
        | App ("drop", [ App ("quote", [ p ]) ]) -> rho_norm p
        | App (f, args) -> App (f, List.map rho_norm args)
        | Lam b -> Lam (rho_norm b)
        | t -> t
      in
      let s0 = empty_state ~theory:{ normalize = rho_norm } () in
      let zero = App ("zero", []) in
      let ch_canon = App ("quote", [ zero ]) in
      let ch_equiv = App ("quote", [ App ("drop", [ App ("quote", [ zero ]) ]) ]) in
      (* for(y <- @( * @0 )){*y} | @0!(@0!(0)) *)
      let recv = App ("for", [ ch_equiv; Lam (App ("drop", [ BVar 0 ])) ]) in
      let payload = App ("send", [ ch_canon; zero ]) in
      let send_p = App ("send", [ ch_canon; payload ]) in
      let s0, o_recv = add_ground s0 recv in
      let s0, o_send = add_ground s0 send_p in
      let comm =
        {
          default_firing with
          locals = 3;
          takes =
            [
              (App ("for", [ Local 0; Local 1 ]), o_recv);
              (App ("send", [ Local 0; Local 2 ]), o_send);
            ];
          makes =
            [
              {
                m_label = App ("@apply", [ Local 1; App ("quote", [ Local 2 ]) ]);
                m_id = None;
                m_space = 0;
                m_schema_locals = 0;
              };
            ];
        }
      in
      let s1 = match fire s0 comm with Admitted r -> r.next_state | _ -> assert false in
      assert_true "semantic comm produces @0!(0) directly"
        (List.exists (fun o -> o.label = payload) s1.occs));

  (* E10: Multiplicity & Constrained Answer Bag Reflection *)
  check_case "E10 Multiplicity (4 answers) & constrained bag reflection (0 answers)" (fun () ->
      let s0 = empty_state () in
      (* Frame variable ?0 is caller's x *)
      let s0 =
        match
          fire s0
            { default_firing with locals = 1; makes = [ { m_label = App ("query", [ Local 0 ]); m_id = None; m_space = 0; m_schema_locals = 0 } ] }
        with
        | Admitted r -> r.next_state
        | _ -> assert false
      in
      (* Two authored copies of clause q(x) <- edge(x,y) => y, and two copies of edge(a,b) *)
      let clause_t = App ("clause", [ Local 0; Local 1 ]) in
      let s0, _ = add_ground s0 ~schema_locals:2 clause_t in
      let s0, _ = add_ground s0 ~schema_locals:2 clause_t in
      let s0, _ = add_ground s0 (App ("edge", [ App ("a", []); App ("b", []) ])) in
      let s0, _ = add_ground s0 (App ("edge", [ App ("a", []); App ("b", []) ])) in
      let q_rule =
        simple_rule ~locals:1
          ~reads:[ App ("clause", [ Var 0; Local 0 ]); App ("edge", [ Var 0; Local 0 ]) ]
          ~makes:[ App ("ans", [ Local 0 ]) ]
          "q_step"
      in
      let matches = rule_admitted_firings s0 q_rule in
      assert_true "2 clauses x 2 edges = 4 answers" (List.length matches = 4);
      let bag =
        List.map
          (fun (_, _, res) -> { ans_term = App ("b", []); ans_state = res.next_state })
          matches
      in
      (* Caller now constrains ?0 = ?1 and ?1 != a *)
      let caller =
        match
          fire s0
            {
              default_firing with
              locals = 1;
              tells = [ (Var 0, Local 0) ];
              apart = [ (Local 0, App ("a", [])) ];
            }
        with
        | Admitted r -> r.next_state
        | _ -> assert false
      in
      let surviving = List.filter (reflect_answer_into_caller caller 0) bag in
      assert_true "reflecting bag into caller with x=z!=a gives 0 answers" (surviving = []));

  (* S11: Worker Example — All 5 Rows of Snapshot Advice / Eligibility / Maximality / Ranking *)
  check_case "S11 Worker snapshot contracts (5 rows: advice, eligibility, live maximality, exact ranking)" (fun () ->
      let s0 = empty_state () in
      let s0, o_job = add_ground s0 (App ("job", [ Code 1L ])) in
      let s0, o_a = add_ground s0 (App ("idle", [ App ("a", []); Code 5L ])) in
      let idle_region _ = function App ("idle", [ _; Code _ ]) -> MemIn | _ -> MemOut in
      let idle_score _ = function App ("idle", [ _; Code sc ]) -> Some sc | _ -> None in
      let commit_eligible st =
        admits st
          {
            default_firing with
            takes = [ (App ("job", [ Code 1L ]), o_job); (App ("idle", [ App ("a", []); Code 5L ]), o_a) ];
            makes = [ { m_label = App ("assigned", [ App ("a", []) ]); m_id = None; m_space = 0; m_schema_locals = 0 } ];
          }
        |> is_admitted
      in
      let commit_maximal st =
        admits st
          {
            default_firing with
            takes = [ (App ("job", [ Code 1L ]), o_job); (App ("idle", [ App ("a", []); Code 5L ]), o_a) ];
            checks = [ CBest { space = 0; region = idle_region; score = idle_score; candidate = o_a; strict_unique = false } ];
            makes = [ { m_label = App ("assigned", [ App ("a", []) ]); m_id = None; m_space = 0; m_schema_locals = 0 } ];
          }
        |> is_admitted
      in
      let commit_exact_ranking st =
        admits st
          {
            default_firing with
            takes = [ (App ("job", [ Code 1L ]), o_job); (App ("idle", [ App ("a", []); Code 5L ]), o_a) ];
            checks = [ CRegionQuery (0, idle_region, [ o_a ]) ];
            makes = [ { m_label = App ("assigned", [ App ("a", []) ]); m_id = None; m_space = 0; m_schema_locals = 0 } ];
          }
        |> is_admitted
      in
      (* Row 1: idle b (score 9) arrives -> yes / no / no *)
      let s_b, _ = add_ground s0 (App ("idle", [ App ("b", []); Code 9L ])) in
      assert_true "Row 1 (b=9)" (commit_eligible s_b && not (commit_maximal s_b) && not (commit_exact_ranking s_b));
      (* Row 2: idle c (score 1) arrives -> yes / yes / no *)
      let s_c, _ = add_ground s0 (App ("idle", [ App ("c", []); Code 1L ])) in
      assert_true "Row 2 (c=1)" (commit_eligible s_c && commit_maximal s_c && not (commit_exact_ranking s_c));
      (* Row 3: idle d (score 5) arrives -> yes / yes / no *)
      let s_d, _ = add_ground s0 (App ("idle", [ App ("d", []); Code 5L ])) in
      assert_true "Row 3 (d=5)" (commit_eligible s_d && commit_maximal s_d && not (commit_exact_ranking s_d));
      (* Row 4: unrelated record arrives -> yes / yes / yes *)
      let s_u, _ = add_ground s0 (App ("log", [ Str "heartbeat" ])) in
      assert_true "Row 4 (unrelated)" (commit_eligible s_u && commit_maximal s_u && commit_exact_ranking s_u);
      (* Row 5: a is spent -> no / no / no *)
      let s_spent =
        match fire s0 { default_firing with takes = [ (App ("idle", [ App ("a", []); Code 5L ]), o_a) ] } with
        | Admitted r -> r.next_state
        | _ -> assert false
      in
      assert_true "Row 5 (a spent)" (not (commit_eligible s_spent) && not (commit_maximal s_spent) && not (commit_exact_ranking s_spent)));

  (* S12: Disequations, Unforgeable Generative Names, Named Spaces & Rights, Budget, Shared vs Independent Draws *)
  check_case "S12 Names, born identities, spaces/tickets, budget, cuts, arith, aggregate queries, draws" (fun () ->
      let s0 = empty_state () in
      (* Mint fresh name #0 and test Code 0 != Name 0 *)
      let s1 =
        match
          fire s0
            {
              default_firing with
              fresh = 1;
              makes = [ { m_label = App ("tok", [ Fresh 0 ]); m_id = None; m_space = 0; m_schema_locals = 0 } ];
            }
        with
        | Admitted r -> r.next_state
        | _ -> assert false
      in
      assert_true "Code 0 != Name 0 (unforgeable)"
        (is_admitted (admits s1 { default_firing with checks = [ CDifferent (Code 0L, Name 0) ] }));
      (* Born ledger forbids recycling spent occurrence id *)
      let spent_id = (List.hd s1.occs).id in
      let s2 =
        match fire s1 { default_firing with takes = [ (App ("tok", [ Name 0 ]), spent_id) ] } with
        | Admitted r -> r.next_state
        | _ -> assert false
      in
      assert_true "born ledger forbids re-making spent id"
        (is_refused
           (admits s2
              { default_firing with makes = [ { m_label = App ("forged", []); m_id = Some spent_id; m_space = 0; m_schema_locals = 0 } ] }));
      (* Named space rights & write tickets *)
      let s3, o_priv = add_ground s2 ~space:7 (App ("secret", [ Str "key" ])) in
      let no_recv sp = if sp = 7 then { perm_all with receive = false } else perm_all in
      assert_true "take without receive permission refused"
        (admits s3 { default_firing with takes = [ (App ("secret", [ Str "key" ]), o_priv) ]; rights = no_recv }
         = Refused RPermissions);
      let one_ticket _ = { perm_all with tickets = Some 1 } in
      assert_true "2 makes with 1 ticket refused"
        (admits s3
           {
             default_firing with
             makes =
               [
                 { m_label = App ("x", []); m_id = None; m_space = 0; m_schema_locals = 0 };
                 { m_label = App ("y", []); m_id = None; m_space = 0; m_schema_locals = 0 };
               ];
             rights = one_ticket;
           }
         = Refused RPermissions);
      (* Budget exhaustion distinct from Refused *)
      assert_true "zero budget returns BudgetExhausted (not Refused)"
        (admits s3 { default_firing with checks = [ CEqual (App ("a", []), App ("a", [])) ]; budget = Some 0 }
         = BudgetExhausted);
      (* Shared vs independent random draws *)
      let s_d1, v1 = draw_from_source s3 1 0 in
      let _, v2 = draw_from_source s_d1 1 1 in
      let _, v3 = draw_from_source s_d1 2 1 in
      assert_true "shared draw agrees (Pr=1)" (v1 = v2);
      assert_true "independent draw can disagree" (v1 <> v3);
      (* AfterTells vs BeforeTells cut separation *)
      let s4 =
        match fire s3 { default_firing with locals = 1; makes = [ { m_label = App ("k", [ Local 0 ]); m_id = None; m_space = 0; m_schema_locals = 0 } ] }
        with Admitted r -> r.next_state | _ -> assert false
      in
      let v_id = s4.nvars - 1 in
      let f_after = { default_firing with tells = [ (Var v_id, Code 7L) ]; checks = [ CEqual (Var v_id, Code 7L) ]; ask_cut = AskAfterTells } in
      let f_before = { f_after with ask_cut = AskBeforeTells } in
      assert_true "AfterTells admits tell+ask" (is_admitted (admits s4 f_after));
      assert_true "BeforeTells refuses tell+ask" (is_refused (admits s4 f_before));
      (* Arithmetic guards < and <= with rule-level (+ A B) sums, plus CAny, CCollect, CAggregate *)
      assert_true "Less (3 + 4 < 8) admitted"
        (is_admitted (admits s4 { default_firing with checks = [ CLess (App ("+", [ Code 3L; Code 4L ]), Code 8L) ] }));
      assert_true "Less (3 + 5 < 8) refused"
        (is_refused (admits s4 { default_firing with checks = [ CLess (App ("+", [ Code 3L; Code 5L ]), Code 8L) ] }));
      assert_true "LessEq (3 + 5 <= 8) admitted"
        (is_admitted (admits s4 { default_firing with checks = [ CLessEq (App ("+", [ Code 3L; Code 5L ]), Code 8L) ] }));
      assert_true "Less on unbound var refused (fails at some solution)"
        (is_refused (admits s4 { default_firing with checks = [ CLess (Var v_id, Code 10L) ] }));
      let s5, om1 = add_ground s4 (App ("w", [ Code 4L ])) in
      let s5, om2 = add_ground s5 (App ("w", [ Code 6L ])) in
      let w_reg _ = function App ("w", [ Code _ ]) -> MemIn | _ -> MemOut in
      let w_val _ = function App ("w", [ Code v ]) -> Some v | _ -> None in
      assert_true "CAny w(_) admitted" (is_admitted (admits s5 { default_firing with locals = 1; checks = [ CAny (0, App ("w", [ Code 4L ])) ] }));
      assert_true "CCollect exact [om1;om2]"
        (is_admitted (admits s5 { default_firing with locals = 1; checks = [ CCollect (0, App ("w", [ Code 4L ]), [ om1 ]) ] }));
      assert_true "CAggregate sum = 10"
        (is_admitted (admits s5 { default_firing with checks = [ CAggregate (0, w_reg, w_val, AggSum 10L) ] }));
      assert_true "CAggregate max = 6"
        (is_admitted (admits s5 { default_firing with checks = [ CAggregate (0, w_reg, w_val, AggMax 6L) ] }));
      assert_true "CAggregate wrong sum = 9 refused"
        (is_refused (admits s5 { default_firing with checks = [ CAggregate (0, w_reg, w_val, AggSum 9L) ] }));
      ignore om2);

  (* S13: All 7 Step Disciplines (ONE..UNIQUE) & MULTISET vs SET *)
  check_case "S13 All 7 step disciplines (ONE..UNIQUE) & MULTISET vs SET" (fun () ->
      let r_ab =
        simple_rule ~takes:[ App ("a", []) ] ~makes:[ App ("b", []) ] "a->b"
      in
      let s0 = empty_state () in
      let s0, _ = add_ground s0 (App ("a", [])) in
      let s0, _ = add_ground s0 (App ("a", [])) in
      (* ONE fires exactly one 'a' -> {a, b} *)
      let s_one = Option.get (step_program ~disc:StepOne ~store_mode:StoreMultiset s0 [ r_ab ]) in
      assert_true "ONE leaves 2 occs (1 a, 1 b)" (List.length s_one.occs = 2);
      (* UNIQUE refuses when 2 matches exist, succeeds when 1 match exists *)
      assert_true "UNIQUE refuses 2 matches"
        (step_program ~disc:StepUnique ~store_mode:StoreMultiset s0 [ r_ab ] = None);
      let s_u1 = Option.get (step_program ~disc:StepUnique ~store_mode:StoreMultiset s_one [ r_ab ]) in
      assert_true "UNIQUE succeeds on 1 match -> {b, b}" (List.length s_u1.occs = 2);
      (* ROUND / SYNCHRONOUS / BAG / EVERY / MAXIMAL fire both 'a' -> {b, b} under MULTISET, {b} under SET *)
      List.iter
        (fun d ->
          let sm = Option.get (step_program ~disc:d ~store_mode:StoreMultiset s0 [ r_ab ]) in
          let ss = Option.get (step_program ~disc:d ~store_mode:StoreSet s0 [ r_ab ]) in
          assert_true "MULTISET preserves 2 b's" (List.length sm.occs = 2);
          assert_true "SET deduplicates to 1 b" (List.length ss.occs = 1))
        [ StepRound; StepSynchronous; StepBag; StepEvery; StepMaximal ];
      let has_lbl st t =
        List.exists (fun o -> resolve_in_state st o.label = t) st.occs
      in
      (* Witness B (Lean SynchronousUpdate): addUnless 1 2 + addUnless 2 1 from empty *)
      let r_add1 = simple_rule ~checks:[ CNone (0, Code 2L) ] ~makes:[ Code 1L ] "add1" in
      let r_add2 = simple_rule ~checks:[ CNone (0, Code 1L) ] ~makes:[ Code 2L ] "add2" in
      let sr = Option.get (step_program ~disc:StepRound ~store_mode:StoreMultiset (empty_state ()) [ r_add1; r_add2 ]) in
      let sb = Option.get (step_program ~disc:StepBag ~store_mode:StoreMultiset (empty_state ()) [ r_add1; r_add2 ]) in
      let smx = Option.get (step_program ~disc:StepMaximal ~store_mode:StoreMultiset (empty_state ()) [ r_add1; r_add2 ]) in
      let ssy = Option.get (step_program ~disc:StepSynchronous ~store_mode:StoreMultiset (empty_state ()) [ r_add1; r_add2 ]) in
      assert_true "ROUND addUnless fires only 1" (List.length sr.occs = 1);
      assert_true "BAG/MAXIMAL/SYNCHRONOUS addUnless fire both -> {1, 2}"
        (List.length sb.occs = 2 && List.length smx.occs = 2 && List.length ssy.occs = 2);
      (* Witness C (Lean Bag.AdmitsSnapshot): read-while-take on {a} *)
      let sa, _ = add_ground (empty_state ()) (App ("a", [])) in
      let r_tka = simple_rule ~takes:[ App ("a", []) ] ~makes:[ App ("b", []) ] "tka" in
      let r_rda = simple_rule ~reads:[ App ("a", []) ] ~makes:[ App ("c", []) ] "rda" in
      let sc_bag = Option.get (step_program ~disc:StepBag ~store_mode:StoreMultiset sa [ r_tka; r_rda ]) in
      let sc_syn = Option.get (step_program ~disc:StepSynchronous ~store_mode:StoreMultiset sa [ r_tka; r_rda ]) in
      assert_true "BAG forbids read-of-taken -> {b}" (List.length sc_bag.occs = 1);
      assert_true "SYNCHRONOUS allows read-of-taken -> {b, c}" (List.length sc_syn.occs = 2);
      (* Witness D (Non-commuting order): {a, b}, R0: take b; none p; make q, R1: take a; make p *)
      let sd, _ = add_ground (empty_state ()) (App ("a", [])) in
      let sd, _ = add_ground sd (App ("b", [])) in
      let r_d0 = simple_rule ~takes:[ App ("b", []) ] ~checks:[ CNone (0, App ("p", [])) ] ~makes:[ App ("q", []) ] "d0" in
      let r_d1 = simple_rule ~takes:[ App ("a", []) ] ~makes:[ App ("p", []) ] "d1" in
      let sd_rnd = Option.get (step_program ~disc:StepRound ~store_mode:StoreMultiset sd [ r_d0; r_d1 ]) in
      let sd_bag = Option.get (step_program ~disc:StepBag ~store_mode:StoreMultiset sd [ r_d0; r_d1 ]) in
      assert_true "ROUND excludes write-into-none-guard neighbour -> {a, q}"
        (has_lbl sd_rnd (App ("a", [])) && has_lbl sd_rnd (App ("q", [])) && not (has_lbl sd_rnd (App ("p", []))));
      assert_true "BAG fires both at snapshot -> {p, q}"
        (has_lbl sd_bag (App ("p", [])) && has_lbl sd_bag (App ("q", [])));
      (* Witness E (Lean Every): clashing rule refuses EVERY *)
      let se, _ = add_ground (empty_state ()) (App ("a", [])) in
      let se, _ = add_ground se (App ("x", [])) in
      let se, _ = add_ground se (App ("y", [])) in
      let r_cl = simple_rule ~locals:1 ~takes:[ App ("a", []) ] ~reads:[ Local 0 ] ~makes:[ App ("p", [ Local 0 ]) ] "cl" in
      assert_true "EVERY refuses clashing rule"
        (step_program ~disc:StepEvery ~store_mode:StoreMultiset se [ r_cl ] = None);
      assert_true "ROUND fires 1 non-clashing match"
        (step_program ~disc:StepRound ~store_mode:StoreMultiset se [ r_cl ] <> None);
      (* Witness F (Bag.AdmitsOwn vs Bag.AdmitsMaximal): joint-tell guard unlocking *)
      let sf =
        match
          fire (empty_state ())
            { default_firing with locals = 1; makes = [ { m_label = App ("env", [ Local 0 ]); m_id = None; m_space = 0; m_schema_locals = 0 } ] }
        with Admitted r -> r.next_state | _ -> assert false
      in
      let sf, _ = add_ground sf (App ("p", [ Var 0 ])) in
      let sf, _ = add_ground sf (App ("q", [ Var 0 ])) in
      let r_tell = simple_rule ~takes:[ App ("p", [ Var 0 ]) ] ~tells:[ (Var 0, Code 1L) ] ~makes:[ App ("d1", []) ] "teller" in
      let r_ask = simple_rule ~takes:[ App ("q", [ Var 0 ]) ] ~checks:[ CEqual (Var 0, Code 1L) ] ~makes:[ App ("d2", []) ] "asker" in
      let sf_bag = Option.get (step_program ~disc:StepBag ~store_mode:StoreMultiset sf [ r_tell; r_ask ]) in
      let sf_max = Option.get (step_program ~disc:StepMaximal ~store_mode:StoreMultiset sf [ r_tell; r_ask ]) in
      assert_true "BAG (AdmitsOwn) fires teller only"
        (has_lbl sf_bag (App ("d1", [])) && not (has_lbl sf_bag (App ("d2", []))));
      assert_true "MAXIMAL unlocks asker via joint tell"
        (has_lbl sf_max (App ("d1", [])) && has_lbl sf_max (App ("d2", [])));
      (* Witness G (Hollow Cube / Round.joint): X=Y, X=1, Y=2 -> fires 2 of 3 *)
      let sg =
        match
          fire (empty_state ())
            { default_firing with locals = 2; makes = [ { m_label = App ("w", []); m_id = None; m_space = 0; m_schema_locals = 0 }; { m_label = App ("h", [ Local 0; Local 1 ]); m_id = None; m_space = 0; m_schema_locals = 0 } ] }
        with Admitted r -> r.next_state | _ -> assert false
      in
      let r_c0 = simple_rule ~reads:[ App ("w", []) ] ~tells:[ (Var 0, Var 1) ] ~makes:[ App ("m0", []) ] "c0" in
      let r_c1 = simple_rule ~reads:[ App ("w", []) ] ~tells:[ (Var 0, Code 1L) ] ~makes:[ App ("m1", []) ] "c1" in
      let r_c2 = simple_rule ~reads:[ App ("w", []) ] ~tells:[ (Var 1, Code 2L) ] ~makes:[ App ("m2", []) ] "c2" in
      let sg_rnd = Option.get (step_program ~disc:StepRound ~store_mode:StoreMultiset sg [ r_c0; r_c1; r_c2 ]) in
      assert_true "ROUND enforces joint consistency (Hollow Cube fires 2 of 3)"
        (has_lbl sg_rnd (App ("m0", [])) && has_lbl sg_rnd (App ("m1", [])) && not (has_lbl sg_rnd (App ("m2", [])))));

  (* S14: Stored-schema rules living inside W with captured caller variables (viewAt transport) *)
  check_case "S14 Stored-schema rules in W with captured caller variable (viewAt)" (fun () ->
      let s0 = empty_state () in
      (* Introduce caller frame variable ?0 via a holder, then store schema p($0, $0, ?0) with 1 schema local *)
      let s1 =
        match
          fire s0
            {
              default_firing with
              locals = 1;
              makes = [ { m_label = App ("env", [ Local 0 ]); m_id = None; m_space = 0; m_schema_locals = 0 } ];
            }
        with
        | Admitted r -> r.next_state
        | _ -> assert false
      in
      let s2, o_schema = add_ground s1 ~schema_locals:1 (App ("p", [ Local 0; Local 0; Var 0 ])) in
      (* First read matches p(1, 1, c): binds schema local x_1 = 1 AND caller ?0 = c *)
      let f_read1 = { default_firing with reads = [ (App ("p", [ Code 1L; Code 1L; App ("c", []) ]), o_schema) ] } in
      let s3 = match fire s2 f_read1 with Admitted r -> r.next_state | _ -> assert false in
      assert_true "caller ?0 now bound to c" (resolve_in_state s3 (Var 0) = App ("c", []));
      (* Second read matches p(2, 2, c): fresh private schema local x_2 = 2 != 1, SAME caller ?0 = c! *)
      let f_read2 = { default_firing with reads = [ (App ("p", [ Code 2L; Code 2L; App ("c", []) ]), o_schema) ] } in
      assert_true "fresh schema instantiation p(2,2,c) admitted" (is_admitted (admits s3 f_read2));
      (* Negative controls: non-linear x_i mismatch p(1,2,c) AND captured caller conflict p(2,2,d) both REFUSED *)
      let f_bad_local = { default_firing with reads = [ (App ("p", [ Code 1L; Code 2L; App ("c", []) ]), o_schema) ] } in
      let f_bad_caller = { default_firing with reads = [ (App ("p", [ Code 2L; Code 2L; App ("d", []) ]), o_schema) ] } in
      assert_true "schema non-linear mismatch p(1,2,c) refused" (admits s3 f_bad_local = Refused RUnsolvable);
      assert_true "captured caller conflict p(2,2,d) refused" (admits s3 f_bad_caller = Refused RUnsolvable));

  Printf.printf "tcalc_spec (OCaml): %d/14 showcases passed, 0 failed\n" !passed

(* ========================================================================== *)
(* 8. Simple S-Expression Parser & Stdin Oracle for 3-Way Differential Tests  *)
(* ========================================================================== *)

let parse_term_sexpr s =
  let len = String.length s in
  let pos = ref 0 in
  let skip_ws () =
    while !pos < len && (s.[!pos] = ' ' || s.[!pos] = '\t' || s.[!pos] = '\n' || s.[!pos] = '\r') do
      incr pos
    done
  in
  let rec parse () =
    skip_ws ();
    if !pos >= len then failwith "unexpected EOF in term";
    match s.[!pos] with
    | '(' ->
        incr pos;
        skip_ws ();
        let head = read_atom () in
        let rec args acc =
          skip_ws ();
          if !pos >= len then failwith "unclosed '('";
          if s.[!pos] = ')' then (incr pos; List.rev acc)
          else args (parse () :: acc)
        in
        let xs = args [] in
        if head = "lam" && List.length xs = 1 then Lam (List.hd xs)
        else App (head, xs)
    | '"' ->
        incr pos;
        let buf = Buffer.create 16 in
        while !pos < len && s.[!pos] <> '"' do
          if s.[!pos] = '\\' && !pos + 1 < len then (incr pos; Buffer.add_char buf s.[!pos])
          else Buffer.add_char buf s.[!pos];
          incr pos
        done;
        if !pos < len then incr pos;
        Str (Buffer.contents buf)
    | _ ->
        let tok = read_atom () in
        if String.length tok >= 2 && tok.[0] = '?' then
          Var (int_of_string (String.sub tok 1 (String.length tok - 1)))
        else if String.length tok >= 2 && tok.[0] = '$' then
          Local (int_of_string (String.sub tok 1 (String.length tok - 1)))
        else if String.length tok >= 2 && tok.[0] = '@' then
          Name (int_of_string (String.sub tok 1 (String.length tok - 1)))
        else if String.length tok >= 2 && tok.[0] = '#' then
          Fresh (int_of_string (String.sub tok 1 (String.length tok - 1)))
        else if String.length tok >= 2 && tok.[0] = '^' then
          BVar (int_of_string (String.sub tok 1 (String.length tok - 1)))
        else
          (match Int64.of_string_opt tok with
          | Some v -> Code v
          | None -> App (tok, []))
  and read_atom () =
    skip_ws ();
    let start = !pos in
    while !pos < len && not (List.mem s.[!pos] [ ' '; '\t'; '\n'; '\r'; '('; ')' ]) do
      incr pos
    done;
    String.sub s start (!pos - start)
  in
  parse ()

(* Line-oriented oracle protocol (shared verbatim with C11 and x86-64):
     RESET
     FIRE locals=<n> fresh=<n> cut=<after|before> budget=<n|-1>
       TAKE <occ> <term>
       READ <occ> <term>
       MAKE <space> <schema_locals> <explicit_id|0> <term>
       TELL <term1> | <term2>
       APART <term1> | <term2>
       EQ <term1> | <term2>
       DIFF <term1> | <term2>
       LT <term1> | <term2>
       LE <term1> | <term2>
       ANY <space> <term>
       NONE <space> <term>
       COUNT <space> <n> <term>
       COLLECT <space> <id1,id2,...|-> <term>
     END
   Outputs one line per FIRE:
     ADMITTED vars=<v> names=<n> occs=<o> apart=<a> made=<id1,id2,...>
     REFUSED reason=<SHAPES|FITS|PERMS|UNSOLVABLE|GUARD:i>
     NO_VERDICT
     BUDGET
*)
let run_oracle () =
  let st = ref (empty_state ()) in
  let split_pipe s =
    match String.index_opt s '|' with
    | None -> failwith ("expected '|' in: " ^ s)
    | Some i ->
        ( String.trim (String.sub s 0 i),
          String.trim (String.sub s (i + 1) (String.length s - i - 1)) )
  in
  let rec loop () =
    match input_line stdin with
    | exception End_of_file -> ()
    | line ->
        let line = String.trim line in
        if line = "" || line.[0] = '#' then loop ()
        else if line = "RESET" then (
          st := empty_state ();
          loop ())
        else if String.length line >= 4 && String.sub line 0 4 = "SET " then (
          let parts =
            String.split_on_char ' ' (String.sub line 4 (String.length line - 4))
            |> List.filter (fun s -> s <> "")
          in
          List.iter
            (fun kv ->
              match String.split_on_char '=' kv with
              | [ "eta"; "1" ] -> st := { !st with eta_enabled = true }
              | [ "eta"; "0" ] -> st := { !st with eta_enabled = false }
              | [ "pair_eta"; "1" ] -> st := { !st with pair_eta_enabled = true }
              | [ "pair_eta"; "0" ] -> st := { !st with pair_eta_enabled = false }
              | [ "rational"; "1" ] -> st := { !st with rational_enabled = true }
              | [ "rational"; "0" ] -> st := { !st with rational_enabled = false }
              | _ -> ())
            parts;
          loop ())
        else if String.length line >= 7 && String.sub line 0 7 = "BUBBLE " then (
          let a, b = split_pipe (String.sub line 7 (String.length line - 7)) in
          let ta = parse_term_sexpr a and tb = parse_term_sexpr b in
          if ta <> tb then st := { !st with eq_bubbles = !st.eq_bubbles @ [ (ta, tb) ] };
          loop ())
        else if line = "CLEAR_BUBBLES" then (
          st := { !st with eq_bubbles = [] };
          loop ())
        else if String.length line >= 6 && String.sub line 0 6 = "LEVEL " then (
          let parts =
            String.split_on_char ' ' (String.sub line 6 (String.length line - 6))
            |> List.filter (fun s -> s <> "")
          in
          (match parts with
          | [ "var"; idx_s; lvl_s ] ->
              st :=
                {
                  !st with
                  var_levels =
                    set_assoc_level (int_of_string idx_s) (int_of_string lvl_s) !st.var_levels;
                }
          | [ "name"; idx_s; lvl_s ] ->
              st :=
                {
                  !st with
                  name_levels =
                    set_assoc_level (int_of_string idx_s) (int_of_string lvl_s) !st.name_levels;
                }
          | _ -> ());
          loop ())
        else if String.length line >= 8 && String.sub line 0 8 = "RESOLVE " then (
          let t = parse_term_sexpr (String.trim (String.sub line 8 (String.length line - 8))) in
          let r = resolve_in_state !st t in
          Printf.printf "RESOLVED %s\n" (string_of_term r);
          flush stdout;
          loop ())
        else if String.length line >= 4 && String.sub line 0 4 = "FIRE" then (
          let locals = ref 0 and fresh = ref 0 and cut = ref AskAfterTells and budget = ref None in
          let llevels = ref [] and flevels = ref [] in
          let parts = String.split_on_char ' ' line |> List.filter (fun s -> s <> "") in
          List.iter
            (fun kv ->
              match String.split_on_char '=' kv with
              | [ "locals"; v ] -> locals := int_of_string v
              | [ "fresh"; v ] -> fresh := int_of_string v
              | [ "cut"; "before" ] -> cut := AskBeforeTells
              | [ "cut"; "after" ] -> cut := AskAfterTells
              | [ "llevels"; v ] ->
                  llevels :=
                    if v = "" then []
                    else List.map int_of_string (String.split_on_char ',' v)
              | [ "flevels"; v ] ->
                  flevels :=
                    if v = "" then []
                    else List.map int_of_string (String.split_on_char ',' v)
              | [ "budget"; v ] ->
                  let n = int_of_string v in
                  budget := if n < 0 then None else Some n
              | _ -> ())
            parts;
          let takes = ref [] and reads = ref [] and makes = ref [] in
          let tells = ref [] and apart = ref [] and checks = ref [] in
          let rec read_body () =
            let b = String.trim (input_line stdin) in
            if b = "END" then ()
            else (
              let sp1 = match String.index_opt b ' ' with Some i -> i | None -> String.length b in
              let kw = String.sub b 0 sp1 in
              let rest = if sp1 < String.length b then String.trim (String.sub b (sp1 + 1) (String.length b - sp1 - 1)) else "" in
              (match kw with
              | "TAKE" ->
                  let i = String.index rest ' ' in
                  let id = int_of_string (String.sub rest 0 i) in
                  let t = parse_term_sexpr (String.sub rest (i + 1) (String.length rest - i - 1)) in
                  takes := (t, id) :: !takes
              | "READ" ->
                  let i = String.index rest ' ' in
                  let id = int_of_string (String.sub rest 0 i) in
                  let t = parse_term_sexpr (String.sub rest (i + 1) (String.length rest - i - 1)) in
                  reads := (t, id) :: !reads
              | "MAKE" ->
                  let i1 = String.index rest ' ' in
                  let sp = int_of_string (String.sub rest 0 i1) in
                  let r1 = String.trim (String.sub rest (i1 + 1) (String.length rest - i1 - 1)) in
                  let i2 = String.index r1 ' ' in
                  let sl = int_of_string (String.sub r1 0 i2) in
                  let r2 = String.trim (String.sub r1 (i2 + 1) (String.length r1 - i2 - 1)) in
                  let i3 = String.index r2 ' ' in
                  let eid = int_of_string (String.sub r2 0 i3) in
                  let t = parse_term_sexpr (String.sub r2 (i3 + 1) (String.length r2 - i3 - 1)) in
                  makes :=
                    {
                      m_label = t;
                      m_id = if eid = 0 then None else Some eid;
                      m_space = sp;
                      m_schema_locals = sl;
                    }
                    :: !makes
              | "TELL" ->
                  let a, b = split_pipe rest in
                  tells := (parse_term_sexpr a, parse_term_sexpr b) :: !tells
              | "APART" ->
                  let a, b = split_pipe rest in
                  apart := (parse_term_sexpr a, parse_term_sexpr b) :: !apart
              | "EQ" ->
                  let a, b = split_pipe rest in
                  checks := CEqual (parse_term_sexpr a, parse_term_sexpr b) :: !checks
              | "DIFF" ->
                  let a, b = split_pipe rest in
                  checks := CDifferent (parse_term_sexpr a, parse_term_sexpr b) :: !checks
              | "LT" ->
                  let a, b = split_pipe rest in
                  checks := CLess (parse_term_sexpr a, parse_term_sexpr b) :: !checks
              | "LE" ->
                  let a, b = split_pipe rest in
                  checks := CLessEq (parse_term_sexpr a, parse_term_sexpr b) :: !checks
              | "ANY" ->
                  let i = String.index rest ' ' in
                  let sp = int_of_string (String.sub rest 0 i) in
                  let t = parse_term_sexpr (String.sub rest (i + 1) (String.length rest - i - 1)) in
                  checks := CAny (sp, t) :: !checks
              | "NONE" ->
                  let i = String.index rest ' ' in
                  let sp = int_of_string (String.sub rest 0 i) in
                  let t = parse_term_sexpr (String.sub rest (i + 1) (String.length rest - i - 1)) in
                  checks := CNone (sp, t) :: !checks
              | "COUNT" ->
                  let i1 = String.index rest ' ' in
                  let sp = int_of_string (String.sub rest 0 i1) in
                  let r1 = String.trim (String.sub rest (i1 + 1) (String.length rest - i1 - 1)) in
                  let i2 = String.index r1 ' ' in
                  let cnt = int_of_string (String.sub r1 0 i2) in
                  let t = parse_term_sexpr (String.sub r1 (i2 + 1) (String.length r1 - i2 - 1)) in
                  checks := CCount (sp, t, cnt) :: !checks
              | "COLLECT" | "QUERY" ->
                  let i1 = String.index rest ' ' in
                  let sp = int_of_string (String.sub rest 0 i1) in
                  let r1 = String.trim (String.sub rest (i1 + 1) (String.length rest - i1 - 1)) in
                  let i2 = String.index r1 ' ' in
                  let idstr = String.sub r1 0 i2 in
                  let ids =
                    if idstr = "-" then []
                    else List.map int_of_string (String.split_on_char ',' idstr)
                  in
                  let t = parse_term_sexpr (String.sub r1 (i2 + 1) (String.length r1 - i2 - 1)) in
                  checks := (if kw = "QUERY" then CDeclQuery (sp, t, ids) else CCollect (sp, t, ids)) :: !checks
              | "AGG" ->
                  let i1 = String.index rest ' ' in
                  let sp = int_of_string (String.sub rest 0 i1) in
                  let r1 = String.trim (String.sub rest (i1 + 1) (String.length rest - i1 - 1)) in
                  let i2 = String.index r1 ' ' in
                  let ak_s = String.sub r1 0 i2 in
                  let r2 = String.trim (String.sub r1 (i2 + 1) (String.length r1 - i2 - 1)) in
                  let i3 = String.index r2 ' ' in
                  let sarg = int_of_string (String.sub r2 0 i3) in
                  let r3 = String.trim (String.sub r2 (i3 + 1) (String.length r2 - i3 - 1)) in
                  let i4 = String.index r3 ' ' in
                  let exp_s = String.sub r3 0 i4 in
                  let t = parse_term_sexpr (String.sub r3 (i4 + 1) (String.length r3 - i4 - 1)) in
                  let agg =
                    match ak_s with
                    | "SIZE" -> AggSize (int_of_string exp_s)
                    | "SUM" -> AggSum (Int64.of_string exp_s)
                    | "MIN" -> AggMin (Int64.of_string exp_s)
                    | "MAX" -> AggMax (Int64.of_string exp_s)
                    | _ -> failwith ("unknown AGG kind: " ^ ak_s)
                  in
                  checks := CDeclAgg (sp, t, sarg, agg) :: !checks
              | "AGGBAG" ->
                  let lhs, rhs = split_pipe rest in
                  let i1 = String.index lhs ' ' in
                  let sp = int_of_string (String.sub lhs 0 i1) in
                  let pat = parse_term_sexpr (String.trim (String.sub lhs (i1 + 1) (String.length lhs - i1 - 1))) in
                  let bag =
                    if rhs = "-" || rhs = "" then []
                    else
                      String.split_on_char ';' rhs
                      |> List.map String.trim
                      |> List.filter (fun s -> s <> "")
                      |> List.map parse_term_sexpr
                  in
                  checks := CDeclAgg (sp, pat, -1, AggBag bag) :: !checks
              | "BEST" ->
                  let i1 = String.index rest ' ' in
                  let sp = int_of_string (String.sub rest 0 i1) in
                  let r1 = String.trim (String.sub rest (i1 + 1) (String.length rest - i1 - 1)) in
                  let i2 = String.index r1 ' ' in
                  let cand = int_of_string (String.sub r1 0 i2) in
                  let r2 = String.trim (String.sub r1 (i2 + 1) (String.length r1 - i2 - 1)) in
                  let i3 = String.index r2 ' ' in
                  let sarg = int_of_string (String.sub r2 0 i3) in
                  let r3 = String.trim (String.sub r2 (i3 + 1) (String.length r2 - i3 - 1)) in
                  let i4 = String.index r3 ' ' in
                  let strict = int_of_string (String.sub r3 0 i4) <> 0 in
                  let pat = parse_term_sexpr (String.sub r3 (i4 + 1) (String.length r3 - i4 - 1)) in
                  checks :=
                    CDeclBest
                      {
                        d_space = sp;
                        d_pattern = pat;
                        d_candidate = cand;
                        d_score_arg = sarg;
                        d_strict_unique = strict;
                      }
                    :: !checks
              | _ -> failwith ("unknown directive: " ^ kw));
              read_body ())
          in
          read_body ();
          let f =
            {
              default_firing with
              locals = !locals;
              fresh = !fresh;
              takes = List.rev !takes;
              reads = List.rev !reads;
              makes = List.rev !makes;
              tells = List.rev !tells;
              apart = List.rev !apart;
              checks = List.rev !checks;
              ask_cut = !cut;
              budget = !budget;
              local_levels = !llevels;
              fresh_levels = !flevels;
            }
          in
          (match fire !st f with
          | Admitted res ->
              st := res.next_state;
              let made_s = String.concat "," (List.map string_of_int res.made_ids) in
              Printf.printf "ADMITTED vars=%d names=%d occs=%d apart=%d made=%s\n"
                !st.nvars !st.nnames (List.length !st.occs) (List.length !st.apart)
                (if made_s = "" then "-" else made_s)
          | Refused r ->
              let rs =
                match r with
                | RShapes -> "SHAPES"
                | RFits -> "FITS"
                | RPermissions -> "PERMS"
                | RUnsolvable -> "UNSOLVABLE"
                | RGuard i -> Printf.sprintf "GUARD:%d" i
              in
              Printf.printf "REFUSED reason=%s\n" rs
          | NoVerdict -> Printf.printf "NO_VERDICT\n"
          | BudgetExhausted -> Printf.printf "BUDGET\n");
          flush stdout;
          loop ())
        else if
          (String.length line >= 4 && String.sub line 0 4 = "STEP")
          || (String.length line >= 8 && String.sub line 0 8 = "OUTCOMES")
        then (
          let is_outcomes = String.length line >= 8 && String.sub line 0 8 = "OUTCOMES" in
          let disc = ref (if is_outcomes then StepMaximal else StepOne) in
          let smode = ref StoreMultiset in
          let ob_budget = ref None in
          let ob_max_evals = ref None in
          let parts = String.split_on_char ' ' line |> List.filter (fun s -> s <> "") in
          List.iter
            (fun kv ->
              match String.split_on_char '=' kv with
              | [ "disc"; "ONE" ] -> disc := StepOne
              | [ "disc"; "ROUND" ] -> disc := StepRound
              | [ "disc"; "SYNCHRONOUS" ] -> disc := StepSynchronous
              | [ "disc"; "BAG" ] -> disc := StepBag
              | [ "disc"; "EVERY" ] -> disc := StepEvery
              | [ "disc"; "MAXIMAL" ] -> disc := StepMaximal
              | [ "disc"; "UNIQUE" ] -> disc := StepUnique
              | [ "store"; "MULTISET" ] -> smode := StoreMultiset
              | [ "store"; "SET" ] -> smode := StoreSet
              | [ "budget"; v ] ->
                  let n = int_of_string v in
                  ob_budget := if n < 0 then None else Some n
              | [ "max_evals"; v ] ->
                  let n = int_of_string v in
                  ob_max_evals := if n < 0 then None else Some n
              | _ -> ())
            parts;
          let rules = ref [] and ridx = ref 0 in
          let rec read_rules () =
            let b = String.trim (input_line stdin) in
            if b = "END" then ()
            else (
              let sp1 = String.index b ' ' in
              let cmd = String.sub b 0 sp1 in
              let rest = String.trim (String.sub b (sp1 + 1) (String.length b - sp1 - 1)) in
              if cmd = "RULE" then (
                let sp2 = String.index rest ' ' in
                let rloc = int_of_string (String.sub rest 0 sp2) in
                let body = String.trim (String.sub rest (sp2 + 1) (String.length rest - sp2 - 1)) in
                let tk_s, mk_s = split_pipe body in
                let tks = if tk_s = "-" then [] else [ parse_term_sexpr tk_s ] in
                let mks = if mk_s = "-" then [] else [ parse_term_sexpr mk_s ] in
                let rname = Printf.sprintf "r%d" !ridx in
                incr ridx;
                rules := simple_rule ~locals:rloc ~takes:tks ~makes:mks rname :: !rules)
              else if cmd = "RULEX" then (
                let rloc = int_of_string rest in
                let rtks = ref [] and rrds = ref [] and rmks = ref [] in
                let rtls = ref [] and raps = ref [] and rchks = ref [] in
                let rcut = ref AskAfterTells in
                let rec read_rx () =
                  let rb = String.trim (input_line stdin) in
                  if rb = "REND" then ()
                  else (
                    let rsp = String.index rb ' ' in
                    let rcmd = String.sub rb 0 rsp in
                    let rarg = String.trim (String.sub rb (rsp + 1) (String.length rb - rsp - 1)) in
                    (match rcmd with
                    | "RTAKE" -> rtks := parse_term_sexpr rarg :: !rtks
                    | "RREAD" -> rrds := parse_term_sexpr rarg :: !rrds
                    | "RMAKE" -> rmks := parse_term_sexpr rarg :: !rmks
                    | "RCUT" ->
                        rcut := if rarg = "before" then AskBeforeTells else AskAfterTells
                    | "RTELL" ->
                        let a, b = split_pipe rarg in
                        rtls := (parse_term_sexpr a, parse_term_sexpr b) :: !rtls
                    | "RAPART" ->
                        let a, b = split_pipe rarg in
                        raps := (parse_term_sexpr a, parse_term_sexpr b) :: !raps
                    | "REQ" ->
                        let a, b = split_pipe rarg in
                        rchks := CEqual (parse_term_sexpr a, parse_term_sexpr b) :: !rchks
                    | "RDIFF" ->
                        let a, b = split_pipe rarg in
                        rchks := CDifferent (parse_term_sexpr a, parse_term_sexpr b) :: !rchks
                    | "RLT" ->
                        let a, b = split_pipe rarg in
                        rchks := CLess (parse_term_sexpr a, parse_term_sexpr b) :: !rchks
                    | "RLE" ->
                        let a, b = split_pipe rarg in
                        rchks := CLessEq (parse_term_sexpr a, parse_term_sexpr b) :: !rchks
                    | "RNONE" | "RANY" ->
                        let p = String.index rarg ' ' in
                        let gsp = int_of_string (String.sub rarg 0 p) in
                        let pat = parse_term_sexpr (String.trim (String.sub rarg (p + 1) (String.length rarg - p - 1))) in
                        rchks := (if rcmd = "RNONE" then CNone (gsp, pat) else CAny (gsp, pat)) :: !rchks
                    | "RCOUNT" ->
                        let p1 = String.index rarg ' ' in
                        let gsp = int_of_string (String.sub rarg 0 p1) in
                        let r2 = String.trim (String.sub rarg (p1 + 1) (String.length rarg - p1 - 1)) in
                        let p2 = String.index r2 ' ' in
                        let expected = int_of_string (String.sub r2 0 p2) in
                        let pat = parse_term_sexpr (String.trim (String.sub r2 (p2 + 1) (String.length r2 - p2 - 1))) in
                        rchks := CCount (gsp, pat, expected) :: !rchks
                    | _ -> failwith ("unknown RULEX cmd: " ^ rcmd));
                    read_rx ())
                in
                read_rx ();
                let rname = Printf.sprintf "r%d" !ridx in
                incr ridx;
                rules :=
                  simple_rule ~locals:rloc ~takes:(List.rev !rtks) ~reads:(List.rev !rrds)
                    ~makes:(List.rev !rmks) ~tells:(List.rev !rtls) ~apart:(List.rev !raps)
                    ~checks:(List.rev !rchks) ~ask_cut:!rcut rname
                  :: !rules);
              read_rules ())
          in
          read_rules ();
          let format_labels s =
            let strs =
              List.map
                (fun o ->
                  let l = if o.schema_locals > 0 then o.label else resolve_in_state s o.label in
                  string_of_term l)
                s.occs
              |> List.sort String.compare
            in
            "[" ^ String.concat ", " strs ^ "]"
          in
          if is_outcomes then (
            let allow_rot = !disc = StepSynchronous in
            let states, fin =
              enumerate_maximal ~allow_read_of_taken:allow_rot ~store_mode:!smode
                ?budget:!ob_budget ?max_evals:!ob_max_evals !st (List.rev !rules)
            in
            let outs = List.map format_labels states |> List.sort String.compare in
            Printf.printf "OUTCOMES finished=%d count=%d states=[%s]\n"
              (if fin then 1 else 0) (List.length outs) (String.concat "; " outs))
          else
            (match step_program ~disc:!disc ~store_mode:!smode !st (List.rev !rules) with
            | Some next_st ->
                st := next_st;
                Printf.printf "STEPPED ok=1 occs=%d labels=%s\n" (List.length !st.occs) (format_labels !st)
            | None ->
                Printf.printf "STEPPED ok=0 occs=%d labels=%s\n" (List.length !st.occs) (format_labels !st));
          flush stdout;
          loop ())
        else failwith ("unexpected line: " ^ line)
  in
  loop ()

let () =
  if Array.length Sys.argv > 1 && Sys.argv.(1) = "--oracle" then run_oracle ()
  else
    let verbose = Array.length Sys.argv > 1 && Sys.argv.(1) = "--verbose" in
    run_showcases ~verbose
