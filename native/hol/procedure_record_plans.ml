(* The EQ_MP and TRANS plans through the bounded procedure semantics. *)
needs "native/hol/procedure_hyps_union.ml";;
needs "native/hol/recipes_binary_plans.ml";;

let PROCEDURE_RECIPE_EXEC = prove
 (`!L P budget cap depth plan i cw (ns:nstate) stk used k position cw' ns' used'.
     procedure_recipe_leaves L stk /\ k <= 1 /\
     procedure_exec 32 L P budget cap depth plan i cw ns used (k,position,cw',ns',used')
     ==> rc_exec P plan i (cw,ns,stk) (k,position,(cw',ns',stk))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun premises ->
    let projection = CONJUNCT1(SPEC `stk:num list` PROCEDURE_RECIPE_PROJECTION) in
    let step = MATCH_MP projection (CONJUNCT2(CONJUNCT2 premises)) in
    let evidence = CONJ (CONJUNCT1 premises) (CONJUNCT1(CONJUNCT2 premises)) in
    ACCEPT_TAC(MP (REWRITE_RULE[FST;SND] step) evidence)));;

(* Keep the guards from the existing plan theorem. The procedure's resource
   exits are outside its comparison of a fired plan and a refused guard. *)
let procedure_record_plan theorem =
  let raw = REWRITE_RULE[PROCEDURE_UNION_TABLE]
    (INST [`procedure_hyps_union_program`,`P:(((int64 list)list)list)list`;
           `stk:num list`,`stk':num list`] (SPEC_ALL theorem)) in
  let premises,post = dest_imp(concl raw) in
  let assumptions = CONJUNCTS(ASSUME premises) |> map concl in
  let run = find (is_const_app "rc_exec") assumptions in
  let program,plan,index,before,after = match snd(strip_comb run) with
    | [program;plan;index;before;after] -> program,plan,index,before,after
    | _ -> failwith "recipe execution" in
  let cw,incoming = dest_pair before in
  let ns,stk = dest_pair incoming in
  let status,outcome = dest_pair after in
  let position,following = dest_pair outcome in
  let cw',outgoing = dest_pair following in
  let ns',_ = dest_pair outgoing in
  let result = mk_pair(status,mk_pair(position,mk_pair(cw',mk_pair(ns',`used':num`)))) in
  let leaf = `L:num->int64 list->(num->num)->nstate->num->num->num->nstate->num->bool` in
  let agrees = list_mk_icomb "procedure_recipe_leaves" [leaf;stk] in
  let complete = mk_binop `(<=):num->num->bool` status `1` in
  let bounded = list_mk_icomb "procedure_exec"
    [`32`;leaf;program;`budget:num`;`cap:num`;`depth:num`;plan;index;cw;ns;`used:num`;result] in
  let hypotheses = filter (fun tm -> tm <> run) assumptions @ [agrees;complete;bounded] in
  GEN_ALL(prove(mk_imp(list_mk_conj hypotheses,post),
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    let executed = MATCH_MP PROCEDURE_RECIPE_EXEC (end_itlist CONJ(map ASSUME [agrees;complete;bounded])) in
    let witnessed tm = if tm = run then executed else ASSUME tm in
    ACCEPT_TAC(MP raw (end_itlist CONJ(map witnessed assumptions)))));;

let PROCEDURE_EQMP = procedure_record_plan RC_EQMP;;
let PROCEDURE_TRANS = procedure_record_plan RC_TRANS;;
