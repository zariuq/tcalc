(* Recover the compiled call's target and arguments from the native return. *)
needs "native/procedures/procedure_compiled_request.ml";;
needs "native/leaves/procedure_call/procedure_call_join.ml";;

let PROCEDURE_COMPILED_REQUEST_X86 =
  let driver = INST
    [`procedure_linked_bindings bw original procedures request extent`,`bw:num->int64`;
     `CONS (out:int64 list) tail`,`stepl:(int64 list)list`] (SPEC_ALL DRV_CORRECT_FRAME) in
  let driver_conditions,ens = dest_imp(concl driver) in
  let leaves,layout = dest_conj driver_conditions in
  let head,args = strip_comb ens in
  let model,pre,post,frame = match args with
    | [model;pre;post;frame] -> model,pre,post,frame
    | _ -> failwith "procedure call driver contract" in
  let state,body = dest_abs post in
  let result = find_term
    (fun tm -> is_exists tm && can (find_term ((=) `drv_sem`)) tm) body in
  let res,result_body = dest_exists result in
  let memory = mk_comb(`read memory:x86state->int64->byte`,state) in
  let request = REWRITE_RULE[LET_DEF;LET_END_DEF]
    (INST [`m0:int64->byte`,`m:int64->byte`;`used0:int64`,`used:int64`;`0`,`i:num`;
       memory,`m':int64->byte`;res,`res:int64#num#(int64->byte)#int64`]
      (SPEC_ALL PROCEDURE_COMPILED_REQUEST_RETURN)) in
  let conditions,observed = dest_imp(concl request) in
  let follows_from_driver tm = fst(strip_comb tm) = `drv_sem` || vfree_in state tm ||
    mem tm [`48 <= val(cfr:int64)`;`val(d:int64) + 64 <= 2 EXP 64`] in
  let extra = List.filter (fun tm -> not(follows_from_driver tm)) (conjuncts conditions) in
  let marker_bytes = `lmc (val(EL 0 (out:int64 list))) = procedure_call_marker_mc` in
  let other_leaves = `!j. j < nl /\ ~(j = val(EL 0 (out:int64 list))) ==>
     tisa_leaf_wf (progs j) /\ tisa_leaf_spec (progs j) (lmc j) (lpc j)` in
  let returned = mk_exists(res,mk_conj(result_body,observed)) in
  let post' = mk_abs(state,subst [returned,result] body) in
  let goal = mk_imp(list_mk_conj(layout::marker_bytes::other_leaves::extra),
    list_mk_comb(head,[model;pre;post';frame])) in
  GEN_ALL(prove(goal,
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "layout") (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    SUBGOAL_THEN leaves (LABEL_TAC "leaves") THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_CASES_TAC `j = val(EL 0 (out:int64 list))` THENL
       [ASM_REWRITE_TAC[PROCEDURE_CALL_MARKER_LEAF_WF;PROCEDURE_CALL_MARKER_LEAF_SPEC];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC post THEN CONJ_TAC THENL
     [X_GEN_TAC state THEN BETA_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN res (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) o check (is_exists o concl)) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC res THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "layout" (REPEAT_TCL CONJUNCTS_THEN (fun th ->
        if fst(strip_comb(concl th)) = `drv_layout` then STRIP_ASSUME_TAC(REWRITE_RULE[drv_layout] th)
        else ALL_TAC)) THEN
      MP_TAC request THEN ASM_REWRITE_TAC[];
      USE_THEN "leaves" (fun th -> USE_THEN "layout" (fun layout_proof ->
        ACCEPT_TAC(MP driver (CONJ th layout_proof))))]));;
