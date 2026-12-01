(* Link the two continuation writes to the driver's and writer's images. *)
needs "native/procedures/procedure_resume_plan.ml";;
needs "native/hol/put_word_frame_join.ml";;

let PROCEDURE_RESUME_DRIVER_X86 =
  let driver = INST [`(\j:num. put_word)`,`progs:num->tisa_prog`;
    `(\j:num. put_word_mc)`,`lmc:num->byte list`;
    `procedure_resume_plan`,`stepl:(int64 list)list`;
    `1`,`nl:num`;`2`,`ns:num`;`6`,`nbw:num`;`8`,`nctl:num`]
    (SPEC_ALL DRV_CORRECT_FRAME) in
  let _,layout = dest_conj(lhand(concl driver)) in
  let leaves = prove(fst(dest_conj(lhand(concl driver))),
    REWRITE_TAC[PUT_WORD_LEAF_WF;PUT_WORD_FRAME_LEAF_SPEC]) in
  GEN_ALL(DISCH layout (MP driver (CONJ leaves (ASSUME layout))));;

let PROCEDURE_RESUME_CONTINUATION_X86 =
  let driver = SPEC_ALL PROCEDURE_RESUME_DRIVER_X86 in
  let layout,ens = dest_imp(concl driver) in
  let head,args = strip_comb ens in
  let model,pre,post,frame = match args with
    | [model;pre;post;frame] -> model,pre,post,frame
    | _ -> failwith "procedure resume driver contract" in
  let state,body = dest_abs post in
  let result = find_term
    (fun tm -> is_exists tm && can (find_term ((=) `drv_sem`)) tm) body in
  let res,result_body = dest_exists result in
  let memory = mk_comb(`read memory:x86state->int64->byte`,state) in
  let instantiate th = REWRITE_RULE[LET_DEF;LET_END_DEF]
    (INST [`m0:int64->byte`,`m:int64->byte`;`used0:int64`,`used:int64`;
       memory,`m':int64->byte`;res,`res:int64#num#(int64->byte)#int64`] (SPEC_ALL th)) in
  let continuation = instantiate PROCEDURE_RESUME_CONTINUATION in
  let stack = instantiate PROCEDURE_RESUME_STACK_KEPT in
  let conditions,observed = dest_imp(concl continuation) in
  let stack_conditions,kept = dest_imp(concl stack) in
  let follows_from_driver tm = fst(strip_comb tm) = `drv_sem` || vfree_in state tm ||
    mem tm [`val(d:int64) + 64 <= 2 EXP 64`;`48 <= val(cfr:int64)`;`val(ctl:int64) + 64 <= 2 EXP 64`] in
  let extra = list_mk_conj (List.filter (fun tm -> not(follows_from_driver tm))
    (setify(conjuncts conditions @ conjuncts stack_conditions))) in
  let returned = mk_exists(res,list_mk_conj[result_body;observed;kept]) in
  let post' = mk_abs(state,subst [returned,result] body) in
  let goal = mk_imp(mk_conj(layout,extra),list_mk_comb(head,[model;pre;post';frame])) in
  GEN_ALL(prove(goal,
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "driver") (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC post THEN CONJ_TAC THENL
     [X_GEN_TAC state THEN BETA_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN res (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) o check (is_exists o concl)) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC res THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "driver" (REPEAT_TCL CONJUNCTS_THEN (fun th ->
        if fst(strip_comb(concl th)) = `drv_layout` then
          STRIP_ASSUME_TAC(REWRITE_RULE[drv_layout;ARITH_RULE `8 * 8 = 64`] th)
        else ALL_TAC)) THEN
      CONJ_TAC THENL [MP_TAC continuation THEN ASM_REWRITE_TAC[];MP_TAC stack THEN ASM_REWRITE_TAC[]];
      USE_THEN "driver" (ACCEPT_TAC o MP driver)]));;
