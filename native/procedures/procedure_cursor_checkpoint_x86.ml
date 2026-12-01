(* The writer records the stopped call position before the next activation. *)
needs "native/procedures/procedure_cursor_checkpoint.ml";;
needs "native/hol/put_word_frame_join.ml";;

let PROCEDURE_DRIVER_STOP_INDEX = prove
 (`!progs bw ctl budget cfr P i m used res.
    drv_sem progs bw ctl budget cfr P i m used res
    ==> i <= FST(SND res) /\ FST(SND res) <= i + LENGTH P /\
        (FST(SND res) = i + LENGTH P <=> FST res = word 1)`,
  REPLICATE_TAC 5 GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[drv_sem;LENGTH;ADD_CLAUSES] THEN REPEAT GEN_TAC THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FST;SND;LE_REFL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[drv_sem;LENGTH] THEN
  ASM_CASES_TAC `val(budget:int64) < val(used:int64)` THENL
   [ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FST;SND] THEN
    CONV_TAC WORD_REDUCE_CONV THEN ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `tc:tisa_state` (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tail"))))))) THEN
  ASM_CASES_TAC `tisa_fword u 18 = word 1` THENL
   [REMOVE_THEN "tail" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i + 1`;`drv_after ctl h u`;`tisa_fword u 21`;
      `res:int64#num#(int64->byte)#int64`] o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[ARITH_RULE `i + SUC n = (i + 1) + n`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REMOVE_THEN "tail" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[FST;SND] THEN ARITH_TAC]);;

let PROCEDURE_DRIVER_STOP_DESCRIPTOR = prove
 (`!progs bw ctl budget cfr P m used res d plan m'.
    drv_sem progs bw ctl budget cfr P 0 m used res /\
    val(plan:int64) + 144 * LENGTH P < 2 EXP 64 /\ val d + 64 <= 2 EXP 64 /\
    48 <= val cfr /\ drv_apart (word_sub cfr (word 48)) 304 d 64 /\
    (!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a)
    ==> drv_word m' (word_add d (word 48)) = SND(SND(SND res)) /\
        val(drv_word m' (word_add d (word 56))) = val plan + 144 * FST(SND res) /\
        FST(SND res) <= LENGTH P /\ (FST(SND res) = LENGTH P <=> FST res = word 1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `P:(int64 list)list`;`0`;`m:int64->byte`;`used:int64`;
    `res:int64#num#(int64->byte)#int64`] PROCEDURE_DRIVER_STOP_INDEX) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `drv_word m' (word_add d (word 48)) = drv_word (drv_final d plan res) (word_add d (word 48)) /\
    drv_word m' (word_add d (word 56)) = drv_word (drv_final d plan res) (word_add d (word 56))`
   STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ZINIT_DESCRIPTOR_AGREE THEN EXISTS_TAC `cfr:int64` THEN
    ASM_REWRITE_TAC[ARITH_RULE `48 + 8 <= 64 /\ 56 + 8 <= 64`];ALL_TAC] THEN
  ASM_SIMP_TAC[ZINIT_FINAL_FIELDS] THEN MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC);;

let PROCEDURE_CALL_POSITION_X86 =
  let driver = INST [`(\j:num. put_word)`,`progs:num->tisa_prog`;
    `(\j:num. put_word_mc)`,`lmc:num->byte list`;
    `procedure_cursor_checkpoint_plan`,`stepl:(int64 list)list`;
    `1`,`nl:num`;`1`,`ns:num`;`6`,`nbw:num`;`8`,`nctl:num`]
    (SPEC_ALL DRV_CORRECT_FRAME) in
  let driver_conditions,ens = dest_imp(concl driver) in
  let leaves,layout = dest_conj driver_conditions in
  let leaves = prove(leaves,REWRITE_TAC[PUT_WORD_LEAF_WF;PUT_WORD_FRAME_LEAF_SPEC]) in
  let driver = DISCH layout (MP driver (CONJ leaves (ASSUME layout))) in
  let head,args = strip_comb ens in
  let model,pre,post,frame = match args with
    | [model;pre;post;frame] -> model,pre,post,frame
    | _ -> failwith "procedure cursor writer contract" in
  let state,body = dest_abs post in
  let result = find_term
    (fun tm -> is_exists tm && can (find_term ((=) `drv_sem`)) tm) body in
  let res,result_body = dest_exists result in
  let memory = mk_comb(`read memory:x86state->int64->byte`,state) in
  let checkpoint = REWRITE_RULE[LET_DEF;LET_END_DEF]
    (INST [`m0:int64->byte`,`m:int64->byte`;`used0:int64`,`used:int64`;
       memory,`m':int64->byte`;res,`res:int64#num#(int64->byte)#int64`]
      (SPEC_ALL PROCEDURE_CALL_POSITION_SAVED)) in
  let conditions,observed = dest_imp(concl checkpoint) in
  let follows_from_driver tm = fst(strip_comb tm) = `drv_sem` || vfree_in state tm ||
    tm = `val(d:int64) + 64 <= 2 EXP 64` in
  let extra = list_mk_conj(List.filter (fun tm -> not(follows_from_driver tm)) (conjuncts conditions)) in
  let returned = mk_exists(res,mk_conj(result_body,observed)) in
  let post' = mk_abs(state,subst [returned,result] body) in
  let goal = mk_imp(mk_conj(layout,extra),list_mk_comb(head,[model;pre;post';frame])) in
  GEN_ALL(prove(goal,
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "layout") (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC post THEN CONJ_TAC THENL
     [X_GEN_TAC state THEN BETA_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN res (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) o check (is_exists o concl)) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC res THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "layout" (REPEAT_TCL CONJUNCTS_THEN (fun th ->
        if fst(strip_comb(concl th)) = `drv_layout` then STRIP_ASSUME_TAC(REWRITE_RULE[drv_layout] th)
        else ALL_TAC)) THEN
      MP_TAC checkpoint THEN ASM_REWRITE_TAC[];
      USE_THEN "layout" (ACCEPT_TAC o MP driver)]));;
