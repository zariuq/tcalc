(* The exact driver uses the two preparation images in order. *)
needs "native/procedures/procedure_prepare_clause.ml";;
needs "native/leaves/procedure_locate/procedure_locate_join.ml";;
needs "native/leaves/procedure_drive_prepare/procedure_drive_prepare_join.ml";;

let procedure_prepare_clause_images = new_definition
 `procedure_prepare_clause_images j =
    if j = 0 then procedure_locate_mc else procedure_drive_prepare_mc`;;

let PROCEDURE_PREPARE_CLAUSE_DRIVER =
  let driver = INST [`procedure_prepare_clause_program`,`progs:num->tisa_prog`;
    `procedure_prepare_clause_images`,`lmc:num->byte list`;
    `procedure_prepare_clause_plan`,`stepl:(int64 list)list`;
    `2`,`nl:num`;`2`,`ns:num`;`18`,`nbw:num`;`6`,`nctl:num`]
    (SPEC_ALL DRV_CORRECT_FRAME) in
  let conditions,_ = dest_imp(concl driver) in
  let image_conditions,layout = dest_conj conditions in
  let image_specs = prove(image_conditions,
    CONV_TAC EXPAND_CASES_CONV THEN
    REWRITE_TAC[procedure_prepare_clause_program;procedure_prepare_clause_images] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[PROCEDURE_LOCATE_LEAF_WF;PROCEDURE_LOCATE_LEAF_SPEC;
      PROCEDURE_DRIVE_PREPARE_WF;PROCEDURE_DRIVE_PREPARE_LEAF_SPEC]) in
  DISCH layout (MP driver (CONJ image_specs (ASSUME layout)));;

let PROCEDURE_PREPARE_CLAUSE_PLAN_X86 =
  let driver = PROCEDURE_PREPARE_CLAUSE_DRIVER in
  let layout,ens = dest_imp(concl driver) in
  let head,args = strip_comb ens in
  let model,pre,post,frame = match args with
    | [model;pre;post;frame] -> model,pre,post,frame
    | _ -> failwith "prepare clause driver contract" in
  let state,body = dest_abs post in
  let result = find_term
    (fun tm -> is_exists tm && can (find_term ((=) `drv_sem`)) tm) body in
  let res,result_body = dest_exists result in
  let observed = INST [`0`,`i:num`;`m0:int64->byte`,`m:int64->byte`;
    `used0:int64`,`used:int64`;res,`res:int64#num#(int64->byte)#int64`]
    (REWRITE_RULE[LET_DEF;LET_END_DEF] (SPEC_ALL PROCEDURE_PREPARE_CLAUSE_RUN)) in
  let outcome = snd(dest_imp(concl observed)) in
  let ranges = `procedure_prepare_directory bw m0 dir /\
     drv_apart (word_sub cfr (word 48)) 304 (bw 0) (val(bw 1)) /\
     drv_apart (word_sub cfr (word 48)) 304 (bw 2) (val(bw 3)) /\
     bw 6 = word_add ctl (word 24)` in
  let post' = mk_abs(state,subst[mk_exists(res,mk_conj(result_body,outcome)),result] body) in
  let goal = mk_imp(mk_conj(layout,ranges),list_mk_comb(head,[model;pre;post';frame])) in
  GEN_ALL(prove(goal,
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "layout") (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC post THEN CONJ_TAC THENL
     [X_GEN_TAC state THEN BETA_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN res (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) o check (is_exists o concl)) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC res THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "layout" (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o
        REWRITE_RULE[drv_layout;ARITH_RULE `8 * 6 = 48`] o CONJUNCT1) THEN
      MP_TAC observed THEN ASM_REWRITE_TAC[];
      USE_THEN "layout" (ACCEPT_TAC o MP driver)]));;
