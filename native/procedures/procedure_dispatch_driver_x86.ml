(* The exact driver call writes the dispatch action into a private control word. *)
needs "native/procedures/procedure_dispatch_driver.ml";;
needs "native/leaves/procedure_dispatch/procedure_dispatch_join.ml";;

let PROCEDURE_DISPATCH_PLAN_X86 =
  let driver = INST [`(\j:num. procedure_dispatch)`,`progs:num->tisa_prog`;
    `(\j:num. procedure_dispatch_mc)`,`lmc:num->byte list`;
    `[procedure_dispatch_step]`,`stepl:(int64 list)list`;
    `1`,`nl:num`;`1`,`ns:num`;`6`,`nbw:num`;`3`,`nctl:num`]
    (SPEC_ALL DRV_CORRECT_FRAME) in
  let driver_conditions,ens = dest_imp(concl driver) in
  let leaves,layout = dest_conj driver_conditions in
  let leaves = prove(leaves,REWRITE_TAC[PROCEDURE_DISPATCH_LEAF_WF;PROCEDURE_DISPATCH_LEAF_SPEC]) in
  let driver = DISCH layout (MP driver (CONJ leaves (ASSUME layout))) in
  let head,args = strip_comb ens in
  let model,pre,post,frame = match args with
    | [model;pre;post;frame] -> model,pre,post,frame
    | _ -> failwith "procedure dispatch driver contract" in
  let state,body = dest_abs post in
  let result = find_term
    (fun tm -> is_exists tm && can (find_term ((=) `drv_sem`)) tm) body in
  let res,result_body = dest_exists result in
  let memory = mk_comb(`read memory:x86state->int64->byte`,state) in
  let observation = INST [`m0:int64->byte`,`m:int64->byte`;`used0:int64`,`used:int64`;
       memory,`m':int64->byte`;res,`res:int64#num#(int64->byte)#int64`]
      (SPEC_ALL PROCEDURE_DISPATCH_PLAN_RETURN) in
  let observed = snd(dest_imp(concl observation)) in
  let post' = mk_abs(state,subst [mk_exists(res,mk_conj(result_body,observed)),result] body) in
  let goal = mk_imp(mk_conj(layout,`procedure_dispatch_ranges bw cfr`),list_mk_comb(head,[model;pre;post';frame])) in
  GEN_ALL(prove(goal,
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "layout") ASSUME_TAC) THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC post THEN CONJ_TAC THENL
     [X_GEN_TAC state THEN BETA_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN res (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) o check (is_exists o concl)) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC res THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "layout" (REPEAT_TCL CONJUNCTS_THEN (fun th ->
        if fst(strip_comb(concl th)) = `drv_layout` then
          STRIP_ASSUME_TAC(REWRITE_RULE[drv_layout;ARITH_RULE `8 * 3 = 24`] th)
        else ALL_TAC)) THEN
      MP_TAC observation THEN ASM_REWRITE_TAC[];
      USE_THEN "layout" (ACCEPT_TAC o MP driver)]));;
