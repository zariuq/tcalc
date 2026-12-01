(* The returned work frame is read from the exact linked driver's memory. *)
needs "native/procedures/procedure_frame_plan_x86.ml";;
needs "native/procedures/procedure_frame_install.ml";;

let PROCEDURE_FRAME_PLAN_EXECUTION_READBACK =
  let driver = SPEC_ALL PROCEDURE_FRAME_PLAN_DRIVER_X86 in
  let layout,ens = dest_imp(concl driver) in
  let head,args = strip_comb ens in
  let model,pre,post,frame = match args with
    | [model;pre;post;frame] -> model,pre,post,frame
    | _ -> failwith "procedure frame driver contract" in
  let state,body = dest_abs post in
  let result = find_term
    (fun tm -> is_exists tm && can (find_term ((=) `drv_sem`)) tm) body in
  let res,result_body = dest_exists result in
  let result_memory = mk_comb(`read memory:x86state->int64->byte`,state) in
  let readback = SPEC_ALL(MP (SPEC `is_seed:bool` PROCEDURE_FRAME_PLAN_RETURN_READBACK)
    (SPEC `is_seed:bool` PROCEDURE_FRAME_PREFIX_RUN)) in
  let readback = INST [`m0:int64->byte`,`m:int64->byte`;`used0:int64`,`used:int64`;
      result_memory,`m':int64->byte`;res,`res:int64#num#(int64->byte)#int64`] readback in
  let _,observed = dest_imp(concl readback) in
  let ranges = `procedure_frame_plan_ranges bw ctl cfr /\ drv_apart (bw 2) (val(bw 3)) d 64` in
  let returned = mk_exists(res,mk_conj(result_body,observed)) in
  let post' = mk_abs(state,subst [returned,result] body) in
  let goal = mk_imp(mk_conj(layout,ranges),list_mk_comb(head,[model;pre;post';frame])) in
  GEN_ALL(prove(goal,
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "driver") (CONJUNCTS_THEN ASSUME_TAC)) THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC post THEN CONJ_TAC THENL
     [X_GEN_TAC state THEN BETA_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN res (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) o check (is_exists o concl)) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC res THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "driver" (REPEAT_TCL CONJUNCTS_THEN (fun th ->
        if fst(strip_comb(concl th)) = `drv_layout` then
          ASSUME_TAC(find (fun fact -> concl fact = `val(d:int64) + 64 <= 2 EXP 64`)
            (CONJUNCTS(REWRITE_RULE[drv_layout] th)))
        else ALL_TAC)) THEN
      MP_TAC readback THEN ASM_REWRITE_TAC[];
      USE_THEN "driver" (ACCEPT_TAC o MP driver)]));;
