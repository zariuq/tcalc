(* The linked seed plan installs a live callee above preserved callers. *)
needs "native/procedures/procedure_frame_plan_x86.ml";;
needs "native/procedures/procedure_frame_push.ml";;

let PROCEDURE_FRAME_SEED_STACK_X86 =
  let driver = INST [`T`,`is_seed:bool`] (SPEC_ALL PROCEDURE_FRAME_PLAN_DRIVER_X86) in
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
  let prefix = SPEC `T` PROCEDURE_FRAME_PREFIX_RUN in
  let wellformed =
    REWRITE_RULE[GSYM (REWRITE_CONV[procedure_frame_prefix] `procedure_frame_prefix T`)]
      PROCEDURE_FRAME_SEED_WF in
  let observation = REWRITE_RULE[LET_DEF;LET_END_DEF]
    (SPEC_ALL(MP PROCEDURE_FRAME_SEED_STACK (CONJ prefix wellformed))) in
  let instance = [`m0:int64->byte`,`m:int64->byte`;`used0:int64`,`used:int64`;
    res,`res:int64#num#(int64->byte)#int64`] in
  let observation = INST ((result_memory,`m':int64->byte`)::instance) observation in
  let ready = REWRITE_RULE[LET_DEF;LET_END_DEF] (SPEC_ALL(MP PROCEDURE_FRAME_SEED_ENABLED prefix)) in
  let ready = INST ((`0`,`i:num`)::instance) ready in
  let _,observed = dest_imp(concl observation) in
  let prefix_kept,conditional = dest_conj observed in
  let success,installed = dest_imp conditional in
  let conditions =
    `procedure_frame_stack_ranges work extent depth (val(drv_cw ctl m0 (word 8))) bw ctl cfr d /\
     val(used0:int64) <= val(budget:int64) /\ 15 <= val(drv_cw ctl m0 (word 8)) /\
     val(drv_cw ctl m0 (word 8)) <= native_abi_ProcedureFrameLoopCap` in
  let returned = mk_exists(res,list_mk_conj[result_body;success;prefix_kept;installed]) in
  let post' = mk_abs(state,subst [returned,result] body) in
  let goal = mk_imp(mk_conj(layout,conditions),list_mk_comb(head,[model;pre;post';frame])) in
  GEN_ALL(prove(goal,
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "driver") (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC post THEN CONJ_TAC THENL
     [X_GEN_TAC state THEN BETA_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN res (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) o check (is_exists o concl)) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC res THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "driver" (REPEAT_TCL CONJUNCTS_THEN (fun th ->
        if fst(strip_comb(concl th)) = `drv_layout` then
          ASSUME_TAC(find (fun fact -> concl fact = `val(d:int64) + 64 <= 2 EXP 64`)
            (CONJUNCTS(REWRITE_RULE[drv_layout] th)))
        else ALL_TAC)) THEN
      FIRST_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o
        REWRITE_RULE[procedure_frame_stack_ranges;LET_DEF;LET_END_DEF] o
        check (fun th -> fst(strip_comb(concl th)) = `procedure_frame_stack_ranges`)) THEN
      MP_TAC ready THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      MP_TAC observation THEN ASM_REWRITE_TAC[];
      USE_THEN "driver" (ACCEPT_TAC o MP driver)]));;
