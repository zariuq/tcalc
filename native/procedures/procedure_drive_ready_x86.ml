(* A successful native preparation exposes the selected driver input. *)
needs "native/procedures/procedure_drive_return.ml";;
needs "native/leaves/procedure_drive_prepare/procedure_drive_prepare_join.ml";;

let PROCEDURE_DIRECTORY_PREPARE_X86 =
  let image = BETA_RULE PROCEDURE_DRIVE_PREPARE_X86 in
  let image_conditions,ens = dest_imp(concl image) in
  let head,args = strip_comb ens in
  let model,pre,post,frame = match args with
    | [model;pre;post;frame] -> model,pre,post,frame
    | _ -> failwith "prepare driver descriptor image contract" in
  let state,body = dest_abs post in
  let has_run tm = can (find_term ((=) `tisa_run`)) tm in
  let witnessed = find_term (fun tm -> is_exists tm && has_run tm) body in
  let k,rest = dest_exists witnessed in
  let u,run = dest_exists rest in
  let memory = mk_comb(`read memory:x86state->int64->byte`,state) in
  let observation = INST
    [k,`k:num`;u,`u:tisa_state`;memory,`m:int64->byte`;`stackpointer:int64`,`prepare_sp:int64`]
    (SPEC_ALL PROCEDURE_DIRECTORY_PREPARE_RETURN) in
  let conditions,ready = dest_imp(concl observation) in
  let separated = `!r. r < 5 ==> val(tisa_len t r) = 0 \/
      val(tisa_base t r) + val(tisa_len t r) <= val(stackpointer:int64) - 40 \/
      val stackpointer + 8 <= val(tisa_base t r)` in
  let supplied tm = has_run tm || vfree_in state tm || tm = separated ||
                    mem tm (conjuncts image_conditions) in
  let inputs = list_mk_conj(image_conditions::filter (fun tm -> not(supplied tm)) (conjuncts conditions)) in
  let post' = mk_abs(state,subst[mk_exists(k,mk_exists(u,mk_conj(run,ready))),witnessed] body) in
  let goal = mk_imp(inputs,list_mk_comb(head,[model;pre;post';frame])) in
  GEN_ALL(prove(goal,
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "image") (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC post THEN CONJ_TAC THENL
     [X_GEN_TAC state THEN BETA_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN k (X_CHOOSE_THEN u (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) o
        check(fun th -> is_exists(concl th) && has_run(concl th))) THEN
      ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [k;u] THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "image" (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      SUBGOAL_THEN separated ASSUME_TAC THENL
       [CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[tisa_len;tisa_base] THEN
        CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
        MP_TAC observation THEN ASM_REWRITE_TAC[]];
      USE_THEN "image" (ACCEPT_TAC o MP image)]));;
