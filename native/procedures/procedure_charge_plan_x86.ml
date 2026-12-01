(* Link activation reservation and construction through the native driver. *)
needs "native/procedures/procedure_charge_plan.ml";;
needs "native/procedures/procedure_frame_plan_x86.ml";;

let procedure_charged_seed_images = new_definition
 `procedure_charged_seed_images j =
    if j = 3 then procedure_enter_mc else procedure_frame_plan_images j`;;

let PROCEDURE_CHARGED_SEED_NATIVE_LEAVES = prove
 (`!lpc j. j < 4 ==>
    tisa_leaf_wf (procedure_charged_seed_program j) /\
    tisa_leaf_spec (procedure_charged_seed_program j) (procedure_charged_seed_images j) (lpc j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `(j:num) = 3` THEN
  ASM_REWRITE_TAC[procedure_charged_seed_program;procedure_charged_seed_images;
    PROCEDURE_ENTER_LEAF_WF;PROCEDURE_ENTER_LEAF_SPEC] THEN
  MATCH_MP_TAC PROCEDURE_FRAME_PLAN_NATIVE_LEAVES THEN ASM_ARITH_TAC);;

let procedure_native_charge_driver steps count =
  let image = INST [`procedure_charged_seed_program`,`progs:num->tisa_prog`;
    `procedure_charged_seed_images`,`lmc:num->byte list`;
    steps,`stepl:(int64 list)list`;
    `4`,`nl:num`;count,`ns:num`;`8`,`nbw:num`;`11`,`nctl:num`]
    (SPEC_ALL DRV_CORRECT_FRAME) in
  let _,layout = dest_conj(lhand(concl image)) in
  let leaves = SPEC `lpc:num->num` PROCEDURE_CHARGED_SEED_NATIVE_LEAVES in
  DISCH layout (MP image (CONJ leaves (ASSUME layout)));;

let procedure_native_charge_observation driver rule =
  let layout,ens = dest_imp(concl driver) in
  let head,args = strip_comb ens in
  let model,pre,post,frame = match args with
    | [model;pre;post;frame] -> model,pre,post,frame
    | _ -> failwith "procedure charge driver contract" in
  let state,body = dest_abs post in
  let result = find_term
    (fun tm -> is_exists tm && can (find_term ((=) `drv_sem`)) tm) body in
  let res,result_body = dest_exists result in
  let result_memory = mk_comb(`read memory:x86state->int64->byte`,state) in
  let rule = REWRITE_RULE[LET_DEF;LET_END_DEF]
    (INST [`m0:int64->byte`,`m:int64->byte`;`used0:int64`,`used:int64`;`0`,`i:num`;
      result_memory,`m':int64->byte`;res,`res:int64#num#(int64->byte)#int64`] (SPEC_ALL rule)) in
  let conditions,observed = dest_imp(concl rule) in
  let supplied tm = fst(strip_comb tm) = `drv_sem` || vfree_in state tm ||
    tm = `48 <= val(cfr:int64)` || tm = `val(ctl:int64) + 88 <= 2 EXP 64` ||
    tm = `val(d:int64) + 64 <= 2 EXP 64` in
  let extra = match List.filter (fun tm -> not(supplied tm)) (conjuncts conditions) with
    | [] -> `T`
    | checks -> list_mk_conj checks in
  let returned = mk_exists(res,mk_conj(result_body,observed)) in
  let post' = mk_abs(state,subst [returned,result] body) in
  let goal = mk_imp(mk_conj(layout,extra),list_mk_comb(head,[model;pre;post';frame])) in
  GEN_ALL(REWRITE_RULE[] (prove(goal,
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "driver") (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC post THEN CONJ_TAC THENL
     [X_GEN_TAC state THEN BETA_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN res (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) o check (is_exists o concl)) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC res THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "driver" (REPEAT_TCL CONJUNCTS_THEN (fun th ->
        if fst(strip_comb(concl th)) = `drv_layout` then
          STRIP_ASSUME_TAC(REWRITE_RULE[drv_layout;ARITH_RULE `8 * 11 = 88`] th)
        else ALL_TAC)) THEN
      MP_TAC rule THEN ASM_REWRITE_TAC[];
      USE_THEN "driver" (ACCEPT_TAC o MP driver)])));;

let PROCEDURE_CHARGE_ONLY_X86 =
  let selected = prove
   (`!bw ctl budget cfr i m used res.
      drv_sem (\j. procedure_enter) bw ctl budget cfr [procedure_charge_step] i m used res <=>
      drv_sem procedure_charged_seed_program bw ctl budget cfr [procedure_charge_step] i m used res`,
    REWRITE_TAC[drv_sem;procedure_charged_seed_program;PROCEDURE_CHARGE_STEP_FIELDS;ARITH_EQ]) in
  procedure_native_charge_observation (procedure_native_charge_driver `[procedure_charge_step]` `1`)
    (REWRITE_RULE[selected] PROCEDURE_CHARGE_RUN);;

let PROCEDURE_CHARGED_SEED_X86 =
  let prefix = SPEC `T` PROCEDURE_FRAME_PREFIX_RUN in
  let wellformed =
    REWRITE_RULE[GSYM (REWRITE_CONV[procedure_frame_prefix] `procedure_frame_prefix T`)]
      PROCEDURE_FRAME_SEED_WF in
  procedure_native_charge_observation (procedure_native_charge_driver `procedure_charged_seed_plan` `3`)
    (MP PROCEDURE_CHARGED_SEED_OBSERVED (CONJ prefix wellformed));;
