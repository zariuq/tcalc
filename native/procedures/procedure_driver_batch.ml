(* Extend single-step observations to a borrowed clause prefix. *)
needs "native/procedures/procedure_eval.ml";;
needs "native/procedures/procedure_step_compile.ml";;
needs "native/driver/driver.ml";;
needs "native/driver/driver_seq.ml";;

let PROCEDURE_EVAL_EXEC_APPEND = prove
 (`!first rest call_tag fn invoke b i cw (s:A) used.
    procedure_eval_exec call_tag fn invoke b (APPEND first rest) i cw s used =
      let r = procedure_eval_exec call_tag fn invoke b first i cw s used in
      if FST r = 1 then
        procedure_eval_exec call_tag fn invoke b rest (FST(SND r)) (FST(SND(SND r)))
          (FST(SND(SND(SND r)))) (SND(SND(SND(SND r))))
      else r`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[APPEND;procedure_eval_exec;LET_DEF;LET_END_DEF;FST;SND;ARITH_EQ] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;FST;SND;ARITH_EQ]));;

let procedure_driver_observes = new_definition
 `procedure_driver_observes R (raw:int64#num#(int64->byte)#int64) (r:num#num#(num->num)#A#num) <=>
    val(FST raw) = FST r /\ FST(SND raw) = FST(SND r) /\
    val(SND(SND(SND raw))) = SND(SND(SND(SND r))) /\
    R (FST(SND(SND raw))) (FST(SND(SND r))) (FST(SND(SND(SND r))))`;;

let PROCEDURE_DRIVER_PRIMITIVE_BATCH = prove
 (`!src catalog table original procedures fn invoke R progs bw ctl budget cfr native.
    ALL2 (\st out. val(EL 0 st) < procedure_catalog_call_tag catalog /\
                    procedure_compile_step catalog table original procedures st = SOME out) src native /\
    (!st out i m cw (s:A) used raw.
       val(EL 0 st) < procedure_catalog_call_tag catalog /\
       procedure_compile_step catalog table original procedures st = SOME out /\
       R m cw s /\ drv_sem progs bw ctl budget cfr [out] i m used raw
       ==> procedure_driver_observes R raw
           (procedure_eval_exec (procedure_catalog_call_tag catalog) fn invoke
             (val budget) [st] i cw s (val used)))
    ==> !i m cw s used raw. R m cw s /\ drv_sem progs bw ctl budget cfr native i m used raw
       ==> procedure_driver_observes R raw
           (procedure_eval_exec (procedure_catalog_call_tag catalog) fn invoke
             (val budget) src i cw s (val used))`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `code:int64 list` (X_CHOOSE_THEN `codes:(int64 list)list` SUBST1_TAC))
    (ISPEC `native:(int64 list)list` list_CASES) THEN REWRITE_TAC[ALL2] THENL
   [DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[drv_sem] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[procedure_driver_observes;procedure_eval_exec;FST;SND] THEN
    CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) (LABEL_TAC "step")) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "native")) THEN
  let append = REWRITE_RULE[APPEND] (SPECL [`[h:int64 list]`;`t:(int64 list)list`] PROCEDURE_EVAL_EXEC_APPEND) in
  ONCE_REWRITE_TAC[append] THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  USE_THEN "native" (MP_TAC o ONCE_REWRITE_RULE[GSYM(REWRITE_CONV[APPEND]
    `APPEND [code:int64 list] (codes:(int64 list)list)`)]) THEN
  REWRITE_TAC[DRV_SEM_APPEND] THEN
  DISCH_THEN(X_CHOOSE_THEN `first:int64#num#(int64->byte)#int64`
    (CONJUNCTS_THEN2 (LABEL_TAC "native_step") (LABEL_TAC "native_tail"))) THEN
  ABBREV_TAC `single = procedure_eval_exec (procedure_catalog_call_tag catalog) fn invoke
    (val(budget:int64)) [h] i cw (s:A) (val(used:int64))` THEN
  SUBGOAL_THEN `procedure_driver_observes R first (single:num#num#(num->num)#A#num)`
    (fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC(REWRITE_RULE[procedure_driver_observes] th)) THENL
   [EXPAND_TAC "single" THEN USE_THEN "step" (fun leaf -> USE_THEN "native_step" (fun run ->
      let premises = end_itlist CONJ
        [ASSUME `val(EL 0 (h:int64 list)) < procedure_catalog_call_tag catalog`;
         ASSUME `procedure_compile_step catalog table original procedures h = SOME code`;
         ASSUME `(R:(int64->byte)->(num->num)->A->bool) m cw s`; run] in
      ACCEPT_TAC(MATCH_MP leaf premises)));
    ALL_TAC] THEN
  let logical_fired = `FST(single:num#num#(num->num)#A#num) = 1` in
  SUBGOAL_THEN `(FST(first:int64#num#(int64->byte)#int64) = word 1 <=>
                 FST(single:num#num#(num->num)#A#num) = 1)` (LABEL_TAC "status") THENL
   [REWRITE_TAC[GSYM VAL_EQ] THEN CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC logical_fired THENL
   [USE_THEN "status" (fun status ->
      let fired = EQ_MP (SYM status) (ASSUME logical_fired) in
      USE_THEN "native_step" (fun th ->
        let native_index = REWRITE_RULE[LENGTH] (MATCH_MP DRV_SEM_FIRED_INDEX (CONJ th fired)) in
        let observed_index = ASSUME `FST(SND(first:int64#num#(int64->byte)#int64)) =
          FST(SND(single:num#num#(num->num)#A#num))` in
        let next_index = TRANS (SYM native_index) observed_index in
        REMOVE_THEN "native_tail" (ASSUME_TAC o REWRITE_RULE[fired;LENGTH;next_index]))) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`catalog:native_operation list`;`table:native_operation list`;
      `original:num`;`procedures:num`;`fn:num->int64 list->(num->num)->A->num->num#num#A#num`;
      `invoke:num->num list->A->num->num#num#A#num`;
      `R:(int64->byte)->(num->num)->A->bool`;`progs:num->tisa_prog`;`bw:num->int64`;
      `ctl:int64`;`budget:int64`;`cfr:int64`;`codes:(int64 list)list`] o
      check (fun th -> is_forall(concl th) && can (find_term (fun tm ->
        is_const tm && fst(dest_const tm) = "ALL2")) (lhand(snd(strip_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`FST(SND(single:num#num#(num->num)#A#num))`;
      `FST(SND(SND(first:int64#num#(int64->byte)#int64)))`;
      `FST(SND(SND(single:num#num#(num->num)#A#num)))`;
      `FST(SND(SND(SND(single:num#num#(num->num)#A#num))))`;
      `SND(SND(SND(first:int64#num#(int64->byte)#int64)))`;
      `raw:int64#num#(int64->byte)#int64`]) THEN ASM_REWRITE_TAC[];
    USE_THEN "status" (fun status ->
      let stopped = REWRITE_RULE[ASSUME(mk_neg logical_fired)] status in
      REMOVE_THEN "native_tail" (SUBST1_TAC o REWRITE_RULE[stopped])) THEN
    ASM_REWRITE_TAC[]]);;

(* Keep the actual driver return, including its memory and ABI guarantees. *)
let PROCEDURE_DRIVER_PRIMITIVE_BATCH_X86 =
  let driver = SPEC_ALL DRV_CORRECT_FRAME in
  let layout,ens = dest_imp(concl driver) in
  let head,args = strip_comb ens in
  let model,pre,post,frame = match args with
    | [model;pre;post;frame] -> model,pre,post,frame
    | _ -> failwith "primitive batch driver contract" in
  let state,body = dest_abs post in
  let witness = find_term
    (fun tm -> is_exists tm && can (find_term ((=) `drv_sem`)) tm) body in
  let raw,facts = dest_exists witness in
  let batch = SPECL [`src:(int64 list)list`;`catalog:native_operation list`;
    `table:native_operation list`;`original:num`;`procedures:num`;
    `fn:num->int64 list->(num->num)->A->num->num#num#A#num`;
    `invoke:num->num list->A->num->num#num#A#num`;
    `R:(int64->byte)->(num->num)->A->bool`;`progs:num->tisa_prog`;`bw:num->int64`;
    `ctl:int64`;`budget:int64`;`cfr:int64`;`stepl:(int64 list)list`]
    PROCEDURE_DRIVER_PRIMITIVE_BATCH in
  let laws = lhand(concl batch) in
  let execution = SPECL [`0`;`m0:int64->byte`;`cw:num->num`;`s0:A`;`used0:int64`;raw]
    (UNDISCH batch) in
  let relation,run = dest_conj(lhand(concl execution)) in
  let observed = rand(concl execution) in
  let post' = mk_abs(state,subst [mk_exists(raw,mk_conj(facts,observed)),witness] body) in
  let goal = mk_imp(list_mk_conj[layout;laws;relation],list_mk_comb(head,[model;pre;post';frame])) in
  GEN_ALL(prove(goal,
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "layout")
      (CONJUNCTS_THEN2 (LABEL_TAC "laws") ASSUME_TAC)) THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC post THEN CONJ_TAC THENL
     [X_GEN_TAC state THEN BETA_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN raw (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) o check (is_exists o concl)) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC raw THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "laws" (fun th -> ACCEPT_TAC(PROVE_HYP th
        (MP execution (CONJ (ASSUME relation) (ASSUME run)))));
      USE_THEN "layout" (ACCEPT_TAC o MP driver)]));;
