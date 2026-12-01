(* A non-firing callee pops its waiting caller and forwards its outcome. *)
needs "native/procedures/procedure_work_controls.ml";;
needs "native/procedures/procedure_cursor.ml";;
needs "native/procedures/procedure_step_compile.ml";;

let PROCEDURE_UNWIND_SUSPENDED = prove
 (`!program pid clause position cw args m ctl nctl catalog table original procedures out
     call_tag fn b cap stack (s:A) used k pay.
    let st = EL position (EL clause (EL pid program)) in
    position < LENGTH(EL clause (EL pid program)) /\ 7 < nctl /\ ~(k = 1) /\
    procedure_compile_step catalog table original procedures st = SOME out /\
    procedure_work_waiting m ctl nctl cw (val(EL 17 st))
    ==> procedure_controller_step call_tag fn program b cap (ProcedureReturn k pay)
          (CONS (procedure_cursor_frame program pid clause position cw args) stack) s used =
        SOME(ProcedureReturn (procedure_call_outcome k)
          (if val(EL 17 out) = 7 then pay else val(drv_word m (procedure_control_word ctl 7))),
          stack,s,used)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `st = EL position (EL clause (EL pid program)):int64 list` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let fields = MATCH_MP PROCEDURE_COMPILE_FIELDS
    (ASSUME `procedure_compile_step catalog table original procedures st = SOME out`) in
  ASSUME_TAC(REWRITE_RULE[ARITH_RULE `10 <= 17 /\ 17 < 18`] (SPEC `17` (CONJUNCT2 fields))) THEN
  SUBGOAL_THEN `~(procedure_call_outcome k = 0) /\ ~(procedure_call_outcome k = 1)` STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `(k:num) = 0` THEN ASM_REWRITE_TAC[procedure_call_outcome;ARITH_EQ];ALL_TAC] THEN
  ASM_SIMP_TAC[procedure_controller_step;PROCEDURE_CURSOR_AFTER_OTHER;procedure_set] THEN
  ASM_CASES_TAC `val(EL 17 (st:int64 list)) = 7` THEN ASM_REWRITE_TAC[EQ_SYM_EQ] THEN
  MP_TAC(SPEC `7` (CONJUNCT2(REWRITE_RULE[procedure_work_waiting]
    (ASSUME `procedure_work_waiting m ctl nctl cw (val(EL 17 (st:int64 list)))`)))) THEN
  ASM_SIMP_TAC[TISA_VAL_WORD_EXACT;EQ_SYM_EQ]);;
