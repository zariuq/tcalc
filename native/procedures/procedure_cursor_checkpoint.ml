(* Record the driver's stopping step before a caller becomes suspended. *)
needs "native/procedures/procedure_resume_plan.ml";;

let procedure_cursor_checkpoint_plan = new_definition
 `procedure_cursor_checkpoint_plan = [procedure_resume_step T]`;;

let PROCEDURE_CURSOR_CHECKPOINT_RUN = prove
 (`!bw ctl budget cfr m used n res.
    drv_sem (\j. put_word) bw ctl budget cfr procedure_cursor_checkpoint_plan 0 m used res /\
    procedure_resume_ranges bw ctl cfr n /\ procedure_resume_inputs m ctl n
    ==> if val budget < val used then res = (word 3,0,m,used)
        else FST res = word 1 /\ FST(SND res) = 1 /\ SND(SND(SND res)) = used /\
             procedure_activation_read (FST(SND(SND res))) (bw 0) n =
             procedure_activation_read
               (write (bytes64(procedure_control_word (bw 0) (val(drv_cw ctl m (word 2)))))
                  (drv_cw ctl m (word 3)) m) (bw 0) n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_cursor_checkpoint_plan;drv_sem] THEN BETA_TAC THEN
  ASM_CASES_TAC `val(budget:int64) < val(used:int64)` THENL
   [ASM_REWRITE_TAC[] THEN MESON_TAC[];ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `t:tisa_state` (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "end")))))))
    (CONJUNCTS_THEN ASSUME_TAC)) THEN
  MP_TAC(SPECL [`T`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `m:int64->byte`;`used:int64`;`t:tisa_state`;`k:num`;`u:tisa_state`;`n:num`] PROCEDURE_RESUME_STEP_RUN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "end" MP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[FST;SND]);;

let PROCEDURE_CURSOR_CHECKPOINT_VIEW = prove
 (`!m m' base h n.
    procedure_activation_read m' base (h + n) = procedure_activation_read m base (h + n)
    ==> procedure_activation_read m' base h = procedure_activation_read m base h /\
        procedure_activation_read m' (procedure_control_word base h) n =
        procedure_activation_read m (procedure_control_word base h) n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PROCEDURE_ACTIVATION_READ_APPEND] THEN DISCH_TAC THEN
  let length = prove (`!m base n. LENGTH(procedure_activation_read m base n) = n`,
    REWRITE_TAC[procedure_activation_read;LENGTH_LIST_OF_SEQ]) in
  SUBGOAL_THEN `procedure_activation_read m' base h = procedure_activation_read m base h` ASSUME_TAC THENL
   [REWRITE_TAC[LIST_EQ;length] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `EL (i:num):num list->num`) THEN
    ASM_SIMP_TAC[EL_APPEND;length];
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[APPEND_LCANCEL]]);;

let PROCEDURE_CALL_POSITION_SAVED = prove
 (`!bw ctl budget cfr m used res d plan m' nctl pid clause prior pos args.
    let h = native_abi_ProcedureActivationHeaderWords in
    let base = bw 0 in
    let n = h + nctl in
    drv_sem (\j. put_word) bw ctl budget cfr procedure_cursor_checkpoint_plan 0 m used res /\
    procedure_resume_ranges bw ctl cfr n /\ procedure_resume_inputs m ctl n /\
    val d + 64 <= 2 EXP 64 /\ drv_apart base (8 * n) d 64 /\
    (!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a) /\
    procedure_work_header m base pid clause prior args /\ pos < 2 EXP 64 /\
    drv_cw ctl m (word 2) = word native_abi_ProcedureActivation_position /\
    drv_cw ctl m (word 3) = word pos
    ==> if val budget < val used then res = (word 3,0,m,used) /\
          procedure_activation_read m' base n = procedure_activation_read m base n
        else FST res = word 1 /\ FST(SND res) = 1 /\ SND(SND(SND res)) = used /\
          procedure_work_header m' base pid clause pos args /\
          procedure_activation_read m' (procedure_control_word base h) nctl =
          procedure_activation_read m (procedure_control_word base h) nctl`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `n = native_abi_ProcedureActivationHeaderWords + nctl` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let result = `res:int64#num#(int64->byte)#int64` in
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`cfr:int64`;`n:num`;`d:int64`;`plan:int64`;
    result;`m':int64->byte`] PROCEDURE_RESUME_RETURN_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`m:int64->byte`;`used:int64`;
    `n:num`;result] PROCEDURE_CURSOR_CHECKPOINT_RUN) THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `val(budget:int64) < val(used:int64)` THENL
   [ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[FST;SND];
    ASM_REWRITE_TAC[NATIVE_ABI_ProcedureActivation_position;VAL_WORD;DIMINDEX_64;
      ARITH_RULE `2 MOD 2 EXP 64 = 2`]] THEN
  ABBREV_TAC `header_slot = procedure_control_word (bw 0) 2` THEN
  ABBREV_TAC `patched = write (bytes64 header_slot) (word pos:int64) m` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `procedure_activation_read m' (bw 0) n = procedure_activation_read patched (bw 0) n`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`patched:int64->byte`;`m':int64->byte`;`bw 0:int64`;
    `native_abi_ProcedureActivationHeaderWords`;`nctl:num`] PROCEDURE_CURSOR_CHECKPOINT_VIEW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[procedure_resume_ranges] (ASSUME `procedure_resume_ranges bw ctl cfr n`)) THEN
  SUBGOAL_THEN `val(bw 0:int64) + 8 * native_abi_ProcedureActivationHeaderWords < 2 EXP 64` ASSUME_TAC THENL
   [UNDISCH_TAC `native_abi_ProcedureActivationHeaderWords + nctl = n` THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`m:int64->byte`;`bw 0:int64`;`pid:num`;`clause:num`;`prior:num`;`args:num list`;`pos:num`]
    PROCEDURE_HEADER_POSITION_WRITE) THEN
  ASM_REWRITE_TAC[NATIVE_ABI_ProcedureActivation_position;procedure_work_header] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[procedure_work_header] THEN
  EXPAND_TAC "patched" THEN MATCH_MP_TAC PROCEDURE_ACTIVATION_READ_WRITE_APART THEN
  SUBGOAL_THEN `val(procedure_control_word (bw 0) native_abi_ProcedureActivationHeaderWords) =
                val(bw 0:int64) + 8 * native_abi_ProcedureActivationHeaderWords /\
                val(header_slot:int64) = val(bw 0:int64) + 16` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "header_slot" THEN REWRITE_TAC[procedure_control_word;ARITH_RULE `8 * 2 = 16`] THEN
    CONJ_TAC THEN MATCH_MP_TAC TISA_VAL_OFFSET THEN
    UNDISCH_TAC `val(bw 0:int64) + 8 * native_abi_ProcedureActivationHeaderWords < 2 EXP 64` THEN
    REWRITE_TAC[NATIVE_ABI_ProcedureActivationHeaderWords] THEN ARITH_TAC;
    ASM_REWRITE_TAC[drv_apart] THEN
    UNDISCH_TAC `native_abi_ProcedureActivationHeaderWords + nctl = n` THEN
    REWRITE_TAC[NATIVE_ABI_ProcedureActivationHeaderWords] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NATIVE_ABI_ProcedureActivationHeaderWords]) THEN ASM_ARITH_TAC]);;
