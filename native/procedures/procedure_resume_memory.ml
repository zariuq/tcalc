(* A successful return publishes the result and advances the saved cursor. *)
needs "native/procedures/procedure_activation_memory.ml";;

let PROCEDURE_ACTIVATION_READ_WRITE_SLOT = prove
 (`!m base n dst (value:int64) j.
    val base + 8 * n < 2 EXP 64 /\ dst < n /\ j < n
    ==> EL j (procedure_activation_read (write (bytes64(procedure_control_word base dst)) value m) base n) =
        if j = dst then val value else EL j (procedure_activation_read m base n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[procedure_activation_read;EL_LIST_OF_SEQ] THEN
  ASM_CASES_TAC `(j:num) = dst` THEN ASM_REWRITE_TAC[DRV_WORD_WRITE_SAME] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC PROCEDURE_CONTROL_WRITE_OTHER THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

let PROCEDURE_HEADER_POSITION_WRITE = prove
 (`!m base pid clause position args next.
    procedure_work_header m base pid clause position args /\
    next < 2 EXP 64 /\ val base + 8 * native_abi_ProcedureActivationHeaderWords < 2 EXP 64
    ==> procedure_work_header
      (write (bytes64(procedure_control_word base native_abi_ProcedureActivation_position)) (word next) m)
      base pid clause next args`,
  let position_word = prove
   (`!pid clause position next args j.
      (if j = 2 then next else EL j (procedure_activation_header pid clause position args)) =
      EL j (procedure_activation_header pid clause next args)`,
    REPEAT GEN_TAC THEN ASM_CASES_TAC `(j:num) < 3` THENL
     [SUBGOAL_THEN `j = 0 \/ j = SUC 0 \/ j = SUC(SUC 0)` MP_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      REWRITE_TAC[procedure_activation_header;APPEND;EL;HD;TL] THEN CONV_TAC NUM_REDUCE_CONV;
      SUBGOAL_THEN `~((j:num) = 2)` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      ASM_REWRITE_TAC[procedure_activation_header;EL_APPEND;LENGTH;
        ARITH_RULE `SUC(SUC(SUC 0)) = 3`]]) in
  let read_length = prove
   (`!m base n. LENGTH(procedure_activation_read m base n) = n`,
    REWRITE_TAC[procedure_activation_read;LENGTH_LIST_OF_SEQ]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_work_header] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_SIMP_TAC[LIST_EQ;read_length;PROCEDURE_ACTIVATION_HEADER_LENGTH] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m:int64->byte`;`base:int64`;`native_abi_ProcedureActivationHeaderWords`;
    `native_abi_ProcedureActivation_position`;`word next:int64`;`j:num`] PROCEDURE_ACTIVATION_READ_WRITE_SLOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[NATIVE_ABI_ProcedureActivation_position;
    NATIVE_ABI_ProcedureActivationHeaderWords;ARITH_RULE `2 < 10`];DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[NATIVE_ABI_ProcedureActivation_position;VAL_WORD;DIMINDEX_64;MOD_LT;position_word]);;

let PROCEDURE_RESUME_PATCH = prove
 (`!program m base pid clause position cw args pay.
    let nctl = procedure_program_control_count program in
    let ctl = procedure_control_word base native_abi_ProcedureActivationHeaderWords in
    let dst = val(EL 17 (EL position (EL clause (EL pid program)))) in
    let patched =
      write (bytes64(procedure_control_word base native_abi_ProcedureActivation_position)) (word(SUC position))
        (write (bytes64(procedure_control_word ctl dst)) (word pay) m) in
    val base + procedure_activation_stride nctl < 2 EXP 64 /\
    SUC position < 2 EXP 64 /\ pay < 2 EXP 64 /\ position < LENGTH(EL clause (EL pid program)) /\
    procedure_work_header m base pid clause position args /\
    procedure_work_waiting m ctl nctl cw dst /\ procedure_controls_supported nctl cw
    ==> procedure_controller_after (procedure_cursor_frame program pid clause position cw args) 1 pay =
        ProcedureRun (procedure_activation_decode program nctl
          (procedure_activation_read patched base (native_abi_ProcedureActivationHeaderWords + nctl)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `nctl = procedure_program_control_count program` THEN
  ABBREV_TAC `ctl = procedure_control_word base native_abi_ProcedureActivationHeaderWords` THEN
  ABBREV_TAC `dst = val(EL 17 (EL position (EL clause (EL pid program)):int64 list))` THEN
  ABBREV_TAC `result_mem = write (bytes64(procedure_control_word ctl dst)) (word pay:int64) (m:int64->byte)` THEN
  ABBREV_TAC `patched = write (bytes64(procedure_control_word base native_abi_ProcedureActivation_position))
              (word(SUC position):int64) (result_mem:int64->byte)` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASSUME_TAC(CONJUNCT1(REWRITE_RULE[procedure_work_waiting]
    (ASSUME `procedure_work_waiting m ctl nctl cw dst`))) THEN
  SUBGOAL_THEN `val(ctl:int64) = val(base:int64) + 80` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `procedure_control_word base native_abi_ProcedureActivationHeaderWords = ctl`);
      procedure_control_word;NATIVE_ABI_ProcedureActivationHeaderWords;ARITH_RULE `8 * 10 = 80`] THEN
    MATCH_MP_TAC TISA_VAL_OFFSET THEN
    UNDISCH_TAC `val(base:int64) + procedure_activation_stride nctl < 2 EXP 64` THEN
    REWRITE_TAC[PROCEDURE_ACTIVATION_STRIDE] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(ctl:int64) + 8 * nctl < 2 EXP 64 /\
                val(base:int64) + 8 * (native_abi_ProcedureActivationHeaderWords + nctl) < 2 EXP 64`
    STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NATIVE_ABI_ProcedureActivationHeaderWords] THEN
    UNDISCH_TAC `val(base:int64) + procedure_activation_stride nctl < 2 EXP 64` THEN
    REWRITE_TAC[PROCEDURE_ACTIVATION_STRIDE] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `procedure_work_header result_mem base pid clause position args` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `write (bytes64(procedure_control_word ctl dst)) (word pay:int64) m = result_mem`);
       procedure_work_header] THEN
    MP_TAC(SPECL [`m:int64->byte`;`base:int64`;`native_abi_ProcedureActivationHeaderWords`;
      `procedure_control_word ctl dst`;`word pay:int64`] PROCEDURE_ACTIVATION_READ_WRITE_APART) THEN
    ANTS_TAC THENL
     [MP_TAC(SPECL [`ctl:int64`;`nctl:num`;`dst:num`] PROCEDURE_CONTROL_ADDRESS) THEN
      ASM_REWRITE_TAC[drv_apart;NATIVE_ABI_ProcedureActivationHeaderWords] THEN ASM_ARITH_TAC;
      MP_TAC(REWRITE_RULE[procedure_work_header] (ASSUME `procedure_work_header m base pid clause position args`)) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `procedure_work_header patched base pid clause (SUC position) args` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME
       `write (bytes64(procedure_control_word base native_abi_ProcedureActivation_position)) (word(SUC position):int64)
          result_mem = patched`)] THEN
    MATCH_MP_TAC(SPECL [`result_mem:int64->byte`;`base:int64`;`pid:num`;`clause:num`;
      `position:num`;`args:num list`;`SUC position`] PROCEDURE_HEADER_POSITION_WRITE) THEN
    ASM_REWRITE_TAC[NATIVE_ABI_ProcedureActivationHeaderWords] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `procedure_work_controls result_mem ctl nctl (procedure_set cw dst pay)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `write (bytes64(procedure_control_word ctl dst)) (word pay:int64) m = result_mem`)] THEN
    MATCH_MP_TAC PROCEDURE_WORK_RETURN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `procedure_work_controls patched ctl nctl (procedure_set cw dst pay)` ASSUME_TAC THENL
   [REWRITE_TAC[procedure_work_controls] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC `j:num` (REWRITE_RULE[procedure_work_controls]
      (ASSUME `procedure_work_controls result_mem ctl nctl (procedure_set cw dst pay)`))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `procedure_control_word ctl j =
       procedure_control_word base (native_abi_ProcedureActivationHeaderWords + j)` SUBST_ALL_TAC THENL
     [REWRITE_TAC[GSYM(ASSUME `procedure_control_word base native_abi_ProcedureActivationHeaderWords = ctl`);
        procedure_control_word;DRV_ADDR_ASSOC;LEFT_ADD_DISTRIB];
      REWRITE_TAC[GSYM(ASSUME
        `write (bytes64(procedure_control_word base native_abi_ProcedureActivation_position)) (word(SUC position):int64)
           result_mem = patched`)] THEN
      MP_TAC(SPECL [`base:int64`;`native_abi_ProcedureActivationHeaderWords + nctl`;
        `native_abi_ProcedureActivationHeaderWords + j`;`native_abi_ProcedureActivation_position`;
        `word(SUC position):int64`;`result_mem:int64->byte`] PROCEDURE_CONTROL_WRITE_OTHER) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[NATIVE_ABI_ProcedureActivation_position;
         NATIVE_ABI_ProcedureActivationHeaderWords] THEN ASM_ARITH_TAC;ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`program:(((int64 list)list)list)list`;`patched:int64->byte`;`base:int64`;
    `pid:num`;`clause:num`;`SUC position`;`args:num list`;`nctl:num`;
    `procedure_set cw dst pay`] PROCEDURE_WORK_MEMORY_DECODE) THEN
  ASM_SIMP_TAC[PROCEDURE_CONTROLS_SET_SUPPORTED] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[PROCEDURE_CURSOR_AFTER_FIRED]);;
