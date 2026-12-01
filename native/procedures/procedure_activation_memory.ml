(* Read the finite activation used by the source controller from native memory. *)
needs "native/procedures/procedure_work_controls.ml";;
needs "native/procedures/procedure_work_codec.ml";;

let procedure_activation_read = new_definition
 `procedure_activation_read m base n =
    list_of_seq (\j. val(drv_word m (procedure_control_word base j))) n`;;

let procedure_work_header = new_definition
 `procedure_work_header m base pid clause position args <=>
    LENGTH args = 7 /\
    procedure_activation_read m base native_abi_ProcedureActivationHeaderWords =
      procedure_activation_header pid clause position args`;;

let PROCEDURE_ACTIVATION_READ_APPEND = prove
 (`!m base a b. procedure_activation_read m base (a + b) =
    APPEND (procedure_activation_read m base a)
      (procedure_activation_read m (procedure_control_word base a) b)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[procedure_activation_read;PROCEDURE_ACTIVATION_WORDS_SPLIT;
    procedure_control_word;DRV_ADDR_ASSOC;LEFT_ADD_DISTRIB]);;

let PROCEDURE_ACTIVATION_READ_CONTROLS = prove
 (`!m ctl nctl cw. procedure_work_controls m ctl nctl cw ==>
    procedure_activation_read m ctl nctl = procedure_controls_vector nctl cw`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_work_controls;procedure_activation_read;
    procedure_controls_vector;LIST_EQ;LENGTH_LIST_OF_SEQ] THEN
  DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[VAL_WORD;DIMINDEX_64;MOD_LT]);;

let PROCEDURE_WORK_MEMORY_WORDS = prove
 (`!m base pid clause position args nctl cw.
     procedure_work_header m base pid clause position args /\
     procedure_work_controls m
       (procedure_control_word base native_abi_ProcedureActivationHeaderWords) nctl cw
     ==> procedure_activation_read m base (native_abi_ProcedureActivationHeaderWords + nctl) =
         procedure_activation_words pid clause position args nctl cw`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_work_header] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:int64->byte`;
      `procedure_control_word base native_abi_ProcedureActivationHeaderWords`;
      `nctl:num`;`cw:num->num`] PROCEDURE_ACTIVATION_READ_CONTROLS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[PROCEDURE_ACTIVATION_READ_APPEND;procedure_activation_words]);;

let PROCEDURE_WORK_MEMORY_DECODE = prove
 (`!program m base pid clause position args nctl cw.
     procedure_work_header m base pid clause position args /\
     procedure_work_controls m
       (procedure_control_word base native_abi_ProcedureActivationHeaderWords) nctl cw /\
     procedure_controls_supported nctl cw
     ==> procedure_activation_decode program nctl
           (procedure_activation_read m base (native_abi_ProcedureActivationHeaderWords + nctl)) =
         procedure_cursor_frame program pid clause position cw args`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASSUME_TAC(CONJUNCT1(REWRITE_RULE[procedure_work_header]
    (ASSUME `procedure_work_header m base pid clause position args`))) THEN
  MP_TAC(SPECL [`m:int64->byte`;`base:int64`;`pid:num`;`clause:num`;
    `position:num`;`args:num list`;`nctl:num`;`cw:num->num`] PROCEDURE_WORK_MEMORY_WORDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[PROCEDURE_ACTIVATION_DECODE_EXACT]);;

let PROCEDURE_ACTIVATION_READ_AGREE = prove
 (`!m m' (base:int64) n. val base + 8 * n <= 2 EXP 64 /\
     (!a. drv_in a base (8 * n) ==> m' a = m a)
     ==> procedure_activation_read m' base n = procedure_activation_read m base n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[procedure_activation_read;LIST_EQ;LENGTH_LIST_OF_SEQ] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC DRV_WORD_AGREE THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[procedure_control_word;DRV_ADDR_ASSOC;drv_in] THEN
  SUBGOAL_THEN `val(word_add base (word(8 * j + k)):int64) = val base + 8 * j + k`
   SUBST1_TAC THENL
   [MP_TAC(SPECL [`base:int64`;`8 * (j:num) + k`] TISA_VAL_OFFSET) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_THEN SUBST1_TAC THEN ARITH_TAC];
    ASM_ARITH_TAC]);;

let PROCEDURE_ACTIVATION_READ_WRITE_APART = prove
 (`!m (base:int64) n (dst:int64) value.
     val base + 8 * n <= 2 EXP 64 /\ val dst + 8 <= 2 EXP 64 /\
     drv_apart base (8 * n) dst 8
     ==> procedure_activation_read (write (bytes64 dst) value m) base n =
         procedure_activation_read m base n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC PROCEDURE_ACTIVATION_READ_AGREE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
  MATCH_MP_TAC DRV_WRITE64_OUTSIDE THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[drv_in;drv_apart]) THEN ASM_ARITH_TAC);;

let PROCEDURE_ACTIVATION_READ_DRIVER_RETURN = prove
 (`!(d:int64) plan res (base:int64) n.
    val d + 64 <= 2 EXP 64 /\ val base + 8 * n <= 2 EXP 64 /\ drv_apart base (8 * n) d 64
    ==> procedure_activation_read (drv_final d plan res) base n =
        procedure_activation_read (FST(SND(SND res))) base n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add d (word 48):int64) = val d + 48 /\
                val(word_add d (word 56):int64) = val d + 56`
   STRIP_ASSUME_TAC THENL [CONJ_TAC THEN MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `drv_apart base (8 * n) (word_add d (word 48)) 8 /\
                drv_apart base (8 * n) (word_add d (word 56)) 8`
   STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[drv_apart]) THEN ASM_REWRITE_TAC[drv_apart] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[drv_final;PROCEDURE_ACTIVATION_READ_WRITE_APART;
    ARITH_RULE `(d:num) + 64 <= lim ==> (d + 48) + 8 <= lim /\ (d + 56) + 8 <= lim`]);;
