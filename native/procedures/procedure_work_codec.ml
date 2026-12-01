(* Finite activation words encode the existing controller without losing controls. *)
needs "native/procedures/procedure_work_layout.ml";;

let procedure_controls_supported = new_definition
 `procedure_controls_supported nctl (cw:num->num) <=> !j. nctl <= j ==> cw j = 0`;;
let procedure_controls_bounded = new_definition
 `procedure_controls_bounded nctl (cw:num->num) <=> !j. j < nctl ==> cw j < 2 EXP 64`;;
let procedure_controls_vector = new_definition
 `procedure_controls_vector nctl (cw:num->num) = list_of_seq cw nctl`;;
let procedure_controls_decode = new_definition
 `procedure_controls_decode (values:num list) j =
    if j < LENGTH values then EL j values else 0`;;

let procedure_activation_words = new_definition
 `procedure_activation_words pid clause position args nctl cw =
    APPEND (procedure_activation_header pid clause position args)
      (procedure_controls_vector nctl cw)`;;

let procedure_activation_decode = new_definition
 `procedure_activation_decode program nctl (values:num list) =
    procedure_cursor_frame program
      (EL native_abi_ProcedureActivation_pid values)
      (EL native_abi_ProcedureActivation_clause values)
      (EL native_abi_ProcedureActivation_position values)
      (procedure_controls_decode
        (list_of_seq (\j. EL (native_abi_ProcedureActivation_controls + j) values) nctl))
      (list_of_seq (\j. EL (native_abi_ProcedureActivation_arg0 + j) values) 7)`;;

let PROCEDURE_CONTROLS_VECTOR_LENGTH = prove
 (`!nctl cw. LENGTH(procedure_controls_vector nctl cw) = nctl`,
  REWRITE_TAC[procedure_controls_vector;LENGTH_LIST_OF_SEQ]);;

let PROCEDURE_CONTROLS_VECTOR_READ = prove
 (`!nctl cw j. j < nctl ==> EL j (procedure_controls_vector nctl cw) = cw j`,
  SIMP_TAC[procedure_controls_vector;EL_LIST_OF_SEQ]);;

let PROCEDURE_CONTROLS_VECTOR_EXACT = prove
 (`!nctl cw. procedure_controls_supported nctl cw ==>
    procedure_controls_decode (procedure_controls_vector nctl cw) = cw`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_controls_supported;FUN_EQ_THM;
    procedure_controls_decode;PROCEDURE_CONTROLS_VECTOR_LENGTH] THEN
  DISCH_TAC THEN X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[PROCEDURE_CONTROLS_VECTOR_READ] THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let PROCEDURE_CONTROLS_FRAME_SUPPORTED = prove
 (`!nctl args. 15 <= nctl ==>
    procedure_controls_supported nctl (procedure_frame args)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_controls_supported;procedure_frame] THEN
  STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(j <= 6) /\ ~(8 <= j /\ j < 15)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ASM_REWRITE_TAC[]]);;

let PROCEDURE_CONTROLS_SET_SUPPORTED = prove
 (`!nctl cw dst value. procedure_controls_supported nctl cw /\ dst < nctl ==>
    procedure_controls_supported nctl (procedure_set cw dst value)`,
  REWRITE_TAC[procedure_controls_supported;procedure_set] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(j:num = dst)` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ASM_MESON_TAC[]]);;

let PROCEDURE_CONTROLS_SET_BOUNDED = prove
 (`!nctl cw dst value. procedure_controls_bounded nctl cw /\ value < 2 EXP 64 ==>
    procedure_controls_bounded nctl (procedure_set cw dst value)`,
  REWRITE_TAC[procedure_controls_bounded;procedure_set] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let PROCEDURE_CONTROLS_VECTOR_BOUNDED = prove
 (`!nctl cw. ALL (\v. v < 2 EXP 64) (procedure_controls_vector nctl cw) <=>
    procedure_controls_bounded nctl cw`,
  REWRITE_TAC[GSYM ALL_EL;PROCEDURE_CONTROLS_VECTOR_LENGTH;procedure_controls_bounded] THEN
  SIMP_TAC[PROCEDURE_CONTROLS_VECTOR_READ]);;

let PROCEDURE_ACTIVATION_WORDS_LENGTH = prove
 (`!pid clause position args nctl cw. LENGTH args = 7 ==>
    LENGTH(procedure_activation_words pid clause position args nctl cw) = 10 + nctl`,
  SIMP_TAC[procedure_activation_words;LENGTH_APPEND;PROCEDURE_ACTIVATION_HEADER_LENGTH;
    PROCEDURE_CONTROLS_VECTOR_LENGTH;NATIVE_ABI_ProcedureActivationHeaderWords]);;

let PROCEDURE_ACTIVATION_WORDS_METADATA = prove
 (`!pid clause position args nctl cw. LENGTH args = 7 ==>
    EL native_abi_ProcedureActivation_pid (procedure_activation_words pid clause position args nctl cw) = pid /\
    EL native_abi_ProcedureActivation_clause (procedure_activation_words pid clause position args nctl cw) = clause /\
    EL native_abi_ProcedureActivation_position (procedure_activation_words pid clause position args nctl cw) = position`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[procedure_activation_words;EL_APPEND] THEN
  ASM_SIMP_TAC[PROCEDURE_ACTIVATION_HEADER_LENGTH;NATIVE_ABI_ProcedureActivationHeaderWords;
    NATIVE_ABI_ProcedureActivation_pid;NATIVE_ABI_ProcedureActivation_clause;
    NATIVE_ABI_ProcedureActivation_position;ARITH_RULE `0 < 10 /\ 1 < 10 /\ 2 < 10`;
    REWRITE_RULE[NATIVE_ABI_ProcedureActivation_pid;NATIVE_ABI_ProcedureActivation_clause;
      NATIVE_ABI_ProcedureActivation_position] PROCEDURE_ACTIVATION_HEADER_METADATA]);;

let PROCEDURE_ACTIVATION_WORDS_ARGUMENT = prove
 (`!pid clause position args nctl cw j. LENGTH args = 7 /\ j < 7 ==>
    EL (native_abi_ProcedureActivation_arg0 + j)
      (procedure_activation_words pid clause position args nctl cw) = EL j args`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[procedure_activation_words;EL_APPEND;NATIVE_ABI_ProcedureActivation_arg0] THEN
  ASM_SIMP_TAC[PROCEDURE_ACTIVATION_HEADER_LENGTH;NATIVE_ABI_ProcedureActivationHeaderWords;
    ARITH_RULE `(j:num) < 7 ==> 3 + j < 10`] THEN
  REWRITE_TAC[procedure_activation_header;EL_APPEND;LENGTH;
    ARITH_RULE `SUC(SUC(SUC 0)) = 3`;
    REWRITE_RULE[GSYM NOT_LT] LE_ADD;ADD_SUB2]);;

let PROCEDURE_ACTIVATION_WORDS_CONTROL = prove
 (`!pid clause position args nctl cw j. LENGTH args = 7 /\ j < nctl ==>
    EL (native_abi_ProcedureActivation_controls + j)
      (procedure_activation_words pid clause position args nctl cw) = cw j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[procedure_activation_words;EL_APPEND] THEN
  ASM_SIMP_TAC[PROCEDURE_ACTIVATION_HEADER_LENGTH;NATIVE_ABI_ProcedureActivationHeaderWords;
    NATIVE_ABI_ProcedureActivation_controls;REWRITE_RULE[GSYM NOT_LT] LE_ADD;
    ADD_SUB2;PROCEDURE_CONTROLS_VECTOR_READ]);;

let PROCEDURE_ACTIVATION_WORDS_BOUNDED = prove
 (`!pid clause position args nctl cw.
    ALL (\v. v < 2 EXP 64) (procedure_activation_words pid clause position args nctl cw) <=>
    pid < 2 EXP 64 /\ clause < 2 EXP 64 /\ position < 2 EXP 64 /\
    ALL (\v. v < 2 EXP 64) args /\ procedure_controls_bounded nctl cw`,
  REWRITE_TAC[procedure_activation_words;ALL_APPEND;PROCEDURE_ACTIVATION_HEADER_VALUES;
    PROCEDURE_CONTROLS_VECTOR_BOUNDED] THEN MESON_TAC[]);;

let PROCEDURE_ACTIVATION_WORDS_SPLIT = prove
 (`!(observe:num->A) a b.
    list_of_seq observe (a + b) =
      APPEND (list_of_seq observe a) (list_of_seq (\j. observe(a + j)) b)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ADD_CLAUSES;list_of_seq;APPEND_NIL;APPEND_ASSOC]);;

let PROCEDURE_ACTIVATION_DECODE_EXACT = prove
 (`!program pid clause position args nctl cw.
    LENGTH args = 7 /\ procedure_controls_supported nctl cw ==>
    procedure_activation_decode program nctl
      (procedure_activation_words pid clause position args nctl cw) =
    procedure_cursor_frame program pid clause position cw args`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[procedure_activation_decode] THEN
  ASM_SIMP_TAC[PROCEDURE_ACTIVATION_WORDS_METADATA] THEN
  SUBGOAL_THEN
   `list_of_seq (\j. EL (native_abi_ProcedureActivation_controls + j)
      (procedure_activation_words pid clause position args nctl cw)) nctl =
    procedure_controls_vector nctl cw` SUBST1_TAC THENL
   [REWRITE_TAC[LIST_EQ;PROCEDURE_CONTROLS_VECTOR_LENGTH;LENGTH_LIST_OF_SEQ] THEN
    ASM_SIMP_TAC[EL_LIST_OF_SEQ;PROCEDURE_CONTROLS_VECTOR_READ;PROCEDURE_ACTIVATION_WORDS_CONTROL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PROCEDURE_CONTROLS_VECTOR_EXACT] THEN
  AP_TERM_TAC THEN REWRITE_TAC[LIST_EQ;LENGTH_LIST_OF_SEQ] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ;PROCEDURE_ACTIVATION_WORDS_ARGUMENT]);;

let PROCEDURE_ACTIVATION_CHOOSE_WORDS = prove
 (`!program pid clause args.
    LENGTH args = 7 /\ clause < LENGTH(EL pid program) ==>
    procedure_controller_choose (procedure_suffix clause (EL pid program)) args =
    ProcedureRun (procedure_activation_decode program (procedure_program_control_count program)
      (procedure_activation_words pid clause 0 args (procedure_program_control_count program)
        (procedure_frame args)))`,
  SIMP_TAC[PROCEDURE_CURSOR_CHOOSE;PROCEDURE_ACTIVATION_DECODE_EXACT;
    PROCEDURE_PROGRAM_CONTROL_COUNT_MINIMUM;PROCEDURE_CONTROLS_FRAME_SUPPORTED]);;

(* Entering a nonempty procedure installs its first clause and pays once. *)
let PROCEDURE_ACTIVATION_ENTER_WORDS = prove
 (`!call_tag fn program b cap pid args stack (s:A) used.
    LENGTH args = 7 /\ pid < LENGTH program /\ 0 < LENGTH(EL pid program) /\
    LENGTH stack < cap /\ used < b ==>
    procedure_controller_step call_tag fn program b cap (ProcedureEnter pid args) stack s used =
    SOME(ProcedureRun (procedure_activation_decode program (procedure_program_control_count program)
      (procedure_activation_words pid 0 0 args (procedure_program_control_count program)
        (procedure_frame args))),stack,s,used + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[procedure_controller_step;GSYM NOT_LT;
    ARITH_RULE `(u:num) < b ==> ~(b < u) /\ ~(u = b)`] THEN
  MP_TAC(SPECL [`program:(((int64 list)list)list)list`;`pid:num`;`0`;`args:num list`]
    PROCEDURE_ACTIVATION_CHOOSE_WORDS) THEN
  ASM_REWRITE_TAC[procedure_suffix] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* Refusal keeps the saved arguments and starts the next clause at position zero. *)
let PROCEDURE_ACTIVATION_RETRY_WORDS = prove
 (`!program pid clause position args cw pay.
    LENGTH args = 7 /\ procedure_controls_supported (procedure_program_control_count program) cw /\
    procedure_cursor_valid program pid clause position /\
    position < LENGTH(EL clause (EL pid program)) ==>
    procedure_controller_after (procedure_activation_decode program (procedure_program_control_count program)
      (procedure_activation_words pid clause position args (procedure_program_control_count program) cw)) 0 pay =
    if SUC clause < LENGTH(EL pid program) then
      ProcedureRun (procedure_activation_decode program (procedure_program_control_count program)
        (procedure_activation_words pid (SUC clause) 0 args (procedure_program_control_count program)
          (procedure_frame args)))
    else ProcedureReturn 3 0`,
  SIMP_TAC[PROCEDURE_ACTIVATION_DECODE_EXACT;PROCEDURE_CURSOR_AFTER_REFUSED;
    PROCEDURE_PROGRAM_CONTROL_COUNT_MINIMUM;PROCEDURE_CONTROLS_FRAME_SUPPORTED]);;

let PROCEDURE_ACTIVATION_CONTINUE_WORDS = prove
 (`!program pid clause position args cw pay.
    LENGTH args = 7 /\ procedure_controls_supported (procedure_program_control_count program) cw /\
    procedure_cursor_valid program pid clause position /\
    position < LENGTH(EL clause (EL pid program)) ==>
    let target = val(EL 17 (EL position (EL clause (EL pid program)))) in
    procedure_controller_after (procedure_activation_decode program (procedure_program_control_count program)
      (procedure_activation_words pid clause position args (procedure_program_control_count program) cw)) 1 pay =
    ProcedureRun (procedure_activation_decode program (procedure_program_control_count program)
      (procedure_activation_words pid clause (SUC position) args (procedure_program_control_count program)
        (procedure_set cw target pay)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(EL 17 (EL position (EL clause (EL pid program)))) < procedure_program_control_count program`
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`program:(((int64 list)list)list)list`;`EL pid (program:(((int64 list)list)list)list)`;
                  `EL clause (EL pid (program:(((int64 list)list)list)list))`;
                  `EL position (EL clause (EL pid (program:(((int64 list)list)list)list)))`;`17`]
      PROCEDURE_PROGRAM_CONTROL_COUNT_SLOT) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[procedure_cursor_valid]) THEN
    ASM_SIMP_TAC[MEM_EL;ARITH_RULE `(10:num) <= 17 /\ 17 < 18`];
    ASM_SIMP_TAC[LET_DEF;LET_END_DEF;PROCEDURE_ACTIVATION_DECODE_EXACT;
      PROCEDURE_CONTROLS_SET_SUPPORTED;PROCEDURE_CURSOR_AFTER_FIRED]]);;

(* Keeping the failed clause's controls can corrupt the next clause's arguments. *)
let PROCEDURE_ACTIVATION_RETRY_STALE_CONTROL = prove
 (`!program pid clause position args cw pay j.
    LENGTH args = 7 /\ procedure_controls_supported (procedure_program_control_count program) cw /\
    procedure_cursor_valid program pid clause position /\
    position < LENGTH(EL clause (EL pid program)) /\ SUC clause < LENGTH(EL pid program) /\
    j < 7 /\ ~(cw(8 + j) = EL j args) ==>
    ~(procedure_controller_after (procedure_activation_decode program (procedure_program_control_count program)
      (procedure_activation_words pid clause position args (procedure_program_control_count program) cw)) 0 pay =
      ProcedureRun (procedure_activation_decode program (procedure_program_control_count program)
        (procedure_activation_words pid (SUC clause) 0 args (procedure_program_control_count program) cw)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PROCEDURE_ACTIVATION_RETRY_WORDS;PROCEDURE_ACTIVATION_DECODE_EXACT;
    PROCEDURE_PROGRAM_CONTROL_COUNT_MINIMUM;PROCEDURE_CONTROLS_FRAME_SUPPORTED] THEN
  REWRITE_TAC[procedure_cursor_frame;injectivity "procedure_controller_phase";
              injectivity "procedure_work_frame"] THEN
  DISCH_THEN(MP_TAC o C AP_THM `8 + (j:num)`) THEN
  ASM_SIMP_TAC[procedure_frame;ADD_SUB2;LE_ADD;
    ARITH_RULE `~(8 + (j:num) <= 6) /\ (8 + j < 15 <=> j < 7)`]);;

let PROCEDURE_CONTROLS_TRUNCATION_CONTROL = prove
 (`~procedure_controls_supported 15 (\j. if j = 20 then 9 else 0) /\
   procedure_controls_decode (procedure_controls_vector 15 (\j. if j = 20 then 9 else 0)) 20 = 0`,
  REWRITE_TAC[procedure_controls_supported;procedure_controls_decode;
    PROCEDURE_CONTROLS_VECTOR_LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(MP_TAC o SPEC `20`) THEN CONV_TAC NUM_REDUCE_CONV);;

let procedure_work_codec_theorems =
 ["PROCEDURE_CONTROLS_VECTOR_LENGTH",PROCEDURE_CONTROLS_VECTOR_LENGTH;
  "PROCEDURE_CONTROLS_VECTOR_READ",PROCEDURE_CONTROLS_VECTOR_READ;
  "PROCEDURE_CONTROLS_VECTOR_EXACT",PROCEDURE_CONTROLS_VECTOR_EXACT;
  "PROCEDURE_CONTROLS_FRAME_SUPPORTED",PROCEDURE_CONTROLS_FRAME_SUPPORTED;
  "PROCEDURE_CONTROLS_SET_SUPPORTED",PROCEDURE_CONTROLS_SET_SUPPORTED;
  "PROCEDURE_CONTROLS_SET_BOUNDED",PROCEDURE_CONTROLS_SET_BOUNDED;
  "PROCEDURE_CONTROLS_VECTOR_BOUNDED",PROCEDURE_CONTROLS_VECTOR_BOUNDED;
  "PROCEDURE_ACTIVATION_WORDS_LENGTH",PROCEDURE_ACTIVATION_WORDS_LENGTH;
  "PROCEDURE_ACTIVATION_WORDS_METADATA",PROCEDURE_ACTIVATION_WORDS_METADATA;
  "PROCEDURE_ACTIVATION_WORDS_ARGUMENT",PROCEDURE_ACTIVATION_WORDS_ARGUMENT;
  "PROCEDURE_ACTIVATION_WORDS_CONTROL",PROCEDURE_ACTIVATION_WORDS_CONTROL;
  "PROCEDURE_ACTIVATION_WORDS_BOUNDED",PROCEDURE_ACTIVATION_WORDS_BOUNDED;
  "PROCEDURE_ACTIVATION_WORDS_SPLIT",PROCEDURE_ACTIVATION_WORDS_SPLIT;
  "PROCEDURE_ACTIVATION_DECODE_EXACT",PROCEDURE_ACTIVATION_DECODE_EXACT;
  "PROCEDURE_ACTIVATION_CHOOSE_WORDS",PROCEDURE_ACTIVATION_CHOOSE_WORDS;
  "PROCEDURE_ACTIVATION_ENTER_WORDS",PROCEDURE_ACTIVATION_ENTER_WORDS;
  "PROCEDURE_ACTIVATION_RETRY_WORDS",PROCEDURE_ACTIVATION_RETRY_WORDS;
  "PROCEDURE_ACTIVATION_CONTINUE_WORDS",PROCEDURE_ACTIVATION_CONTINUE_WORDS;
  "PROCEDURE_ACTIVATION_RETRY_STALE_CONTROL",PROCEDURE_ACTIVATION_RETRY_STALE_CONTROL;
  "PROCEDURE_CONTROLS_TRUNCATION_CONTROL",PROCEDURE_CONTROLS_TRUNCATION_CONTROL];;
