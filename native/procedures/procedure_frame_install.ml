(* The constructor's writes install the header and control vector together. *)
needs "native/procedures/procedure_frame_plan.ml";;
needs "native/procedures/procedure_activation_memory.ml";;

let procedure_frame_input_pid = new_definition
 `procedure_frame_input_pid is_seed t =
    val(if is_seed then tisa_fword t 23 else drv_word (tmem t) (tisa_base t 1))`;;

let procedure_frame_input_clause = new_definition
 `procedure_frame_input_clause is_seed t =
    val(if is_seed then tregs t 1 else tisa_fword t 23)`;;

let procedure_frame_input_args = new_definition
 `procedure_frame_input_args is_seed t =
    list_of_seq (\j. val(procedure_frame_argument is_seed t j)) 7`;;

let PROCEDURE_FRAME_INPUT_ARGS = prove
 (`!is_seed t. LENGTH(procedure_frame_input_args is_seed t) = 7 /\
    !j. j < 7 ==> EL j (procedure_frame_input_args is_seed t) =
                    val(procedure_frame_argument is_seed t j)`,
  SIMP_TAC[procedure_frame_input_args;LENGTH_LIST_OF_SEQ;EL_LIST_OF_SEQ]);;

let PROCEDURE_FRAME_PLAN_PREFIX_WORD = prove
 (`!is_seed ctl t k u j.
    tisa_entry_ok (procedure_frame_prefix is_seed) t /\
    procedure_frame_prefix_post is_seed t k u /\ procedure_frame_prefix_supported t /\
    val ctl + 88 <= 2 EXP 64 /\
    drv_apart (tisa_base t 1) (val(tisa_len t 1)) ctl 88 /\ j < 10 + val(tisa_fword t 22)
    ==> drv_word (drv_after ctl (procedure_frame_prefix_step is_seed) u)
           (procedure_control_word (tisa_base t 1) j) =
        if (if is_seed then j < 25 else j = 1 \/ j = 2 \/ 10 <= j /\ j < 25)
        then procedure_frame_prefix_value is_seed t j
        else drv_word (tmem t) (procedure_control_word (tisa_base t 1) j)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (ASSUME_TAC o el 1 o CONJUNCTS o MATCH_MP PROCEDURE_FRAME_PREFIX_ENTRY)
    (ASSUME `tisa_entry_ok (procedure_frame_prefix is_seed) t`) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[procedure_frame_prefix_supported]
    (ASSUME `procedure_frame_prefix_supported t`)) THEN
  REWRITE_TAC[procedure_control_word] THEN
  TRANS_TAC EQ_TRANS `drv_word (tmem u) (word_add (tisa_base t 1) (word(8 * j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PROCEDURE_FRAME_PLAN_AFTER_APART THEN
    SUBGOAL_THEN `val(word_add (tisa_base t 1) (word(8 * j)):int64) = val(tisa_base t 1) + 8 * j`
     ASSUME_TAC THENL [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[drv_apart]) THEN
    ASM_REWRITE_TAC[drv_apart;PROCEDURE_FRAME_PLAN_PAYLOAD_SLOT] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC(SPECL [`is_seed:bool`;`t:tisa_state`;`k:num`;`u:tisa_state`;`j:num`]
      PROCEDURE_FRAME_PREFIX_POST_WORD) THEN ASM_REWRITE_TAC[]]);;

let PROCEDURE_FRAME_PLAN_INSTALLED_HEADER = prove
 (`!is_seed ctl t k u.
    tisa_entry_ok (procedure_frame_prefix is_seed) t /\
    procedure_frame_prefix_post is_seed t k u /\ procedure_frame_prefix_supported t /\
    val ctl + 88 <= 2 EXP 64 /\ drv_apart (tisa_base t 1) (val(tisa_len t 1)) ctl 88
    ==> procedure_work_header (drv_after ctl (procedure_frame_prefix_step is_seed) u) (tisa_base t 1)
          (procedure_frame_input_pid is_seed t) (procedure_frame_input_clause is_seed t) 0
          (procedure_frame_input_args is_seed t)`,
  let args = `procedure_frame_input_args is_seed t` in
  let pid = `procedure_frame_input_pid is_seed t` in
  let clause = `procedure_frame_input_clause is_seed t` in
  let offset = prove
   (`!pid clause position args h.
      EL (3 + h) (procedure_activation_header pid clause position args) = EL h args`,
    REWRITE_TAC[procedure_activation_header;EL_APPEND;LENGTH;
     ARITH_RULE `SUC(SUC(SUC 0)) = 3`;REWRITE_RULE[GSYM NOT_LT] LE_ADD;ADD_SUB2]) in
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASSUME_TAC(CONJUNCT1(SPECL [`is_seed:bool`;`t:tisa_state`] PROCEDURE_FRAME_INPUT_ARGS)) THEN
  REWRITE_TAC[procedure_work_header;procedure_activation_read;LIST_EQ;LENGTH_LIST_OF_SEQ] THEN
  ASM_SIMP_TAC[PROCEDURE_ACTIVATION_HEADER_LENGTH;NATIVE_ABI_ProcedureActivationHeaderWords] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN
  MP_TAC(SPECL [`is_seed:bool`;`ctl:int64`;`t:tisa_state`;`k:num`;`u:tisa_state`;`j:num`]
    PROCEDURE_FRAME_PLAN_PREFIX_WORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN SUBST1_TAC] THEN
  let fields = REWRITE_RULE[NATIVE_ABI_ProcedureActivation_pid;NATIVE_ABI_ProcedureActivation_clause;
    NATIVE_ABI_ProcedureActivation_position] PROCEDURE_ACTIVATION_HEADER_METADATA in
  let metadata = ASM_REWRITE_TAC[fields;procedure_frame_input_pid;procedure_frame_input_clause;
      procedure_frame_prefix_value;procedure_control_word] THEN
    CONV_TAC NUM_REDUCE_CONV THEN BOOL_CASES_TAC `is_seed:bool` THEN
    ASM_REWRITE_TAC[WORD_ADD_0;VAL_WORD_0] in
  ASM_CASES_TAC `j = 0` THENL [metadata;ALL_TAC] THEN
  ASM_CASES_TAC `j = 1` THENL [metadata;ALL_TAC] THEN
  ASM_CASES_TAC `j = 2` THENL [metadata;ALL_TAC] THEN
  SUBGOAL_THEN `3 <= j` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `3 + (j - 3) = j` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ADD_SYM] THEN MATCH_MP_TAC SUB_ADD THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `j - 3 < 7 /\ j < 25 /\ ~(10 <= j) /\ 24 + 8 * (j - 3) = 8 * j`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [pid;clause;`0`;args;`j - 3`] offset) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[procedure_frame_prefix_value;PROCEDURE_FRAME_INPUT_ARGS;
                procedure_frame_argument;procedure_control_word;drv_word;GSYM tisa_read] THEN
  BOOL_CASES_TAC `is_seed:bool` THEN ASM_REWRITE_TAC[]);;

let procedure_frame_plan_ranges = new_definition
 `procedure_frame_plan_ranges bw ctl cfr <=>
    bw 4 = word_add (bw 2) (word 80) /\ val(bw 5) = val(bw 3) - 80 /\
    48 <= val cfr /\ val(bw 2) + val(bw 3) < 2 EXP 64 /\ val ctl + 88 <= 2 EXP 64 /\
    drv_apart (bw 2) (val(bw 3)) ctl 88 /\
    drv_apart (word_sub cfr (word 48)) 304 (bw 2) (val(bw 3))`;;

let PROCEDURE_FRAME_PLAN_INSTALLED = prove
 (`!is_seed bw ctl budget cfr used u0 t k u program.
    drv_child bw ctl budget cfr (procedure_frame_prefix_step is_seed)
      (drv_after ctl procedure_frame_zero_step u0) used t /\
    tisa_entry_ok (procedure_frame_prefix is_seed) t /\
    procedure_frame_prefix_post is_seed t k u /\ procedure_frame_prefix_supported t /\
    zinit_zero bw [4] (tmem u0) /\ procedure_frame_plan_ranges bw ctl cfr
    ==> let m = drv_after ctl (procedure_frame_prefix_step is_seed) u in
        let args = procedure_frame_input_args is_seed t in
        let pid = procedure_frame_input_pid is_seed t in
        let clause = procedure_frame_input_clause is_seed t in
        let nctl = val(tisa_fword t 22) in
        procedure_work_header m (bw 2) pid clause 0 args /\
        procedure_work_controls m
          (procedure_control_word (bw 2) native_abi_ProcedureActivationHeaderWords) nctl (procedure_frame args) /\
        procedure_activation_decode program nctl
          (procedure_activation_read m (bw 2) (native_abi_ProcedureActivationHeaderWords + nctl)) =
          procedure_cursor_frame program pid clause 0 (procedure_frame args) args`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;procedure_frame_plan_ranges] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM((fun facts -> ASSUME_TAC(el 2 facts) THEN ASSUME_TAC(el 3 facts)) o
    CONJUNCTS o MATCH_MP PROCEDURE_FRAME_PLAN_PREFIX_CHILD) THEN
  MP_TAC(SPECL [`is_seed:bool`;`ctl:int64`;`t:tisa_state`;`k:num`;`u:tisa_state`]
    PROCEDURE_FRAME_PLAN_INSTALLED_HEADER) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`is_seed:bool`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `used:int64`;`u0:tisa_state`;`t:tisa_state`;`k:num`;`u:tisa_state`;
    `procedure_frame_input_args is_seed t`] PROCEDURE_FRAME_PLAN_INITIAL_CONTROLS) THEN
  ASM_SIMP_TAC[PROCEDURE_FRAME_INPUT_ARGS] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `procedure_control_word (bw 2) native_abi_ProcedureActivationHeaderWords = word_add (bw 2) (word 80)`
   ASSUME_TAC THENL
   [REWRITE_TAC[procedure_control_word;NATIVE_ABI_ProcedureActivationHeaderWords] THEN
    CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC PROCEDURE_WORK_MEMORY_DECODE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC PROCEDURE_CONTROLS_FRAME_SUPPORTED THEN
  UNDISCH_TAC `procedure_frame_prefix_supported t` THEN
  REWRITE_TAC[procedure_frame_prefix_supported] THEN MESON_TAC[]);;

(* The source of the seed or retry is read before writing the activation prefix. *)
let PROCEDURE_FRAME_PLAN_BORROWED_UNCHANGED = prove
 (`!is_seed bw ctl budget cfr m used t0 k0 u0 t (base:int64) n.
    drv_child bw ctl budget cfr procedure_frame_zero_step m used t0 /\
    tisa_entry_ok zero_words t0 /\ tisa_run zero_words t0 = TStop k0 u0 /\
    drv_child bw ctl budget cfr (procedure_frame_prefix_step is_seed)
      (drv_after ctl procedure_frame_zero_step u0) used t /\
    48 <= val cfr /\ val ctl + 88 <= 2 EXP 64 /\ val base + 8 * n <= 2 EXP 64 /\
    drv_apart (word_sub cfr (word 48)) 304 base (8 * n) /\
    drv_apart base (8 * n) (bw 4) (val(bw 5)) /\
    drv_apart base (8 * n) (procedure_control_word ctl 7) 8
    ==> procedure_activation_read (tmem t) base n = procedure_activation_read m base n`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC PROCEDURE_ACTIVATION_READ_AGREE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~drv_stack cfr a` ASSUME_TAC THENL
   [MATCH_MP_TAC DRV_IN_NOT_STACK THEN MAP_EVERY EXISTS_TAC [`base:int64`;`8 * n`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  let child = REWRITE_RULE[drv_child]
    (ASSUME `drv_child bw ctl budget cfr (procedure_frame_prefix_step is_seed)
                (drv_after ctl procedure_frame_zero_step u0) used t`) in
  MP_TAC(SPEC `a:int64` (CONJUNCT2(CONJUNCT2 child))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(SPECL [`zero_words`;`bw:num->int64`;`ctl:int64`;`11`;`budget:int64`;
    `cfr:int64`;`procedure_frame_zero_step`;`m:int64->byte`;`used:int64`;
    `t0:tisa_state`;`k0:num`;`u0:tisa_state`;`a:int64`] DRV_STEP_KEEPS) THEN
  ASM_REWRITE_TAC[ZERO_WORDS_LEAF_WF;PROCEDURE_FRAME_PLAN_PAYLOAD_SLOT;ZINIT_RW;
    FORALL_UNWIND_THM2;PROCEDURE_FRAME_PLAN_BINDINGS;GSYM procedure_control_word] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[drv_in;drv_apart]) THEN REWRITE_TAC[drv_in] THEN ASM_ARITH_TAC);;

let PROCEDURE_FRAME_INPUT_ARGS_READ = prove
 (`!is_seed t. procedure_frame_input_args is_seed t =
    procedure_activation_read (tmem t)
      (if is_seed then tisa_base t 0 else word_add (tisa_base t 1) (word 24)) 7`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `is_seed:bool` THEN
  REWRITE_TAC[procedure_frame_input_args;procedure_frame_argument;procedure_activation_read;
    procedure_control_word;drv_word;tisa_read;DRV_ADDR_ASSOC]);;

let PROCEDURE_FRAME_PLAN_ORIGINAL_ARGS = prove
 (`!is_seed bw ctl budget cfr m used t0 k0 u0 t.
    let args_base = if is_seed then tisa_base t 0 else word_add (tisa_base t 1) (word 24) in
    drv_child bw ctl budget cfr procedure_frame_zero_step m used t0 /\
    tisa_entry_ok zero_words t0 /\ tisa_run zero_words t0 = TStop k0 u0 /\
    drv_child bw ctl budget cfr (procedure_frame_prefix_step is_seed)
      (drv_after ctl procedure_frame_zero_step u0) used t /\
    48 <= val cfr /\ val ctl + 88 <= 2 EXP 64 /\ val args_base + 56 <= 2 EXP 64 /\
    drv_apart (word_sub cfr (word 48)) 304 args_base 56 /\
    drv_apart args_base 56 (bw 4) (val(bw 5)) /\
    drv_apart args_base 56 (procedure_control_word ctl 7) 8
    ==> procedure_frame_input_args is_seed t = procedure_activation_read m args_base 7`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;PROCEDURE_FRAME_INPUT_ARGS_READ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC(SPECL [`is_seed:bool`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
   `m:int64->byte`;`used:int64`;`t0:tisa_state`;`k0:num`;`u0:tisa_state`;`t:tisa_state`;
   `if is_seed then tisa_base t 0 else word_add (tisa_base t 1) (word 24)`;`7`]
   PROCEDURE_FRAME_PLAN_BORROWED_UNCHANGED) THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let PROCEDURE_FRAME_PREFIX_FIRED = prove
 (`!is_seed t k u.
    procedure_frame_prefix_post is_seed t k u /\ tisa_fword u 18 = word 1
    ==> procedure_frame_prefix_supported t /\ tisa_fword u 21 = tisa_fword t 21`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_frame_prefix_post] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC `procedure_frame_prefix_supported t` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun stopped ->
    let result = REWRITE_RULE[stopped] (ASSUME `tisa_fword u 18 = word k`) in
    let contradiction = TRANS (SYM(ASSUME `tisa_fword u 18 = word 1`)) result in
    CONTR_TAC(CONV_RULE WORD_REDUCE_CONV contradiction)) (K ALL_TAC)));;

let PROCEDURE_FRAME_PLAN_FIRED = prove
 (`!is_seed.
    (!t k u. tisa_entry_ok (procedure_frame_prefix is_seed) t /\
      tisa_run (procedure_frame_prefix is_seed) t = TStop k u ==>
      procedure_frame_prefix_post is_seed t k u)
    ==> !bw ctl budget cfr m used res program.
     drv_sem procedure_frame_plan_program bw ctl budget cfr (procedure_frame_plan is_seed) 0 m used res /\
     FST res = word 1 /\ procedure_frame_plan_ranges bw ctl cfr
     ==> ?t0 k0 u0 t.
      drv_child bw ctl budget cfr procedure_frame_zero_step m used t0 /\
      tisa_entry_ok zero_words t0 /\ tisa_run zero_words t0 = TStop k0 u0 /\
      drv_child bw ctl budget cfr (procedure_frame_prefix_step is_seed)
        (drv_after ctl procedure_frame_zero_step u0) used t /\
      FST(SND res) = 2 /\ SND(SND(SND res)) = used /\
      let mem = FST(SND(SND res)) in
      let args = procedure_frame_input_args is_seed t in
      let pid = procedure_frame_input_pid is_seed t in
      let clause = procedure_frame_input_clause is_seed t in
      let nctl = val(tisa_fword t 22) in
      8 * (native_abi_ProcedureActivationHeaderWords + nctl) <= val(bw 3) /\
      procedure_work_header mem (bw 2) pid clause 0 args /\
      procedure_work_controls mem
        (procedure_control_word (bw 2) native_abi_ProcedureActivationHeaderWords) nctl (procedure_frame args) /\
      procedure_activation_decode program nctl
        (procedure_activation_read mem (bw 2) (native_abi_ProcedureActivationHeaderWords + nctl)) =
        procedure_cursor_frame program pid clause 0 (procedure_frame args) args`,
  GEN_TAC THEN DISCH_THEN(LABEL_TAC "prefix") THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`procedure_frame_plan_program`;`bw:num->int64`;`ctl:int64`;`budget:int64`;
   `cfr:int64`;`procedure_frame_zero_step`;`procedure_frame_prefix_step is_seed`;
   `m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`] DRV_SEM_TWO_FIRED) THEN
  REWRITE_TAC[GSYM procedure_frame_plan;PROCEDURE_FRAME_PLAN_SELECT] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:tisa_state` (X_CHOOSE_THEN `k0:num` (X_CHOOSE_THEN `u0:tisa_state`
    (X_CHOOSE_THEN `t:tisa_state` (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `tisa_fword u0 21 = used /\ zinit_zero bw [4] (tmem u0)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`m:int64->byte`;
     `used:int64`;`t0:tisa_state`;`k0:num`;`u0:tisa_state`] PROCEDURE_FRAME_PLAN_ZERO) THEN
    ASM_CASES_TAC `zinit_supported bw 4` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[] THEN MESON_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `tisa_fword u0 21 = used`])] THEN
  USE_THEN "prefix" (fun th -> ASSUME_TAC(MP (SPECL [`t:tisa_state`;`k:num`;`u:tisa_state`] th)
    (CONJ (ASSUME `tisa_entry_ok (procedure_frame_prefix is_seed) t`)
          (ASSUME `tisa_run (procedure_frame_prefix is_seed) t = TStop k u`)))) THEN
  FIRST_ASSUM((fun fields -> ASSUME_TAC(el 3 fields) THEN ASSUME_TAC(el 5 fields)) o
    CONJUNCTS o MATCH_MP PROCEDURE_FRAME_PLAN_PREFIX_CHILD) THEN
  MP_TAC(SPECL [`is_seed:bool`;`t:tisa_state`;`k:num`;`u:tisa_state`] PROCEDURE_FRAME_PREFIX_FIRED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASSUME_TAC(REWRITE_RULE[ASSUME `tisa_len t 1 = bw 3`]
    (el 2(CONJUNCTS(REWRITE_RULE[procedure_frame_prefix_supported]
      (ASSUME `procedure_frame_prefix_supported t`))))) THEN
  MAP_EVERY EXISTS_TAC [`t0:tisa_state`;`k0:num`;`u0:tisa_state`;`t:tisa_state`] THEN
  ASM_REWRITE_TAC[FST;SND;NATIVE_ABI_ProcedureActivationHeaderWords] THEN
  MP_TAC(SPECL [`is_seed:bool`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `used:int64`;`u0:tisa_state`;`t:tisa_state`;`k:num`;`u:tisa_state`;
    `program:(((int64 list)list)list)list`] PROCEDURE_FRAME_PLAN_INSTALLED) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;NATIVE_ABI_ProcedureActivationHeaderWords]);;

let PROCEDURE_FRAME_PLAN_RETURN_READBACK = prove
 (`!is_seed.
    (!t k u. tisa_entry_ok (procedure_frame_prefix is_seed) t /\
      tisa_run (procedure_frame_prefix is_seed) t = TStop k u ==>
      procedure_frame_prefix_post is_seed t k u)
    ==> !bw ctl budget cfr m used res d plan m' program.
      drv_sem procedure_frame_plan_program bw ctl budget cfr (procedure_frame_plan is_seed) 0 m used res /\
      procedure_frame_plan_ranges bw ctl cfr /\ val d + 64 <= 2 EXP 64 /\
      drv_apart (bw 2) (val(bw 3)) d 64 /\
      (!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a)
      ==> FST res = word 1 ==> FST(SND res) = 2 /\ SND(SND(SND res)) = used /\
        ?t. let args = procedure_frame_input_args is_seed t in
            let pid = procedure_frame_input_pid is_seed t in
            let clause = procedure_frame_input_clause is_seed t in
            let nctl = val(tisa_fword t 22) in
            procedure_activation_decode program nctl
              (procedure_activation_read m' (bw 2) (native_abi_ProcedureActivationHeaderWords + nctl)) =
            procedure_cursor_frame program pid clause 0 (procedure_frame args) args`,
  GEN_TAC THEN DISCH_THEN(LABEL_TAC "prefix") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN DISCH_TAC THEN
  USE_THEN "prefix" (fun th -> MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`;
    `program:(((int64 list)list)list)list`]
    (MP (SPEC `is_seed:bool` PROCEDURE_FRAME_PLAN_FIRED) th))) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:tisa_state` (X_CHOOSE_THEN `k0:num` (X_CHOOSE_THEN `u0:tisa_state`
    (X_CHOOSE_THEN `t:tisa_state` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `t:tisa_state` THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[procedure_frame_plan_ranges]
    (ASSUME `procedure_frame_plan_ranges bw ctl cfr`)) THEN
  ABBREV_TAC `n = native_abi_ProcedureActivationHeaderWords + val(tisa_fword t 22)` THEN
  SUBGOAL_THEN `val(bw 2) + 8 * n <= 2 EXP 64 /\ drv_apart (bw 2) (8 * n) d 64`
    STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[drv_apart]) THEN REWRITE_TAC[drv_apart] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `procedure_activation_read m' (bw 2) n =
                procedure_activation_read (FST(SND(SND(res:int64#num#(int64->byte)#int64))))
                  (bw 2) n` SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `procedure_activation_read (drv_final d plan res) (bw 2) n` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PROCEDURE_ACTIVATION_READ_AGREE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
      MATCH_MP_TAC(ASSUME `!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a`) THEN
      MATCH_MP_TAC DRV_IN_NOT_STACK THEN
      MAP_EVERY EXISTS_TAC [`bw 2:int64`;`val(bw 3:int64)`] THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[drv_in]) THEN REWRITE_TAC[drv_in] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC PROCEDURE_ACTIVATION_READ_DRIVER_RETURN THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[]]);;
