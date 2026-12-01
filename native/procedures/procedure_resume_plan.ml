(* Publish the returned value and advance the saved cursor with two word writes. *)
needs "native/procedures/procedure_resume_put_word.ml";;
needs "native/procedures/procedure_work_stack_memory.ml";;

(* Words 0--3 hold the two indices and their values. Words 4 and 5
   supply width one and column zero. The count is read from word 6. *)
let procedure_resume_step = new_definition
 `procedure_resume_step advance =
    [word 0;word 0;word 2;word 4;word 4;word 4;word 4;word 4;word 4;word 4;
     (if advance then word 2 else word 0); (if advance then word 3 else word 1);
     word 4;word 5;word 5;word 5;word 5;word 7]:int64 list`;;

let procedure_resume_plan = new_definition
 `procedure_resume_plan = [procedure_resume_step F; procedure_resume_step T]`;;

let procedure_resume_ranges = new_definition
 `procedure_resume_ranges bw ctl cfr n <=>
    48 <= val cfr /\ val ctl + 64 <= 2 EXP 64 /\
    8 * n <= val(bw 1) /\ val(bw 0) + val(bw 1) < 2 EXP 64 /\
    bw 2 = procedure_control_word ctl 6 /\ bw 3 = word 8 /\
    drv_apart (word_sub cfr (word 48)) 304 (bw 0) (val(bw 1)) /\
    drv_apart (word_sub cfr (word 48)) 304 ctl 64 /\
    drv_apart (bw 0) (val(bw 1)) ctl 64`;;

let procedure_resume_inputs = new_definition
 `procedure_resume_inputs m ctl n <=>
    val(drv_cw ctl m (word 0)) < n /\ val(drv_cw ctl m (word 2)) < n /\
    drv_cw ctl m (word 4) = word 1 /\ drv_cw ctl m (word 5) = word 0 /\
    val(drv_cw ctl m (word 6)) = n`;;

let PROCEDURE_RESUME_STEP_FIELDS = prove
 (`!advance bw.
    EL 0 (procedure_resume_step advance) = word 0 /\
    drv_base bw (procedure_resume_step advance) 0 = bw 0 /\
    drv_len bw (procedure_resume_step advance) 0 = bw 1 /\
    drv_base bw (procedure_resume_step advance) 1 = bw 2 /\
    EL 10 (procedure_resume_step advance) = (if advance then word 2 else word 0) /\
    EL 11 (procedure_resume_step advance) = (if advance then word 3 else word 1) /\
    EL 12 (procedure_resume_step advance) = word 4 /\
    EL 13 (procedure_resume_step advance) = word 5 /\
    EL 17 (procedure_resume_step advance) = word 7`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[procedure_resume_step;drv_base;drv_len] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC WORD_REDUCE_CONV THEN
  CONV_TAC NUM_REDUCE_CONV);;

let PROCEDURE_RESUME_CHILD = prove
 (`!advance bw ctl budget cfr m used t.
    drv_child bw ctl budget cfr (procedure_resume_step advance) m used t
    ==> tisa_base t 0 = bw 0 /\ tisa_len t 0 = bw 1 /\ tisa_base t 1 = bw 2 /\
        tisa_fword t 21 = used /\
        tisa_fword t 22 = drv_cw ctl m (if advance then word 2 else word 0) /\
        tisa_fword t 23 = drv_cw ctl m (if advance then word 3 else word 1) /\
        tregs t 1 = drv_cw ctl m (word 4) /\ tregs t 2 = drv_cw ctl m (word 5)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  let child = ASSUME `drv_child bw ctl budget cfr (procedure_resume_step advance) m used t` in
  let regions = CONJUNCT2(MATCH_MP DRV_CHILD_REGIONS child) in
  MP_TAC(SPEC `0` regions) THEN MP_TAC(SPEC `1` regions) THEN
  REWRITE_TAC[PROCEDURE_RESUME_STEP_FIELDS;ARITH_RULE `0 < 9 /\ 1 < 9`] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC (REWRITE_RULE[drv_child] child) THEN
  ASM_SIMP_TAC[drv_fw;drv_regs;ARITH_RULE `21 < 24 /\ 22 < 24 /\ 23 < 24`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[PROCEDURE_RESUME_STEP_FIELDS]);;

let PROCEDURE_RESUME_CHILD_COUNT = prove
 (`!advance bw ctl budget cfr m used t n.
    drv_child bw ctl budget cfr (procedure_resume_step advance) m used t /\
    procedure_resume_ranges bw ctl cfr n
    ==> tisa_read t (tisa_base t 1) 8 = drv_cw ctl m (word 6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o MATCH_MP PROCEDURE_RESUME_CHILD) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[procedure_resume_ranges]
    (ASSUME `procedure_resume_ranges bw ctl cfr n`)) THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`procedure_resume_step advance`;
    `m:int64->byte`;`used:int64`;`t:tisa_state`;`ctl:int64`;`64`;`6`] PROCEDURE_FRAME_CHILD_WORD) THEN
  ASM_REWRITE_TAC[drv_word;tisa_read;drv_cw;procedure_control_word;
    ARITH_RULE `8 * 6 = 48 /\ 8 * 6 + 8 <= 64`] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let PROCEDURE_RESUME_PUT_WRITABLE = prove
 (`!r. tisa_rw (tisa_decls put_word) r <=> r = 0`,
  GEN_TAC THEN REWRITE_TAC[PUT_WORD_DECLS;tisa_rw;LENGTH;
    ARITH_RULE `r < SUC(SUC 0) <=> r = 0 \/ r = 1`] THEN
  ASM_CASES_TAC `(r:num) = 0` THEN ASM_CASES_TAC `(r:num) = 1` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN REWRITE_TAC[FST] THEN CONV_TAC NUM_REDUCE_CONV);;

let PROCEDURE_RESUME_STEP_KEEPS = prove
 (`!advance bw ctl budget cfr m used t k u.
    drv_child bw ctl budget cfr (procedure_resume_step advance) m used t /\
    tisa_entry_ok put_word t /\ tisa_run put_word t = TStop k u /\
    val ctl + 64 <= 2 EXP 64
    ==> !a. ~drv_stack cfr a /\ ~drv_in a (bw 0) (val(bw 1)) /\
              ~drv_in a (procedure_control_word ctl 7) 8
      ==> drv_after ctl (procedure_resume_step advance) u a = m a`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN X_GEN_TAC `a:int64` THEN
  MP_TAC(SPECL [`put_word`;`bw:num->int64`;`ctl:int64`;`8`;`budget:int64`;`cfr:int64`;
    `procedure_resume_step advance`;`m:int64->byte`;`used:int64`;`t:tisa_state`;`k:num`;
    `u:tisa_state`;`a:int64`] DRV_STEP_KEEPS) THEN
  REWRITE_TAC[PUT_WORD_LEAF_WF;PROCEDURE_RESUME_PUT_WRITABLE;FORALL_UNWIND_THM2;
    PROCEDURE_RESUME_STEP_FIELDS;procedure_control_word] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[]);;

let PROCEDURE_RESUME_BANK_KEPT = prove
 (`!advance bw ctl budget cfr m used t k u n.
    drv_child bw ctl budget cfr (procedure_resume_step advance) m used t /\
    tisa_entry_ok put_word t /\ tisa_run put_word t = TStop k u /\
    procedure_resume_ranges bw ctl cfr n
    ==> !j. j < 7 ==> drv_cw ctl (drv_after ctl (procedure_resume_step advance) u) (word j) =
                      drv_cw ctl m (word j)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[procedure_resume_ranges]
    (ASSUME `procedure_resume_ranges bw ctl cfr n`)) THEN
  SUBGOAL_THEN `val(procedure_control_word ctl 7) = val(ctl:int64) + 56` ASSUME_TAC THENL
   [REWRITE_TAC[procedure_control_word;ARITH_RULE `8 * 7 = 56`] THEN
    MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `procedure_activation_read (drv_after ctl (procedure_resume_step advance) u) ctl 7 =
                procedure_activation_read m ctl 7` (LABEL_TAC "words") THENL
   [MATCH_MP_TAC PROCEDURE_ACTIVATION_READ_AGREE THEN
    CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`advance:bool`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
      `m:int64->byte`;`used:int64`;`t:tisa_state`;`k:num`;`u:tisa_state`] PROCEDURE_RESUME_STEP_KEEPS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `a:int64`) THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC DRV_IN_NOT_STACK THEN MAP_EVERY EXISTS_TAC [`ctl:int64`;`64`] THEN
        ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[drv_in]) THEN REWRITE_TAC[drv_in] THEN ASM_ARITH_TAC;
        RULE_ASSUM_TAC(REWRITE_RULE[drv_in;drv_apart]) THEN ASM_REWRITE_TAC[drv_in] THEN ASM_ARITH_TAC];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[drv_cw;GSYM procedure_control_word] THEN
  SUBGOAL_THEN `val(word j:int64) = j` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REMOVE_THEN "words" (MP_TAC o AP_TERM `EL (j:num):num list->num`) THEN
  ASM_SIMP_TAC[procedure_activation_read;EL_LIST_OF_SEQ] THEN
  DISCH_THEN(MP_TAC o AP_TERM `word:num->int64`) THEN REWRITE_TAC[WORD_VAL]);;

let PROCEDURE_RESUME_WRITE_CONGR = prove
 (`!m m' base n dst value.
    val base + 8 * n < 2 EXP 64 /\ dst < n /\
    procedure_activation_read m base n = procedure_activation_read m' base n
    ==> procedure_activation_read
          (write (bytes64(procedure_control_word base dst)) value m) base n =
        procedure_activation_read
          (write (bytes64(procedure_control_word base dst)) value m') base n`,
  let read_length = prove
   (`!m base n. LENGTH(procedure_activation_read m base n) = n`,
    REWRITE_TAC[procedure_activation_read;LENGTH_LIST_OF_SEQ]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LIST_EQ;read_length] THEN
  ASM_SIMP_TAC[PROCEDURE_ACTIVATION_READ_WRITE_SLOT]);;

let PROCEDURE_RESUME_STEP_RUN = prove
 (`!advance bw ctl budget cfr m used t k u n.
    drv_child bw ctl budget cfr (procedure_resume_step advance) m used t /\
    tisa_entry_ok put_word t /\ tisa_run put_word t = TStop k u /\
    procedure_resume_ranges bw ctl cfr n /\ procedure_resume_inputs m ctl n
    ==> tisa_fword u 18 = word 1 /\ tisa_fword u 21 = used /\
        procedure_activation_read (drv_after ctl (procedure_resume_step advance) u) (bw 0) n =
        procedure_activation_read
          (write (bytes64(procedure_control_word (bw 0)
            (val(drv_cw ctl m (if advance then word 2 else word 0)))))
            (drv_cw ctl m (if advance then word 3 else word 1)) m) (bw 0) n`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let child = ASSUME `drv_child bw ctl budget cfr (procedure_resume_step advance) m used t` in
  let ranges = ASSUME `procedure_resume_ranges bw ctl cfr n` in
  REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC (MATCH_MP PROCEDURE_RESUME_CHILD child) THEN
  ASSUME_TAC(MATCH_MP PROCEDURE_RESUME_CHILD_COUNT (CONJ child ranges)) THEN
  REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC (REWRITE_RULE[procedure_resume_ranges] ranges) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[procedure_resume_inputs] (ASSUME `procedure_resume_inputs m ctl n`)) THEN
  SUBGOAL_THEN `val(drv_cw ctl m (if advance then word 2 else word 0)) < n` ASSUME_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `val((bw:num->int64) 0) + 8 * n < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `procedure_activation_read (tmem t) (bw 0) n =
                procedure_activation_read m (bw 0) n` ASSUME_TAC THENL
   [MATCH_MP_TAC PROCEDURE_ACTIVATION_READ_AGREE THEN
    CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
    MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(REWRITE_RULE[drv_child]
      (ASSUME `drv_child bw ctl budget cfr (procedure_resume_step advance) m used t`)))) THEN
    MATCH_MP_TAC DRV_IN_NOT_STACK THEN MAP_EVERY EXISTS_TAC [`(bw:num->int64) 0`;`val((bw:num->int64) 1)`] THEN
    ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[drv_in]) THEN REWRITE_TAC[drv_in] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`t:tisa_state`;`k:num`;`u:tisa_state`;`n:num`] PROCEDURE_PUT_WORD_VECTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `val(procedure_control_word ctl 7) = val(ctl:int64) + 56` ASSUME_TAC THENL
   [REWRITE_TAC[procedure_control_word;ARITH_RULE `8 * 7 = 56`] THEN
    MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `drv_apart (bw 0) (8 * n) (procedure_control_word ctl 7) 8` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[drv_apart]) THEN ASM_REWRITE_TAC[drv_apart] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `procedure_activation_read (drv_after ctl (procedure_resume_step advance) u) (bw 0) n =
                procedure_activation_read (tmem u) (bw 0) n` SUBST1_TAC THENL
   [REWRITE_TAC[drv_after;PROCEDURE_RESUME_STEP_FIELDS] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REWRITE_TAC[GSYM procedure_control_word] THEN MATCH_MP_TAC PROCEDURE_ACTIVATION_READ_WRITE_APART THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PROCEDURE_RESUME_WRITE_CONGR THEN ASM_REWRITE_TAC[]]);;

let PROCEDURE_RESUME_PLAN_RUN = prove
 (`!bw ctl budget cfr m used n res.
    drv_sem (\j. put_word) bw ctl budget cfr procedure_resume_plan 0 m used res /\
    procedure_resume_ranges bw ctl cfr n /\ procedure_resume_inputs m ctl n
    ==> if val budget < val used then res = (word 3,0,m,used)
        else FST res = word 1 /\ FST(SND res) = 2 /\ SND(SND(SND res)) = used /\
             procedure_activation_read (FST(SND(SND res))) (bw 0) n =
             procedure_activation_read
               (write (bytes64(procedure_control_word (bw 0) (val(drv_cw ctl m (word 2)))))
                 (drv_cw ctl m (word 3))
                 (write (bytes64(procedure_control_word (bw 0) (val(drv_cw ctl m (word 0)))))
                   (drv_cw ctl m (word 1)) m)) (bw 0) n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[procedure_resume_plan;drv_sem] THEN BETA_TAC THEN
  ASM_CASES_TAC `val(budget:int64) < val(used:int64)` THENL
   [ASM_REWRITE_TAC[] THEN MESON_TAC[];ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `t1:tisa_state` (X_CHOOSE_THEN `k1:num` (X_CHOOSE_THEN `u1:tisa_state`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tail")))))))
    (CONJUNCTS_THEN ASSUME_TAC)) THEN
  MP_TAC(SPECL [`F`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `m:int64->byte`;`used:int64`;`t1:tisa_state`;`k1:num`;`u1:tisa_state`;`n:num`] PROCEDURE_RESUME_STEP_RUN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`F`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `m:int64->byte`;`used:int64`;`t1:tisa_state`;`k1:num`;`u1:tisa_state`;`n:num`] PROCEDURE_RESUME_BANK_KEPT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "bank") THEN
  ABBREV_TAC `m1 = drv_after ctl (procedure_resume_step F) u1` THEN
  SUBGOAL_THEN `procedure_resume_inputs m1 ctl n /\
                drv_cw ctl m1 (word 2) = drv_cw ctl m (word 2) /\
                drv_cw ctl m1 (word 3) = drv_cw ctl m (word 3)` STRIP_ASSUME_TAC THENL
   [USE_THEN "bank" (fun bank ->
      MAP_EVERY (fun j -> let at_word = SPEC j bank in
        ASSUME_TAC(MP at_word (ARITH_RULE(lhand(concl at_word))))) [`0`;`2`;`3`;`4`;`5`;`6`]) THEN
    REWRITE_TAC[procedure_resume_inputs] THEN
    ASM_REWRITE_TAC[REWRITE_RULE[procedure_resume_inputs] (ASSUME `procedure_resume_inputs m ctl n`)];
    ALL_TAC] THEN
  REMOVE_THEN "tail" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:tisa_state` (X_CHOOSE_THEN `k2:num` (X_CHOOSE_THEN `u2:tisa_state`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "end"))))))) THEN
  MP_TAC(SPECL [`T`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `m1:int64->byte`;`used:int64`;`t2:tisa_state`;`k2:num`;`u2:tisa_state`;`n:num`] PROCEDURE_RESUME_STEP_RUN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "end" MP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[FST;SND] THEN
  MATCH_MP_TAC PROCEDURE_RESUME_WRITE_CONGR THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[procedure_resume_ranges] (ASSUME `procedure_resume_ranges bw ctl cfr n`)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[procedure_resume_inputs] (ASSUME `procedure_resume_inputs m ctl n`)) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let PROCEDURE_RESUME_RETURN_READ = prove
 (`!bw ctl cfr n d plan res m'.
    procedure_resume_ranges bw ctl cfr n /\ val d + 64 <= 2 EXP 64 /\
    drv_apart (bw 0) (8 * n) d 64 /\
    (!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a)
    ==> procedure_activation_read m' (bw 0) n =
        procedure_activation_read (FST(SND(SND res))) (bw 0) n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_resume_ranges] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val((bw:num->int64) 0) + 8 * n <= 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `procedure_activation_read (drv_final d plan res) (bw 0) n` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PROCEDURE_ACTIVATION_READ_AGREE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ASSUME `!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a`) THEN
    MATCH_MP_TAC DRV_IN_NOT_STACK THEN
    MAP_EVERY EXISTS_TAC [`bw 0:int64`;`val(bw 1:int64)`] THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[drv_in]) THEN REWRITE_TAC[drv_in] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC PROCEDURE_ACTIVATION_READ_DRIVER_RETURN THEN ASM_REWRITE_TAC[]]);;

let PROCEDURE_RESUME_CONTINUATION = prove
 (`!program bw ctl budget cfr m used res d plan m' pid clause position cw args pay.
    let nctl = procedure_program_control_count program in
    let h = native_abi_ProcedureActivationHeaderWords in
    let base = bw 0 in
    let n = h + nctl in
    let dst = val(EL 17 (EL position (EL clause (EL pid program)))) in
    drv_sem (\j. put_word) bw ctl budget cfr procedure_resume_plan 0 m used res /\
    procedure_resume_ranges bw ctl cfr n /\ procedure_resume_inputs m ctl n /\
    val d + 64 <= 2 EXP 64 /\ drv_apart base (8 * n) d 64 /\
    (!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a) /\
    SUC position < 2 EXP 64 /\ pay < 2 EXP 64 /\ position < LENGTH(EL clause (EL pid program)) /\
    procedure_work_header m base pid clause position args /\
    procedure_work_waiting m (procedure_control_word base h) nctl cw dst /\
    procedure_controls_supported nctl cw /\
    drv_cw ctl m (word 0) = word(h + dst) /\ drv_cw ctl m (word 1) = word pay /\
    drv_cw ctl m (word 2) = word native_abi_ProcedureActivation_position /\
    drv_cw ctl m (word 3) = word(SUC position)
    ==> if val budget < val used then
          res = (word 3,0,m,used) /\
          procedure_activation_read m' base n = procedure_activation_read m base n
        else FST res = word 1 /\ FST(SND res) = 2 /\ SND(SND(SND res)) = used /\
          procedure_controller_after (procedure_cursor_frame program pid clause position cw args) 1 pay =
          ProcedureRun (procedure_activation_decode program nctl (procedure_activation_read m' base n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `nctl = procedure_program_control_count program` THEN
  ABBREV_TAC `dst = val(EL 17 (EL position (EL clause (EL pid program))):int64)` THEN
  ABBREV_TAC `n = native_abi_ProcedureActivationHeaderWords + nctl` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`cfr:int64`;`n:num`;`d:int64`;`plan:int64`;
    `res:int64#num#(int64->byte)#int64`;`m':int64->byte`] PROCEDURE_RESUME_RETURN_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`m:int64->byte`;`used:int64`;
    `n:num`;`res:int64#num#(int64->byte)#int64`] PROCEDURE_RESUME_PLAN_RUN) THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `val(budget:int64) < val(used:int64)` THENL
   [ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FST;SND];
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[procedure_resume_ranges] (ASSUME `procedure_resume_ranges bw ctl cfr n`)) THEN
  SUBGOAL_THEN `val(bw 0:int64) + procedure_activation_stride nctl < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ASSUME `native_abi_ProcedureActivationHeaderWords + nctl = n`) THEN
    REWRITE_TAC[NATIVE_ABI_ProcedureActivationHeaderWords;PROCEDURE_ACTIVATION_STRIDE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`program:(((int64 list)list)list)list`;`m:int64->byte`;`bw 0:int64`;`pid:num`;
    `clause:num`;`position:num`;`cw:num->num`;`args:num list`;`pay:num`] PROCEDURE_RESUME_PATCH) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `native_abi_ProcedureActivationHeaderWords + dst < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ASSUME `native_abi_ProcedureActivationHeaderWords + nctl = n`) THEN
    MP_TAC(CONJUNCT1(REWRITE_RULE[procedure_work_waiting]
      (ASSUME `procedure_work_waiting m
        (procedure_control_word (bw 0) native_abi_ProcedureActivationHeaderWords) nctl cw dst`))) THEN
    ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[NATIVE_ABI_ProcedureActivation_position;VAL_WORD;DIMINDEX_64;MOD_LT;
    ARITH_RULE `2 < 2 EXP 64`;procedure_control_word;DRV_ADDR_ASSOC;LEFT_ADD_DISTRIB]);;

let PROCEDURE_RESUME_PLAN_KEEPS = prove
 (`!bw ctl budget cfr m used res.
    drv_sem (\j. put_word) bw ctl budget cfr procedure_resume_plan 0 m used res /\
    val ctl + 64 <= 2 EXP 64
    ==> !a. ~drv_stack cfr a /\ ~drv_in a (bw 0) (val(bw 1)) /\ ~drv_in a ctl 64
      ==> FST(SND(SND res)) a = m a`,
  let fixed_step = prove
   (`!s (writable:A->num->bool) outside.
       (!st r. st = s /\ writable st r ==> outside st r) <=> (!r. writable s r ==> outside s r)`,
    MESON_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `a:int64` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~drv_in a (word_add ctl (word 56)) 8` ASSUME_TAC THENL
   [REWRITE_TAC[drv_in] THEN
    SUBGOAL_THEN `val(word_add ctl (word 56):int64) = val ctl + 56` SUBST1_TAC THENL
     [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;
      RULE_ASSUM_TAC(REWRITE_RULE[drv_in]) THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(\j:num. put_word)`;`bw:num->int64`;`ctl:int64`;`8`;`budget:int64`;
    `cfr:int64`;`procedure_resume_plan`;`0`;`m:int64->byte`;`used:int64`;
    `res:int64#num#(int64->byte)#int64`] DRV_SEM_KEEPS) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `8 * 8 = 64`] THEN
  REWRITE_TAC[procedure_resume_plan;MEM;PROCEDURE_RESUME_STEP_FIELDS;
    TAUT `(p \/ q) /\ r ==> s <=> (p /\ r ==> s) /\ (q /\ r ==> s)`;
    TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;
    FORALL_AND_THM;FORALL_UNWIND_THM2;PUT_WORD_LEAF_WF;fixed_step] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[PROCEDURE_RESUME_STEP_FIELDS;PROCEDURE_RESUME_PUT_WRITABLE;FORALL_UNWIND_THM2] THEN
  DISCH_THEN(MP_TAC o SPEC `a:int64`) THEN ASM_REWRITE_TAC[]);;

let procedure_resume_stack_ranges = new_definition
 `procedure_resume_stack_ranges work extent nctl depth bw ctl cfr d <=>
    let stride = procedure_activation_stride nctl in
    val work + extent < 2 EXP 64 /\ depth < procedure_capacity extent stride /\
    bw 0 = procedure_frame_base work stride depth /\ val(bw 1) = stride /\
    drv_apart (word_sub cfr (word 48)) 304 work extent /\
    drv_apart work extent ctl 64 /\ drv_apart work extent d 64`;;

let PROCEDURE_RESUME_STACK_KEPT = prove
 (`!work extent depth program bw ctl budget cfr m used res d plan m'.
    let nctl = procedure_program_control_count program in
    drv_sem (\j. put_word) bw ctl budget cfr procedure_resume_plan 0 m used res /\
    procedure_resume_stack_ranges work extent nctl depth bw ctl cfr d /\
    48 <= val cfr /\ val ctl + 64 <= 2 EXP 64 /\ val d + 64 <= 2 EXP 64 /\
    (!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a)
    ==> procedure_work_stack_read m' work nctl program depth =
        procedure_work_stack_read m work nctl program depth`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `nctl = procedure_program_control_count program` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[procedure_resume_stack_ranges;LET_DEF;LET_END_DEF]
    (ASSUME `procedure_resume_stack_ranges work extent nctl depth bw ctl cfr d`)) THEN
  MATCH_MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF]
    (SPECL [`m:int64->byte`;`m':int64->byte`;`work:int64`;`extent:num`;
      `nctl:num`;`program:(((int64 list)list)list)list`;`depth:num`] PROCEDURE_WORK_STACK_KEEP_PREFIX)) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:int64` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~drv_stack cfr a /\ ~drv_in a ctl 64 /\ ~drv_in a d 64` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DRV_IN_NOT_STACK THEN MAP_EVERY EXISTS_TAC [`work:int64`;`extent:num`] THEN ASM_REWRITE_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[drv_in;drv_apart]) THEN REWRITE_TAC[drv_in] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `FST(SND(SND(res:int64#num#(int64->byte)#int64))) a` THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS `drv_final d plan res a` THEN ASM_SIMP_TAC[ZINIT_FINAL_BYTE];
    MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
      `m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`] PROCEDURE_RESUME_PLAN_KEEPS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `a:int64`) THEN ASM_REWRITE_TAC[]]);;
