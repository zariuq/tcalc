(* Use the existing bounded word writer for each of the resume patches. *)
needs "native/procedures/procedure_resume_memory.ml";;
needs "native/hol/put_word_mark_tail.ml";;

let PROCEDURE_PUT_WORD_VECTOR = prove
 (`!t k u n.
    tisa_entry_ok put_word t /\ tisa_run put_word t = TStop k u /\
    tregs t 1 = word 1 /\ tregs t 2 = word 0 /\
    n = val(tisa_read t (tisa_base t 1) 8) /\ val(tisa_fword t 22) < n /\
    8 * n <= val(tisa_len t 0)
    ==> tisa_fword u 18 = word 1 /\ tisa_fword u 19 = tisa_fword t 23 /\
        tisa_fword u 21 = tisa_fword t 21 /\
        procedure_activation_read (tmem u) (tisa_base t 0) n =
        procedure_activation_read
          (write (bytes64(procedure_control_word (tisa_base t 0) (val(tisa_fword t 22))))
                 (tisa_fword t 23) (tmem t)) (tisa_base t 0) n`,
  let read_length = prove
   (`!m base n. LENGTH(procedure_activation_read m base n) = n`,
    REWRITE_TAC[procedure_activation_read;LENGTH_LIST_OF_SEQ]) in
  let entry_sep = prove
   (`!prog t. LENGTH(tisa_decls prog) <= 9 /\ tisa_entry_ok prog t
      ==> tisa_frame_sep (tisa_decls prog) t`,
    GEN_TAC THEN ONCE_REWRITE_TAC[TISA_PROG_CASES] THEN REWRITE_TAC[tisa_decls] THEN
    MESON_TAC[TISA_ENTRY_FRAME_SEP]) in
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `tisa_frame_sep (tisa_decls put_word) t` ASSUME_TAC THENL
   [MATCH_MP_TAC entry_sep THEN ASM_REWRITE_TAC[PUT_WORD_DECLS;LENGTH] THEN ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `tisa_keeps (tisa_decls put_word) t u` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL [`put_word`;`t:tisa_state`;`k:num`;`u:tisa_state`] TISA_RUN_KEEPS) THEN
    ASM_REWRITE_TAC[PUT_WORD_LEAF_WF];ALL_TAC] THEN
  SUBGOAL_THEN `tisa_base u 0 = tisa_base t 0 /\ tisa_len u 0 = tisa_len t 0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL [`tisa_decls put_word`;`t:tisa_state`;`u:tisa_state`;`0`] TISA_KEEPS_REGIONS) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[PUT_WORD_DECLS;tisa_readable;EL;HD;LENGTH;FST;ARITH_EQ;
      ARITH_RULE `0 < SUC(SUC 0)`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t:tisa_state`;`k:num`;`u:tisa_state`;`n:num`] PUT_WORD_MARK_EXACT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `k = 1` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[LIST_EQ;read_length] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  (ASSUME_TAC o el 1 o CONJUNCTS o MATCH_MP PUT_WORD_ENTRY)
    (ASSUME `tisa_entry_ok put_word t`) THEN
  SUBGOAL_THEN `val(tisa_base t 0) + 8 * n < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[procedure_activation_read;EL_LIST_OF_SEQ] THEN
  ASM_CASES_TAC `j = val(tisa_fword t 22)` THENL
   [ASM_REWRITE_TAC[DRV_WORD_WRITE_SAME] THEN ASM_SIMP_TAC[procedure_control_word;drv_word;GSYM tisa_read];
    ALL_TAC] THEN
  MP_TAC(SPECL [`tisa_base t 0`;`n:num`;`j:num`;`val(tisa_fword t 22)`;`tisa_fword t 23`;`tmem t`]
    PROCEDURE_CONTROL_WRITE_OTHER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[procedure_control_word;drv_word;GSYM tisa_read] THEN
  AP_TERM_TAC THEN
  MP_TAC(SPECL [`t:tisa_state`;`k:num`;`u:tisa_state`] PUT_WORD_TABLE_KEPT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num`) THEN CONV_TAC WORD_REDUCE_CONV THEN
  ASM_REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES] THEN ANTS_TAC THENL [ASM_ARITH_TAC;REWRITE_TAC[]]);;
