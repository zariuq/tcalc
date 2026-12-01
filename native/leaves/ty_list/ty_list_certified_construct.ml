(* Start with a lookup-only empty tail, then certify the complete reservation log. *)

needs "native/leaves/ty_list/ty_list_construct.ml";;
needs "native/leaves/ty_list/ty_list_certified_plan.ml";;

let TY_LIST_SEARCH_DISABLED_LOG = prove
 (`!st u old log.
      ty_list_reservation_plan st old log /\ ty_list_word st 7 112 = word 0 /\
      tisa_exec ty_list_search st = TCont u
      ==> ty_list_reservation_plan u old log`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
               TY_LIST_SEARCH_FIRST_EMPTY_RUN) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let TY_LIST_EMPTY_SEED_DENIED_CONTROL = prove
 (`!st. ty_list_reservation_plan st 0 [] /\ ty_list_word st 7 112 = word 0
      ==> tisa_wp ty_list_search (\u. F) (\k u. k = 2) st`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `0`; `[]:((int64#int64)#num)list`] TY_LIST_SEARCH_WP) THEN
  ASM_REWRITE_TAC[tisa_wp; tisa_rwp] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `u:tisa_state` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ty_list_reservation_plan u 0 []` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`st:tisa_state`; `u:tisa_state`; `0`; `[]:((int64#int64)#num)list`]
                        TY_LIST_SEARCH_DISABLED_LOG) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let pick = CONJUNCT1(MP (SPEC `u:tisa_state` th) (ASSUME `tisa_exec ty_list_search st = TCont u`)) in
    (X_CHOOSE_THEN `log:((int64#int64)#num)list` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))
      (CONJUNCT2(REWRITE_RULE[ty_list_search_pick] pick))) THEN
  SUBGOAL_THEN `log:((int64#int64)#num)list = []` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`u:tisa_state`; `0`; `log:((int64#int64)#num)list`;
                         `[]:((int64#int64)#num)list`] TY_LIST_RESERVATION_UNIQUE) THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `val(ty_list_word u 7 64) < 0 + LENGTH(log:((int64#int64)#num)list)` THEN
    ASM_REWRITE_TAC[LENGTH; ADD_CLAUSES; LT]]);;

let TY_LIST_TAIL_VALUES_ALLOWED = prove
 (`!st ok. ALL ok (ty_list_tail_values st) <=>
           !i. i < ty_list_length st ==> ok(ty_list_type_at st i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_tail_values; GSYM ALL_EL; LENGTH_LIST_OF_SEQ] THEN
  SIMP_TAC[EL_LIST_OF_SEQ]);;

let TY_LIST_CONSTRUCT_CERTIFIES_LOG = prove
 (`!st u old log ok.
      ty_list_plan_inputs st old /\ ty_list_reservation_plan st old [] /\
      ty_list_request st = (word 2,word 0) /\ ty_list_word st 7 112 = word 0 /\
      ALL ok (ty_list_tail_values st) /\ ty_list_reservation_plan u old log /\
      tisa_exec (TSeq ty_list_search (TSeq ty_list_enable_append ty_list_plan_all)) st = TCont u
      ==> ty_list_certifies_log st old ok [] log`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[TY_LIST_EXEC_SEQUENCE; TISA_THEN_CONT_EQ; BETA_THM]
    (ASSUME `tisa_exec (TSeq ty_list_search (TSeq ty_list_enable_append ty_list_plan_all)) st = TCont u`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:tisa_state` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `v:tisa_state` (CONJUNCTS_THEN ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `[]:((int64#int64)#num)list`] TY_LIST_SEARCH_WP) THEN
  ASM_REWRITE_TAC[tisa_wp; TISA_RWP_CONT; ty_list_search_pick] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `seed:((int64#int64)#num)list`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) ASSUME_TAC) THEN
  SUBGOAL_THEN `ty_list_reservation_plan s old []` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`st:tisa_state`; `s:tisa_state`; `old:num`; `[]:((int64#int64)#num)list`]
                        TY_LIST_SEARCH_DISABLED_LOG) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `seed:((int64#int64)#num)list = []` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC (SPECL [`s:tisa_state`; `old:num`; `seed:((int64#int64)#num)list`;
                         `[]:((int64#int64)#num)list`] TY_LIST_RESERVATION_UNIQUE) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `tisa_frame_sep ty_list_scratch_decls st /\ ty_list_commit_geometry st /\
                old <= val(tisa_len st 0) DIV 16` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_plan_inputs; ty_list_reservation_plan; LENGTH; ADD_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `tisa_keeps ty_list_scratch_decls st s` ASSUME_TAC THENL
   [MP_TAC(SPECL [`ty_list_search`; `ty_list_scratch_decls`; `st:tisa_state`] TISA_KEEPS_EXEC) THEN
    ASM_REWRITE_TAC[tisa_state_of] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(REWRITE_RULE[ty_list_prepare; tisa_stmt_ok] TY_LIST_PREPARE_WF) THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`st:tisa_state`; `s:tisa_state`] TY_LIST_PLAN_HEADER_INTERVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `s:tisa_state`; `old:num`] TY_LIST_PLAN_INPUTS_KEEP_INTERVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `tisa_frame_sep ty_list_scratch_decls s /\ ty_list_commit_geometry s /\
                old <= val(tisa_len s 0) DIV 16` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_plan_inputs; ty_list_reservation_plan; LENGTH; ADD_CLAUSES]; ALL_TAC] THEN
  MP_TAC(SPECL [`s:tisa_state`; `v:tisa_state`; `old:num`; `[]:((int64#int64)#num)list`]
               TY_LIST_ENABLE_APPEND_CONT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:tisa_state`; `v:tisa_state`; `old:num`] TY_LIST_PLAN_INPUTS_KEEP_INTERVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty_list_row_key v old [] = ty_list_row_key s old []` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN MATCH_MP_TAC TY_LIST_PROBE_ROW_KEEP THEN
    ASM_REWRITE_TAC[TY_LIST_PROBE_KEEPS_SCRATCH]; ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_chain [] (old + LENGTH([]:((int64#int64)#num)list))
                  (ty_list_row_key v old []) (val(ty_list_word v 7 64))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ty_list_chain]; ALL_TAC] THEN
  SUBGOAL_THEN `tisa_keeps ty_list_scratch_decls st v` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL [`ty_list_scratch_decls`; `st:tisa_state`; `s:tisa_state`; `v:tisa_state`]
                       TISA_KEEPS_TRANS) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < ty_list_length v ==> (ok:int64->bool)(ty_list_type_at v i)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM TY_LIST_TAIL_VALUES_ALLOWED] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`v:tisa_state`; `old:num`; `[]:((int64#int64)#num)list`; `ok:int64->bool`; `[]:int64 list`]
               TY_LIST_PLAN_CERTIFIED_ALL_WP) THEN
  ASM_REWRITE_TAC[ALL; tisa_wp; TISA_RWP_CONT; ty_list_plan_certified; APPEND] THEN
  DISCH_THEN(MP_TAC o SPEC `log:((int64#int64)#num)list` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`log:((int64#int64)#num)list`; `st:tisa_state`; `v:tisa_state`; `old:num`;
                 `ok:int64->bool`; `[]:((int64#int64)#num)list`] TY_LIST_CERTIFIES_LOG_KEEP) THEN
  ASM_REWRITE_TAC[]);;
