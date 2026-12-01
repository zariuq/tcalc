needs "native/hol/tisa_wp_fund.ml";;
needs "native/hol/tisa_wp_early.ml";;

let tisa_fund_free = define
 `(tisa_fund_free TSkip <=> T) /\
  (tisa_fund_free (TInstr i) <=> T) /\
  (tisa_fund_free (TSeq a b) <=> tisa_fund_free a /\ tisa_fund_free b) /\
  (tisa_fund_free (TIf c a b) <=> tisa_fund_free a /\ tisa_fund_free b) /\
  (tisa_fund_free (TCountLoop x n cap body) <=> tisa_fund_free body) /\
  (tisa_fund_free (TEarlyLoop x n k cap body) <=> tisa_fund_free body) /\
  (tisa_fund_free (TReturn k r) <=> T) /\
  (tisa_fund_free (TFund n) <=> F)`;;

let tisa_receipt_frame = new_definition
 `tisa_receipt_frame decls receipt s <=>
    tisa_frame_sep decls s /\ tisa_fword s 21 = receipt`;;

let TISA_RECEIPT_FRAME_SETREG = prove
 (`!decls receipt t d v. tisa_receipt_frame decls receipt t /\ ~(d = 0)
                         ==> tisa_receipt_frame decls receipt (tisa_setreg d v t)`,
  REWRITE_TAC[tisa_receipt_frame] THEN
  MESON_TAC[TISA_KEEPS_SETREG;TISA_KEEPS_WRITABLE;TISA_FWORD_SETREG]);;

let TISA_RECEIPT_FRAME_FINISH = prove
 (`!decls receipt t k v. tisa_receipt_frame decls receipt t
                         ==> tisa_receipt_frame decls receipt (tisa_finst k v t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tisa_receipt_frame] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[TISA_KEEPS_FINISH;TISA_KEEPS_WRITABLE;TISA_FINISH_STOP;tisa_state_of];
    SUBGOAL_THEN `val(tregs t 0) + 192 <= 2 EXP 64` ASSUME_TAC THENL
     [ASM_MESON_TAC[tisa_frame_sep];ASM_SIMP_TAC[TISA_FWORD_FINST;ARITH]]]);;

let TISA_RECEIPT_FRAME_FAIL = prove
 (`!decls receipt t k. tisa_receipt_frame decls receipt t
                         ==> tisa_receipt_frame decls receipt (tisa_state_of (tisa_fail k t))`,
  SIMP_TAC[TISA_FAIL_STOP;tisa_state_of;TISA_FAILST_FINST;TISA_RECEIPT_FRAME_FINISH]);;

let TISA_RECEIPT_FRAME_STORE = prove
 (`!decls receipt t r (a:int64) w (v:int64).
     tisa_receipt_frame decls receipt t /\ tisa_rw decls r /\ val a + w <= 2 EXP 64 /\
     (!b:int64. val a <= val b /\ val b < val a + w
         ==> val(tisa_base t r) <= val b /\ val b < val(tisa_base t r) + val(tisa_len t r))
     ==> tisa_receipt_frame decls receipt (tisa_store a w v t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tisa_receipt_frame] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN CONJ_TAC THENL
   [SUBGOAL_THEN `tisa_keeps decls t (tisa_store a w v t)` MP_TAC THENL
     [MATCH_MP_TAC TISA_KEEPS_STORE THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[tisa_writable] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[TISA_KEEPS_WRITABLE]];
    STRIP_ASSUME_TAC(REWRITE_RULE[tisa_frame_sep] (ASSUME `tisa_frame_sep decls t`)) THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM(ASSUME `tisa_fword t 21 = receipt`)] THEN
    MATCH_MP_TAC TISA_FWORD_STORE_APART THEN ASM_REWRITE_TAC[ARITH] THEN
    X_GEN_TAC `b:int64` THEN DISCH_TAC THEN
    SUBGOAL_THEN `val(tisa_len t r) = 0 \/
        val(tisa_base t r) + val(tisa_len t r) <= val(tregs t 0) \/
        val(tregs t 0) + 192 <= val(tisa_base t r)` MP_TAC THENL
     [ASM_MESON_TAC[];
      SUBGOAL_THEN `val(tisa_base t r) <= val(b:int64) /\
        val b < val(tisa_base t r) + val(tisa_len t r)` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[];ASM_ARITH_TAC]]]);;

let TISA_RECEIPT_FRAME_INSTR = prove
 (`!decls i receipt t. tisa_instr_ok decls i /\ tisa_receipt_frame decls receipt t
                       ==> tisa_receipt_frame decls receipt (tisa_state_of (tisa_instr i t))`,
  GEN_TAC THEN MATCH_MP_TAC tisa_instr_INDUCT THEN
  REWRITE_TAC[tisa_instr_ok;tisa_instr] THEN REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
  ASM_SIMP_TAC[tisa_state_of;TISA_RECEIPT_FRAME_FAIL;TISA_RECEIPT_FRAME_SETREG] THEN
  MATCH_MP_TAC TISA_RECEIPT_FRAME_STORE THEN EXISTS_TAC `a1:num` THEN ASM_REWRITE_TAC[] THEN
  ASSUME_TAC(CONJUNCT1(REWRITE_RULE[tisa_receipt_frame] (ASSUME `tisa_receipt_frame decls receipt t`))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tisa_inside]) THEN
  SUBGOAL_THEN `val(tisa_base t a1) + val(tisa_len t a1) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_MESON_TAC[TISA_SEP_BOUND;TISA_RW_READABLE]; ALL_TAC] THEN
  MP_TAC(SPECL [`tisa_ea t a2 a3`;`a0:num`;`tisa_base t a1`;`tisa_len t a1`] TISA_IWORD_RANGE) THEN
  ASM_REWRITE_TAC[]);;

let TISA_RWP_SAME_STATE_PREDICATE = prove
 (`!r (P:tisa_state->bool). tisa_rwp r P (\k:num. P) <=> P(tisa_state_of r)`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `r:tisa_result` TISA_RESULT_CASES) THEN
  REWRITE_TAC[tisa_state_of;TISA_RWP_CONT;TISA_RWP_STOP]);;

let TISA_FUND_FREE_WP = prove
 (`!S decls receipt t.
     tisa_stmt_ok decls S /\ tisa_fund_free S /\ tisa_receipt_frame decls receipt t
     ==> tisa_wp S (tisa_receipt_frame decls receipt) (\k:num. tisa_receipt_frame decls receipt) t`,
  let invariant = `\(n:num) (j:num). tisa_receipt_frame decls receipt` in
  let lift =
    MATCH_MP_TAC TISA_WP_MONO THEN MAP_EVERY EXISTS_TAC
     [`tisa_receipt_frame decls receipt`;`\k:num. tisa_receipt_frame decls receipt`] in
  MATCH_MP_TAC tisa_stmt_INDUCT THEN REWRITE_TAC[tisa_stmt_ok;tisa_fund_free] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[TISA_WP_SKIP];
    SIMP_TAC[TISA_WP_INSTR;TISA_RWP_SAME_STATE_PREDICATE;TISA_RECEIPT_FRAME_INSTR];
    REPEAT STRIP_TAC THEN REWRITE_TAC[TISA_WP_SEQ] THEN lift THEN BETA_TAC THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[TISA_WP_IF] THEN REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[TISA_FAILST_FINST;TISA_RECEIPT_FRAME_FINISH] THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPEC invariant TISA_WP_COUNT_LOOP) THEN BETA_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[TISA_FAILST_FINST;TISA_RECEIPT_FRAME_FINISH];
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[TISA_RECEIPT_FRAME_SETREG];
      ASM_MESON_TAC[TISA_RECEIPT_FRAME_SETREG]];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPEC invariant TISA_WP_EARLY_LOOP) THEN BETA_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[TISA_FAILST_FINST;TISA_RECEIPT_FRAME_FINISH];
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN TRY lift THEN BETA_TAC THEN
      ASM_MESON_TAC[TISA_RECEIPT_FRAME_SETREG;TISA_FAILST_FINST;TISA_RECEIPT_FRAME_FINISH];
      ASM_MESON_TAC[TISA_RECEIPT_FRAME_SETREG]];
    SIMP_TAC[TISA_WP_RETURN;TISA_RECEIPT_FRAME_FINISH]]);;

let TISA_FUND_FREE_RUN = prove
 (`!prog t k u.
     tisa_leaf_wf prog /\ tisa_fund_free (tisa_root prog) /\ tisa_entry_ok prog t /\
     tisa_run prog t = TStop k u
     ==> tisa_fword u 21 = tisa_fword t 21`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let pred = `tisa_receipt_frame (tisa_decls prog) (tisa_fword t 21)` in
  SUBGOAL_THEN `tisa_frame_sep (tisa_decls prog) t` ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_ENTRY_FRAME_SEP THEN MAP_EVERY EXISTS_TAC
     [`tisa_inits prog`;`tisa_root prog`] THEN
    ASM_REWRITE_TAC[GSYM TISA_PROG_CASES] THEN ASM_MESON_TAC[tisa_leaf_wf];
    ALL_TAC] THEN
  MP_TAC(SPECL [`tisa_root prog`;`tisa_decls prog`;`tisa_fword t 21`;`t:tisa_state`] TISA_FUND_FREE_WP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[tisa_receipt_frame] THEN ASM_MESON_TAC[tisa_leaf_wf];
    REWRITE_TAC[tisa_wp] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `tisa_rwp (tisa_run prog t) (tisa_receipt_frame (tisa_decls prog) (tisa_fword t 21))
      (\k:num. tisa_receipt_frame (tisa_decls prog) (tisa_fword t 21))` MP_TAC THENL
   [REWRITE_TAC[tisa_run] THEN ASM_REWRITE_TAC[TISA_RWP_THEN] THEN
    MATCH_MP_TAC(REWRITE_RULE[GSYM IMP_CONJ] TISA_RWP_MONO_Q) THEN
    EXISTS_TAC pred THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
    SIMP_TAC[TISA_FAIL_STOP;TISA_RWP_STOP;TISA_FAILST_FINST;TISA_RECEIPT_FRAME_FINISH];
    ASM_REWRITE_TAC[TISA_RWP_STOP;tisa_receipt_frame] THEN MESON_TAC[]]);;
