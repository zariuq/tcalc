(* A statement preserves every register outside its syntactic destinations,
   including when a guard stops a loop or a return updates the ABI frame. *)

needs "native/hol/tisa_wp.ml";;

let tisa_instr_preserves_reg = new_recursive_definition tisa_instr_RECURSION
 `(tisa_instr_preserves_reg (TImm t d imm) r <=> ~(r = d)) /\
  (tisa_instr_preserves_reg (TMov t d a) r <=> ~(r = d)) /\
  (tisa_instr_preserves_reg (TBin bin t d a b) r <=> ~(r = d)) /\
  (tisa_instr_preserves_reg (TShift shift t d a n) r <=> ~(r = d)) /\
  (tisa_instr_preserves_reg (TExtract t d a l n) r <=> ~(r = d)) /\
  (tisa_instr_preserves_reg (TCmp c t d a rhs) r <=> ~(r = d)) /\
  (tisa_instr_preserves_reg (TSelect t d k a b) r <=> ~(r = d)) /\
  (tisa_instr_preserves_reg (TAddr area d p ix scale off) r <=> ~(r = d)) /\
  (tisa_instr_preserves_reg (TLoad t w area d p off) r <=> ~(r = d)) /\
  (tisa_instr_preserves_reg (TLoadFrame t d i) r <=> ~(r = d)) /\
  (tisa_instr_preserves_reg (TStore w area p off v) r <=> T)`;;

let tisa_stmt_preserves_reg = new_recursive_definition tisa_stmt_RECURSION
 `(tisa_stmt_preserves_reg TSkip r <=> T) /\
  (tisa_stmt_preserves_reg (TInstr i) r <=> tisa_instr_preserves_reg i r) /\
  (tisa_stmt_preserves_reg (TSeq a b) r <=>
    tisa_stmt_preserves_reg a r /\ tisa_stmt_preserves_reg b r) /\
  (tisa_stmt_preserves_reg (TIf k a b) r <=>
    tisa_stmt_preserves_reg a r /\ tisa_stmt_preserves_reg b r) /\
  (tisa_stmt_preserves_reg (TCountLoop x n cap body) r <=>
    ~(r = x) /\ tisa_stmt_preserves_reg body r) /\
  (tisa_stmt_preserves_reg (TEarlyLoop x n k cap body) r <=>
    ~(r = x) /\ tisa_stmt_preserves_reg body r) /\
  (tisa_stmt_preserves_reg (TReturn out v) r <=> T) /\
  (tisa_stmt_preserves_reg (TFund n) r <=> T)`;;

let TISA_FAIL_REGISTERS = prove
 (`!out st. tregs(tisa_state_of(tisa_fail out st)) = tregs st`,
  REWRITE_TAC[TISA_FAIL_STOP; tisa_state_of; tisa_failst; tisa_setfword; TISA_TREGS_STORE]);;

let TISA_INSTR_REGISTER_FRAME = prove
 (`!r i st. tisa_instr_preserves_reg i r
      ==> tregs(tisa_state_of(tisa_instr i st)) r = tregs st r`,
  GEN_TAC THEN MATCH_MP_TAC tisa_instr_INDUCT THEN
  REWRITE_TAC[tisa_instr_preserves_reg; tisa_instr] THEN
  REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[tisa_state_of; TISA_FAIL_REGISTERS; TISA_TREGS_SETREG; TISA_TREGS_STORE]);;

let TISA_REGISTER_FRAME_THEN = prove
 (`!r res f. (!st. tregs(tisa_state_of(f st)) r = tregs st r)
       ==> tregs(tisa_state_of(tisa_then res f)) r = tregs(tisa_state_of res) r`,
  GEN_TAC THEN MATCH_MP_TAC tisa_result_INDUCT THEN
  REWRITE_TAC[tisa_then; tisa_state_of] THEN MESON_TAC[]);;

let TISA_REGISTER_FRAME_EARLY_CHECK = prove
 (`!r k st f. tregs(tisa_state_of(f st)) r = tregs st r
       ==> tregs(tisa_state_of(tisa_early_check k st f)) r = tregs st r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tisa_early_check] THEN DISCH_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[tisa_state_of; TISA_FAIL_REGISTERS]);;

let TISA_REGISTER_FRAME_COUNT_ITER = prove
 (`!m r f x j st. ~(r = x) /\ (!s. tregs(tisa_state_of(f s)) r = tregs s r)
      ==> tregs(tisa_state_of(tisa_count_iter m f x j st)) r = tregs st r`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[tisa_count_iter; tisa_state_of; TISA_TREGS_SETREG] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `tregs(tisa_state_of(f(tisa_setreg x (word j) st))) r` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TISA_REGISTER_FRAME_THEN THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[TISA_TREGS_SETREG]]);;

let TISA_REGISTER_FRAME_EARLY_ITER = prove
 (`!m r f x k j st. ~(r = x) /\ (!s. tregs(tisa_state_of(f s)) r = tregs s r)
      ==> tregs(tisa_state_of(tisa_early_iter m f x k j st)) r = tregs st r`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[tisa_early_iter; tisa_state_of; TISA_TREGS_SETREG] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `tregs(tisa_setreg x (word j) st) r` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[TISA_TREGS_SETREG]] THEN
  MATCH_MP_TAC TISA_REGISTER_FRAME_EARLY_CHECK THEN BETA_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `tregs(tisa_state_of(f(tisa_setreg x (word j) st))) r` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TISA_REGISTER_FRAME_THEN THEN BETA_TAC THEN
    GEN_TAC THEN MATCH_MP_TAC TISA_REGISTER_FRAME_EARLY_CHECK THEN BETA_TAC THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]]);;

let TISA_REGISTER_FRAME = prove
 (`!r body st. tisa_stmt_preserves_reg body r
       ==> tregs(tisa_state_of(tisa_exec body st)) r = tregs st r`,
  GEN_TAC THEN MATCH_MP_TAC tisa_stmt_INDUCT THEN
  REWRITE_TAC[tisa_stmt_preserves_reg; tisa_exec] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tisa_state_of];
    MESON_TAC[TISA_INSTR_REGISTER_FRAME];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `tregs(tisa_state_of(tisa_exec a0 st)) r` THEN
    CONJ_TAC THENL [MATCH_MP_TAC TISA_REGISTER_FRAME_THEN THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[TISA_FAIL_REGISTERS];
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[TISA_FAIL_REGISTERS] THEN
    MATCH_MP_TAC TISA_REGISTER_FRAME_COUNT_ITER THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[TISA_FAIL_REGISTERS] THEN
    MATCH_MP_TAC TISA_REGISTER_FRAME_EARLY_ITER THEN ASM_SIMP_TAC[];
    REWRITE_TAC[TISA_FINISH_STOP; tisa_state_of; TISA_TREGS_FINST];
    REWRITE_TAC[tisa_fund] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[TISA_FAIL_REGISTERS; tisa_state_of; tisa_setfword; TISA_TREGS_STORE]]);;
