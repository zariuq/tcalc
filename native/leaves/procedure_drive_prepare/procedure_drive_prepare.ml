needs "native/leaves/common/leaf_lib.ml";;
needs "native/abi/native_abi_decl_load.ml";;
needs "native/leaves/procedure_drive_prepare/procedure_drive_prepare_program.ml";;

let PROCEDURE_DRIVE_PREPARE_DECLS = prove
 (`tisa_decls procedure_drive_prepare = [(1,0,8);(1,0,8);(1,0,8);(1,0,8);(2,64,8)]`,
  REWRITE_TAC[PROCEDURE_DRIVE_PREPARE_TERM;tisa_decls]);;

let PROCEDURE_DRIVE_PREPARE_WF = prove
 (`tisa_leaf_wf procedure_drive_prepare`,
  LEAF_WF_TAC PROCEDURE_DRIVE_PREPARE_DECLS PROCEDURE_DRIVE_PREPARE_TERM);;

let procedure_drive_prepare_bounds = new_definition
 `procedure_drive_prepare_bounds t <=>
    val(tisa_fword t 22) <= val(tisa_fword t 23) /\
    native_abi_StepBytes * val(tisa_fword t 23) <= val(tisa_len t 0)`;;

let procedure_drive_prepare_words = new_definition
 `procedure_drive_prepare_words t =
    let first = word_add (tisa_base t 0) (word(native_abi_StepBytes * val(tisa_fword t 22))) in
    let limit = word_add (tisa_base t 0) (word(native_abi_StepBytes * val(tisa_fword t 23))) in
    [first;limit;tisa_base t 1;tisa_base t 2;tisa_base t 3;tisa_fword t 20;tisa_fword t 21;first]`;;

let procedure_drive_prepare_mem = new_definition
 `procedure_drive_prepare_mem t =
    ITLIST (\i st. tisa_store (word_add (tisa_base t 4) (word(8 * i))) 8
                  (EL i (procedure_drive_prepare_words t)) st)
      [7;6;5;4;3;2;1;0] t`;;

let procedure_drive_prepare_post = new_definition
 `procedure_drive_prepare_post t k u <=>
    tisa_fword u 18 = word k /\ tisa_fword u 19 = word 0 /\
    tisa_fword u 20 = tisa_fword t 20 /\ tisa_fword u 21 = tisa_fword t 21 /\
    if procedure_drive_prepare_bounds t then
       k = 1 /\ tmem u = tmem(tisa_finst 1 (word 0) (procedure_drive_prepare_mem t))
    else k = 2 /\ tmem u = tmem(tisa_finst 2 (word 0) t)`;;

let PROCEDURE_DRIVE_PREPARE_ENTRY = prove
 (`!t. tisa_entry_ok procedure_drive_prepare t ==>
    val(tregs t 0) + 192 <= 2 EXP 64 /\
    val(tisa_base t 0) + val(tisa_len t 0) < 2 EXP 64 /\
    val(tisa_base t 4) + val(tisa_len t 4) < 2 EXP 64 /\ 64 <= val(tisa_len t 4) /\
    (val(tisa_base t 4) + val(tisa_len t 4) <= val(tregs t 0) \/
     val(tregs t 0) + 192 <= val(tisa_base t 4))`,
  GEN_TAC THEN REWRITE_TAC[PROCEDURE_DRIVE_PREPARE_TERM;tisa_entry_ok;tisa_decls_ok;
    tisa_pairs_ok;tisa_pair_ok;tisa_init_ok;tisa_region_ok;tisa_canonical;tisa_norm;
    tisa_frame;tisa_len;tisa_base] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th) &&
    can(find_term ((=) `val(tisa_fword t 9) = 0`)) (concl th) &&
    can(find_term ((=) `val(tregs t 0) + 192 <= val(tisa_fword t 8)`)) (concl th))) THEN
  MP_TAC(ASSUME `64 <= val(tisa_fword t 9)`) THEN ARITH_TAC);;

let PROCEDURE_DRIVE_PREPARE_OFFSET = prove
 (`!i:int64. val i <= 128102389400760775 ==>
    val(word_mul i (word 144)) = 144 * val i`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(CONV_RULE LEAF_VAL_NUMERALS_CONV
    (SPECL [`i:int64`;`word 144:int64`] LEAF_VAL_MUL_EXACT)) THEN
  ASM_ARITH_TAC);;

let PREPARE_EXACT_OFFSET_TAC =
  SUBGOAL_THEN `val(tisa_fword t 22) <= 128102389400760775` ASSUME_TAC THENL
   [TISA_FOCUS_ARITH_TAC;ALL_TAC] THEN
  MAP_EVERY (fun arg ->
    let offset = SPEC arg PROCEDURE_DRIVE_PREPARE_OFFSET in
    ASSUME_TAC(MP offset (ASSUME(lhand(concl offset)))))
    [`tisa_fword t 22`;`tisa_fword t 23`];;

let PROCEDURE_DRIVE_PREPARE_WP = prove
 (`!t. tisa_entry_ok procedure_drive_prepare t ==>
     tisa_wp (tisa_root procedure_drive_prepare) (\s. F) (procedure_drive_prepare_post t) t`,
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o MATCH_MP PROCEDURE_DRIVE_PREPARE_ENTRY) THEN
  ASSUME_TAC(SPEC `tisa_len t 0` VAL_BOUND_64) THEN
  ASM_CASES_TAC `val(tisa_fword t 22) <= val(tisa_fword t 23)` THENL
   [ASM_CASES_TAC `val(tisa_fword t 23) <= 128102389400760775` THENL
     [PREPARE_EXACT_OFFSET_TAC;
      SUBGOAL_THEN `~(144 * val(tisa_fword t 23) <= val(tisa_len t 0))` ASSUME_TAC THENL
       [TISA_FOCUS_ARITH_TAC;ALL_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[PROCEDURE_DRIVE_PREPARE_TERM;tisa_root] THEN LEAF_FOCUS_TAC TISA_VCG_TAC THEN
  REWRITE_TAC[procedure_drive_prepare_post;procedure_drive_prepare_mem;procedure_drive_prepare_words;
    procedure_drive_prepare_bounds;NATIVE_ABI_StepBytes;LET_DEF;LET_END_DEF;ITLIST] THEN
  LEAF_FOCUS_TAC TISA_STATE_NORM_TAC THEN
  REWRITE_TAC[tisa_finst;tisa_setfword;tisa_frame;TISA_TMEM_STORE;TISA_TMEM_SETREG;
    TISA_TREGS_STORE;TISA_TREGS_SETREG;MULT_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN LEAF_VAL_NUMERALS_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
    `val(word_mul (tisa_fword t 23) (word 144)) = 144 * val(tisa_fword t 23)`]) THEN
  ASM_REWRITE_TAC[]);;

let PROCEDURE_DRIVE_PREPARE_RUN = prove
 (`!t k u. tisa_entry_ok procedure_drive_prepare t /\ tisa_run procedure_drive_prepare t = TStop k u
    ==> procedure_drive_prepare_post t k u`,
  MESON_TAC[LEAF_RUN_BY_WP;PROCEDURE_DRIVE_PREPARE_WP]);;

let PROCEDURE_DRIVE_PREPARE_READBACK = prove
 (`!t u. tisa_entry_ok procedure_drive_prepare t /\
    tisa_run procedure_drive_prepare t = TStop 1 u
    ==> !j. j < 8 ==> tisa_read u (word_add (tisa_base t 4) (word(8 * j))) 8 =
                       EL j (procedure_drive_prepare_words t)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC(MATCH_MP PROCEDURE_DRIVE_PREPARE_ENTRY (CONJUNCT1 th)) THEN
    MP_TAC(REWRITE_RULE[procedure_drive_prepare_post;ARITH_EQ] (MATCH_MP PROCEDURE_DRIVE_PREPARE_RUN th))) THEN
  ASM_CASES_TAC `procedure_drive_prepare_bounds t` THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[tisa_read] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM tisa_read;procedure_drive_prepare_mem;ITLIST] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0] THEN
  LEAF_FOCUS_TAC TISA_STATE_NORM_TAC);;
