(* The clause suffix exposed by the physical directory and activation. *)
needs "native/leaves/common/leaf_lib.ml";;
needs "native/leaves/procedure_locate/procedure_locate_program.ml";;
needs "native/abi/native_abi_decl_load.ml";;
needs "native/procedures/procedure_directory.ml";;

let PROCEDURE_LOCATE_DECLS = prove
 (`tisa_decls procedure_locate = [(1,0,8); (1,0,8); (1,0,8); (2,16,8)]`,
  REWRITE_TAC[PROCEDURE_LOCATE_TERM;tisa_decls]);;

let PROCEDURE_LOCATE_LEAF_WF = prove
 (`tisa_leaf_wf procedure_locate`,
  LEAF_WF_TAC PROCEDURE_LOCATE_DECLS PROCEDURE_LOCATE_TERM);;

let procedure_locate_row = new_definition
 `procedure_locate_row t r i =
    (val(tisa_read t (word_add (tisa_base t r) (word(16 * i))) 8),
     val(tisa_read t (word_add (tisa_base t r) (word(16 * i + 8))) 8))`;;

let procedure_locate_expected = new_definition
 `procedure_locate_expected t =
    let pid = val(tisa_fword t 22) in
    let clause = val(tisa_fword t 23) in
    let position = val(tregs t 1) in
    if pid < val(tisa_len t 0) DIV 16 then
      let p = procedure_locate_row t 0 pid in
      let i = FST p + clause in
      if clause < SND p /\ i < val(tisa_len t 1) DIV 16 then
        let span = procedure_locate_row t 1 i in
        let finish = FST span + SND span in
        if position <= SND span /\ native_abi_StepBytes * finish <= val(tisa_len t 2)
        then SOME(FST span + position,finish) else NONE
      else NONE
    else NONE`;;

let procedure_locate_post = new_definition
 `procedure_locate_post t k u <=>
    tisa_fword u 18 = word k /\ tisa_fword u 19 = word 0 /\
    tisa_fword u 20 = tisa_fword t 20 /\ tisa_fword u 21 = tisa_fword t 21 /\
    ((procedure_locate_expected t = NONE /\ k = 2 /\ tmem u = tmem(tisa_finst 2 (word 0) t)) \/
     (?span. procedure_locate_expected t = SOME span /\ k = 1 /\ tmem u = tmem(tisa_finst 1 (word 0)
         (tisa_store (word_add (tisa_base t 3) (word 8)) 8 (word(SND span))
           (tisa_store (tisa_base t 3) 8 (word(FST span)) t)))))`;;

let procedure_directory_view = new_definition
 `procedure_directory_view t (dir:(num#num)list#(num#num)list#(int64 list)list) <=>
    val(tisa_len t 0) = 16 * LENGTH(FST dir) /\
    val(tisa_len t 1) = 16 * LENGTH(FST(SND dir)) /\
    val(tisa_len t 2) = native_abi_StepBytes * LENGTH(SND(SND dir)) /\
    (!i. i < LENGTH(FST dir) ==> procedure_locate_row t 0 i = EL i (FST dir)) /\
    (!i. i < LENGTH(FST(SND dir)) ==> procedure_locate_row t 1 i = EL i (FST(SND dir)))`;;

let PROCEDURE_LOCATE_DIRECTORY = prove
 (`!t dir. procedure_directory_view t dir ==>
    procedure_locate_expected t = procedure_directory_lookup dir
       (val(tisa_fword t 22)) (val(tisa_fword t 23)) (val(tregs t 1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_directory_view] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_SIMP_TAC[procedure_locate_expected;procedure_directory_lookup;LET_DEF;LET_END_DEF;
    DIV_MULT;ARITH_EQ;NATIVE_ABI_StepBytes;
    LE_MULT_LCANCEL] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let PROCEDURE_LOCATE_ROW_BOUND = prove
 (`!i bytes. i < bytes DIV 16 <=> 16 * i + 16 <= bytes`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ARITH_RULE `i < n <=> i + 1 <= n`] THEN
  SIMP_TAC[LE_RDIV_EQ;ARITH_RULE `~(16 = 0) /\ 16 * (i + 1) = 16 * i + 16`]);;

let PROCEDURE_LOCATE_ENTRY = prove
 (`!t. tisa_entry_ok procedure_locate t ==>
    val(tregs t 0) + 192 <= 2 EXP 64 /\
    val(tisa_base t 0) + val(tisa_len t 0) < 2 EXP 64 /\
    val(tisa_base t 1) + val(tisa_len t 1) < 2 EXP 64 /\
    val(tisa_base t 2) + val(tisa_len t 2) < 2 EXP 64 /\
    val(tisa_base t 3) + val(tisa_len t 3) < 2 EXP 64 /\ 16 <= val(tisa_len t 3) /\
    (val(tisa_base t 3) + val(tisa_len t 3) <= val(tregs t 0) \/
     val(tregs t 0) + 192 <= val(tisa_base t 3))`,
  GEN_TAC THEN REWRITE_TAC[PROCEDURE_LOCATE_TERM;tisa_entry_ok;tisa_decls_ok;
    tisa_pairs_ok;tisa_pair_ok;tisa_init_ok;tisa_region_ok;tisa_canonical;tisa_norm;
    tisa_frame;tisa_len;tisa_base] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th) &&
    (can(find_term ((=) `val(tisa_fword t 7) = 0`)) (concl th)) &&
    (can(find_term ((=) `val(tregs t 0) + 192 <= val(tisa_fword t 6)`)) (concl th)))) THEN
  MP_TAC(ASSUME `16 <= val(tisa_fword t 7)`) THEN ARITH_TAC);;

let PROCEDURE_LOCATE_ROW_SHIFT = prove
 (`!(i:int64) (byte_len:int64). val i < val byte_len DIV 16 ==> val(word_shl i 4) = 16 * val i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PROCEDURE_LOCATE_ROW_BOUND] THEN DISCH_TAC THEN
  MATCH_MP_TAC(CONV_RULE NUM_REDUCE_CONV (SPECL [`i:int64`;`4`] TISA_VAL_SHL_EXACT)) THEN
  MP_TAC(SPEC `byte_len:int64` VAL_BOUND_64) THEN ASM_ARITH_TAC);;

let PROCEDURE_LOCATE_CLAUSE_BOUND = prove
 (`!(first:int64) (clause:int64) (byte_len:int64). val first < val byte_len DIV 16 ==>
    (val clause < val(word_sub (word_ushr byte_len 4) first) <=>
     val first + val clause < val byte_len DIV 16)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(first:int64) <= val(word_ushr (byte_len:int64) 4)` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_USHR] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[TISA_VAL_SUB_EXACT;VAL_WORD_USHR] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let PROCEDURE_LOCATE_CLAUSE_SHIFT = prove
 (`!(first:int64) (clause:int64) (byte_len:int64). val first + val clause < val byte_len DIV 16 ==>
    val(word_shl (word_add first clause) 4) = 16 * (val first + val clause)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word_add (first:int64) (clause:int64)) = val first + val clause` ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_VAL_ADD_EXACT THEN MP_TAC(SPEC `byte_len:int64` VAL_BOUND_64) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[PROCEDURE_LOCATE_ROW_BOUND]) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`word_add (first:int64) (clause:int64)`;`byte_len:int64`] PROCEDURE_LOCATE_ROW_SHIFT) THEN
  ASM_REWRITE_TAC[]);;

let PROCEDURE_LOCATE_SPAN_BOUND = prove
 (`!(first:int64) (count:int64). val first <= 128102389400760775 ==>
    (val count <= val(word_sub (word 128102389400760775) first) <=>
     val first + val count <= 128102389400760775)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CONV_RULE LEAF_VAL_NUMERALS_CONV
    (SPECL [`word 128102389400760775:int64`;`first:int64`] TISA_VAL_SUB_EXACT)] THEN ASM_ARITH_TAC);;

let PROCEDURE_LOCATE_SPAN_WORDS = prove
 (`!first count position:int64. val first + val count <= 128102389400760775 /\
    val position <= val count ==>
    val(word_mul (word_add first count) (word 144)) = 144 * (val first + val count) /\
    val(word_add first position) = val first + val position /\
    val(word_add first count) = val first + val count /\
    val(word(val first + val position):int64) = val first + val position /\
    val(word(val first + val count):int64) = val first + val count`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add (first:int64) (count:int64)) = val first + val count` ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_VAL_ADD_EXACT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(CONV_RULE LEAF_VAL_NUMERALS_CONV
      (SPECL [`word_add (first:int64) (count:int64)`;`word 144:int64`] LEAF_VAL_MUL_EXACT)) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC TISA_VAL_ADD_EXACT THEN ASM_ARITH_TAC;
    MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN ASM_ARITH_TAC;
    MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN ASM_ARITH_TAC]);;

let LOCATE_REWRITE_TAC th = RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th];;

let LOCATE_REJECT_TAC condition =
  SUBGOAL_THEN (mk_neg condition) ASSUME_TAC THENL
   [TISA_FOCUS_ARITH_TAC;ASM_REWRITE_TAC[] THEN NO_TAC];;

let PROCEDURE_LOCATE_WP = prove
 (`!t. tisa_entry_ok procedure_locate t ==>
     tisa_wp (tisa_root procedure_locate) (\s. F) (procedure_locate_post t) t`,
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o MATCH_MP PROCEDURE_LOCATE_ENTRY) THEN
  REWRITE_TAC[PROCEDURE_LOCATE_TERM;tisa_root] THEN LEAF_FOCUS_TAC TISA_VCG_TAC THEN
  REWRITE_TAC[procedure_locate_post] THEN LEAF_FOCUS_TAC TISA_STATE_NORM_TAC THEN
  REWRITE_TAC[tisa_finst;tisa_setfword;tisa_frame;TISA_TMEM_STORE;TISA_TMEM_SETREG;
    TISA_TREGS_STORE;TISA_TREGS_SETREG;MULT_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN LEAF_VAL_NUMERALS_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN
  ASM_REWRITE_TAC[procedure_locate_expected;procedure_locate_row;LET_DEF;LET_END_DEF;
    FST;SND;NATIVE_ABI_StepBytes;ARITH_EQ] THEN
  LOCATE_REWRITE_TAC(MATCH_MP
    (SPECL [`tisa_fword t 22`;`tisa_len t 0`] PROCEDURE_LOCATE_ROW_SHIFT)
    (ASSUME `val(tisa_fword t 22) < val(tisa_len t 0) DIV 16`)) THEN
  ABBREV_TAC `pfirst = tisa_read t (word_add (tisa_base t 0) (word(16 * val(tisa_fword t 22)))) 8` THEN
  ASM_REWRITE_TAC[] THEN
  TRY(LOCATE_REJECT_TAC `val(pfirst:int64) + val(tisa_fword t 23) < val(tisa_len t 1) DIV 16`) THEN
  LOCATE_REWRITE_TAC(MATCH_MP
    (SPECL [`pfirst:int64`;`tisa_fword t 23`;`tisa_len t 1`] PROCEDURE_LOCATE_CLAUSE_BOUND)
    (ASSUME `val(pfirst:int64) < val(tisa_len t 1) DIV 16`)) THEN
  ASM_REWRITE_TAC[] THEN
  LOCATE_REWRITE_TAC(MATCH_MP
    (SPECL [`pfirst:int64`;`tisa_fword t 23`;`tisa_len t 1`] PROCEDURE_LOCATE_CLAUSE_SHIFT)
    (ASSUME `val(pfirst:int64) + val(tisa_fword t 23) < val(tisa_len t 1) DIV 16`)) THEN
  ABBREV_TAC `cfirst = tisa_read t (word_add (tisa_base t 1)
      (word(16 * (val(pfirst:int64) + val(tisa_fword t 23))))) 8` THEN
  ABBREV_TAC `ccount = tisa_read t (word_add (tisa_base t 1)
      (word(16 * (val(pfirst:int64) + val(tisa_fword t 23)) + 8))) 8` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `tisa_len t 2` VAL_BOUND_64) THEN DISCH_TAC THEN
  TRY(LOCATE_REJECT_TAC `144 * (val(cfirst:int64) + val(ccount:int64)) <= val(tisa_len t 2)`) THEN
  LOCATE_REWRITE_TAC(MATCH_MP (SPECL [`cfirst:int64`;`ccount:int64`] PROCEDURE_LOCATE_SPAN_BOUND)
    (ASSUME `val(cfirst:int64) <= 128102389400760775`)) THEN
  TRY(LOCATE_REJECT_TAC `144 * (val(cfirst:int64) + val(ccount:int64)) <= val(tisa_len t 2)`) THEN
  let values = MATCH_MP
    (SPECL [`cfirst:int64`;`ccount:int64`;`tregs t 1`] PROCEDURE_LOCATE_SPAN_WORDS)
    (CONJ (ASSUME `val(cfirst:int64) + val(ccount:int64) <= 128102389400760775`)
          (ASSUME `val(tregs t 1) <= val(ccount:int64)`)) in
  LOCATE_REWRITE_TAC values THEN ASM_REWRITE_TAC[values;option_INJ;UNWIND_THM1;FST;SND]);;

let PROCEDURE_LOCATE_RUN = prove
 (`!t k u. tisa_entry_ok procedure_locate t /\ tisa_run procedure_locate t = TStop k u
    ==> procedure_locate_post t k u`,
  MESON_TAC[LEAF_RUN_BY_WP;PROCEDURE_LOCATE_WP]);;
