(* Classify the stopped step without granting write access to the plan. *)
needs "native/leaves/common/leaf_lib.ml";;
needs "native/leaves/procedure_dispatch/procedure_dispatch_program.ml";;
needs "native/abi/native_abi_decl_load.ml";;

let PROCEDURE_DISPATCH_DECLS = prove
 (`tisa_decls procedure_dispatch = [(1,64,8); (1,0,8)]`,
  REWRITE_TAC[PROCEDURE_DISPATCH_TERM;tisa_decls]);;

let PROCEDURE_DISPATCH_LEAF_WF = prove
 (`tisa_leaf_wf procedure_dispatch`,
  LEAF_WF_TAC PROCEDURE_DISPATCH_DECLS PROCEDURE_DISPATCH_TERM);;

let procedure_dispatch_stop = new_definition
 `procedure_dispatch_stop t =
    tisa_read t (word_add (tisa_base t 0) (word(8 * native_abi_DriveDescriptor_at))) 8`;;

let procedure_dispatch_action = new_definition
 `procedure_dispatch_action (status:int64) (marker:int64) (base:int64) (len:int64) (stop:int64) (opcode:int64) =
    if ~(val status < 5) then 3
    else if status = word 0 then 1
    else if ~(status = word 2) then 0
    else if val stop < val base \/ val base + val len < val stop + 8 then 3
    else if opcode = marker then 2 else 0`;;

let procedure_dispatch_post = new_definition
 `procedure_dispatch_post t k u <=>
    k = 1 /\ tisa_fword u 18 = word 1 /\
    tisa_fword u 19 = word(procedure_dispatch_action (tisa_fword t 22) (tisa_fword t 23)
      (tisa_base t 1) (tisa_len t 1) (procedure_dispatch_stop t)
      (tisa_read t (procedure_dispatch_stop t) 8)) /\
    tisa_fword u 20 = tisa_fword t 20 /\ tisa_fword u 21 = tisa_fword t 21`;;

let PROCEDURE_DISPATCH_ENTRY = prove
 (`!t. tisa_entry_ok procedure_dispatch t ==>
    val(tregs t 0) + 192 <= 2 EXP 64 /\
    64 <= val(tisa_len t 0) /\ val(tisa_base t 0) + val(tisa_len t 0) < 2 EXP 64 /\
    val(tisa_base t 1) + val(tisa_len t 1) < 2 EXP 64`,
  GEN_TAC THEN
  REWRITE_TAC[PROCEDURE_DISPATCH_TERM;tisa_entry_ok;tisa_decls_ok;tisa_pairs_ok;tisa_init_ok;
    tisa_region_ok;tisa_pair_ok;tisa_canonical;tisa_norm;tisa_frame;tisa_len;tisa_base] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN MESON_TAC[]);;

let PROCEDURE_DISPATCH_RANGE = prove
 (`!base stop len.
    val(stop:int64) < val(base:int64) \/ val(len:int64) < 8 \/
      val(word_sub len (word 8)) < val(word_sub stop base)
    <=> val stop < val base \/ val base + val len < val stop + 8`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `val(stop:int64) < val(base:int64)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `val(len:int64) < 8` THEN ASM_REWRITE_TAC[] THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `val(base:int64) <= val(stop:int64) /\ 8 <= val(len:int64)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[TISA_VAL_SUB_EXACT;CONV_RULE LEAF_VAL_NUMERALS_CONV
    (SPECL [`len:int64`;`word 8:int64`] TISA_VAL_SUB_EXACT)] THEN ASM_ARITH_TAC);;

let PROCEDURE_DISPATCH_ADDRESS = prove
 (`!base stop:int64. word_add base (word(val(word_sub stop base))) = stop`,
  REWRITE_TAC[WORD_VAL;WORD_RULE `word_add base (word_sub stop base):int64 = stop`]);;

let PROCEDURE_DISPATCH_WP = prove
 (`!t. tisa_entry_ok procedure_dispatch t ==>
     tisa_wp (tisa_root procedure_dispatch) (\s. F) (procedure_dispatch_post t) t`,
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o MATCH_MP PROCEDURE_DISPATCH_ENTRY) THEN
  REWRITE_TAC[PROCEDURE_DISPATCH_TERM;tisa_root] THEN LEAF_FOCUS_TAC TISA_VCG_TAC THEN
  REWRITE_TAC[procedure_dispatch_post;procedure_dispatch_action;procedure_dispatch_stop;
    NATIVE_ABI_DriveDescriptor_at;ARITH_RULE `8 * 7 = 56`] THEN TISA_STATE_NORM_TAC THEN
  LEAF_VAL_NUMERALS_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES;PROCEDURE_DISPATCH_ADDRESS]) THEN
  ASM_REWRITE_TAC[GSYM PROCEDURE_DISPATCH_RANGE] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let PROCEDURE_DISPATCH_RUN = prove
 (`!t k u. tisa_entry_ok procedure_dispatch t /\ tisa_run procedure_dispatch t = TStop k u
    ==> procedure_dispatch_post t k u`,
  MESON_TAC[LEAF_RUN_BY_WP;PROCEDURE_DISPATCH_WP]);;

let PROCEDURE_DISPATCH_FRAME = prove
 (`!t k u. tisa_entry_ok procedure_dispatch t /\ tisa_run procedure_dispatch t = TStop k u
    ==> tregs u 0 = tregs t 0 /\
        !a. ~(val(tregs t 0) + 144 <= val a /\ val a < val(tregs t 0) + 176)
            ==> tmem u a = tmem t a`,
  let readonly = prove
   (`!r. ~tisa_rw [(1,64,8);(1,0,8)] r`,
    GEN_TAC THEN REWRITE_TAC[tisa_rw;LENGTH;ARITH_RULE `r < SUC(SUC 0) <=> r = 0 \/ r = 1`] THEN
    ASM_CASES_TAC `(r:num) = 0` THEN ASM_CASES_TAC `(r:num) = 1` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN REWRITE_TAC[FST;ARITH_EQ]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`procedure_dispatch`;`t:tisa_state`;`k:num`;`u:tisa_state`] TISA_RUN_KEEPS) THEN
  ASM_REWRITE_TAC[PROCEDURE_DISPATCH_LEAF_WF;PROCEDURE_DISPATCH_DECLS;tisa_keeps;tisa_writable;readonly]);;
