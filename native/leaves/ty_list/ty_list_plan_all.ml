(* The operand loops keep their coordinates across each search. *)

needs "native/leaves/ty_list/ty_list_operand_plan.ml";;
needs "native/hol/tisa_register_frame.ml";;

let TY_LIST_PLAN_OPERAND_REGISTER_FRAME = prove
 (`!r st. r < 5
      ==> tregs(tisa_state_of(tisa_exec ty_list_plan_operand st)) r = tregs st r`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TISA_REGISTER_FRAME THEN
  ASM_SIMP_TAC[ty_list_plan_operand; ty_list_search; ty_list_probe; ty_list_lookup_log;
    ty_list_plan_insertion; ty_list_check_occupied;
    tisa_stmt_preserves_reg; tisa_instr_preserves_reg;
    ARITH_RULE `r < 5 ==> ~(r = 5) /\ ~(r = 6) /\ ~(r = 7) /\ ~(r = 8) /\
                         ~(r = 9) /\ ~(r = 10) /\ ~(r = 11)`]);;

let TY_LIST_PLAN_OPERAND_LOOP_REGISTER = prove
 (`!st u. tisa_exec ty_list_plan_operand st = TCont u
      ==> tregs u 1 = tregs st 1 /\ tregs u 2 = tregs st 2 /\
          tregs u 3 = tregs st 3 /\ tregs u 4 = tregs st 4`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY (fun r -> MP_TAC(SPECL [r; `st:tisa_state`]
                              TY_LIST_PLAN_OPERAND_REGISTER_FRAME)) [`1`; `2`; `3`; `4`] THEN
  ASM_REWRITE_TAC[tisa_state_of; ARITH_RULE `1 < 5 /\ 2 < 5 /\ 3 < 5 /\ 4 < 5`] THEN MESON_TAC[]);;

let TY_LIST_OPERAND_COORDINATE_CONTROL = prove
 (`~tisa_stmt_preserves_reg
      (TSeq (TInstr (TImm TyU64 3 (word 0))) ty_list_plan_operand) 3`,
  REWRITE_TAC[tisa_stmt_preserves_reg; tisa_instr_preserves_reg]);;

let TY_LIST_PLAN_OPERAND_WF = prove
 (`tisa_stmt_ok ty_list_scratch_decls ty_list_plan_operand`,
  MP_TAC(REWRITE_RULE[ty_list_prepare; ty_list_plan_all; tisa_stmt_ok] TY_LIST_PREPARE_WF) THEN
  MESON_TAC[]);;

let TY_LIST_PLAN_OPERAND_FRAME = prove
 (`!st. tisa_frame_sep ty_list_scratch_decls st
      ==> tisa_keeps ty_list_scratch_decls st (tisa_state_of(tisa_exec ty_list_plan_operand st))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TISA_KEEPS_EXEC THEN ASM_REWRITE_TAC[TY_LIST_PLAN_OPERAND_WF]);;

let ty_list_plan_chunks = new_definition
 `ty_list_plan_chunks =
    TSeq (TSeq (TInstr (TLoadFrame TyPtr 8 14)) (TInstr (TLoad TyU64 8 7 8 8 (&8:int))))
    (TSeq (TInstr (TShift ShiftRightU TyU64 2 8 31))
    (TSeq (TInstr (TImm TyU64 9 (word 1))) (TInstr (TBin BinAdd TyU64 2 2 9))))`;;

let ty_list_plan_chunk_setup = new_definition
 `ty_list_plan_chunk_setup =
    TSeq (TInstr (TShift ShiftLeft TyU64 8 1 31))
    (TSeq (TSeq (TInstr (TLoadFrame TyPtr 4 14)) (TInstr (TLoad TyU64 8 7 4 4 (&8:int))))
    (TSeq (TInstr (TBin BinSub TyU64 4 4 8))
    (TSeq (TInstr (TImm TyU64 8 (word 2147483648)))
    (TSeq (TInstr (TCmp CondUlt TyU64 9 8 (OpReg 4)))
          (TIf 9 (TInstr (TMov TyU64 4 8)) TSkip)))))`;;

let ty_list_plan_chunk =
  let block = rand(funpow 4 rand (rand(concl ty_list_plan_all))) in
  new_definition(mk_eq(mk_var("ty_list_plan_chunk",type_of block),block));;

let TY_LIST_PLAN_CHUNK_BLOCKS = prove
 (`!st. tisa_exec ty_list_plan_chunk st =
     tisa_then (tisa_exec ty_list_plan_chunk_setup st)
       (tisa_exec (TCountLoop 3 4 2147483648 ty_list_plan_operand))`,
  REWRITE_TAC[ty_list_plan_chunk; ty_list_plan_chunk_setup; TY_LIST_EXEC_SEQUENCE] THEN
  REPEAT(CHANGED_TAC(BETA_TAC THEN REWRITE_TAC[TY_LIST_SEQ_ASSOC])) THEN REWRITE_TAC[ETA_AX]);;

let TY_LIST_PLAN_ALL_BLOCKS = prove
 (`!st. tisa_exec ty_list_plan_all st =
     tisa_then (tisa_exec ty_list_plan_chunks st)
       (tisa_exec (TCountLoop 1 2 2147483648 ty_list_plan_chunk))`,
  REWRITE_TAC[ty_list_plan_all; ty_list_plan_chunks; ty_list_plan_chunk; TY_LIST_EXEC_SEQUENCE] THEN
  REPEAT(CHANGED_TAC(BETA_TAC THEN REWRITE_TAC[TY_LIST_SEQ_ASSOC])) THEN REWRITE_TAC[ETA_AX]);;

let TY_LIST_PLAN_CHUNKS_WP = prove
 (`!st. ty_list_commit_geometry st
      ==> tisa_wp ty_list_plan_chunks
           (\u. tregs u 0 = tregs st 0 /\ tmem u = tmem st /\
                tregs u 2 = word(val(ty_list_word st 7 8) DIV 2147483648 + 1))
           (\k u. F) st`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64 /\ 256 <= val(tisa_len st 7)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ty_list_commit_geometry]; ALL_TAC] THEN
  REWRITE_TAC[ty_list_plan_chunks] THEN TISA_VCG_TAC THEN
  REWRITE_TAC[ty_list_word; LEAF_WORD_ADD_1; VAL_WORD_USHR] THEN CONV_TAC NUM_REDUCE_CONV);;

let TY_LIST_PLAN_CHUNK_SETUP_WP = prove
 (`!st. ty_list_commit_geometry st /\ 2147483648 * val(tregs st 1) <= val(ty_list_word st 7 8)
      ==> tisa_wp ty_list_plan_chunk_setup
           (\u. (!r. r < 4 ==> tregs u r = tregs st r) /\ tmem u = tmem st /\
                tregs u 4 = word(MIN 2147483648
                      (val(ty_list_word st 7 8) - 2147483648 * val(tregs st 1))))
           (\k u. F) st`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64 /\ 256 <= val(tisa_len st 7)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ty_list_commit_geometry]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_shl (tregs st 1) 31) = 2147483648 * val(tregs st 1)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`tregs st 1:int64`; `31`] TISA_VAL_SHL_EXACT) THEN CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(ISPEC `ty_list_word st 7 8` VAL_BOUND_64) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub (ty_list_word st 7 8) (word_shl (tregs st 1) 31)) =
                val(ty_list_word st 7 8) - 2147483648 * val(tregs st 1)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`ty_list_word st 7 8`; `word_shl (tregs st 1) 31:int64`] TISA_VAL_SUB_EXACT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `word_sub (ty_list_word st 7 8) (word_shl (tregs st 1) 31) =
                word(val(ty_list_word st 7 8) - 2147483648 * val(tregs st 1))` ASSUME_TAC THENL
   [ASM_MESON_TAC[WORD_VAL]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ty_list_word]) THEN
  REWRITE_TAC[ty_list_plan_chunk_setup] THEN LEAF_FOCUS_TAC
   (TISA_VCG_TAC THEN REWRITE_TAC[ty_list_word; MIN] THEN
    TISA_STATE_NORM_TAC THEN LEAF_VAL_NUMERALS_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `r < 4 ==> ~(r = 4) /\ ~(r = 8) /\ ~(r = 9) /\
                                     ~(4 = r) /\ ~(8 = r) /\ ~(9 = r)`] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN TRY AP_TERM_TAC THEN ASM_ARITH_TAC));;

let ty_list_input_apart = new_definition
 `ty_list_input_apart st r <=>
    !a:int64. val(tisa_base st r) <= val a /\ val a < val(tisa_base st r) + val(tisa_len st r)
              ==> ~tisa_writable ty_list_scratch_decls st a`;;

let TY_LIST_INPUT_WORD_KEEP = prove
 (`!st u r off.
      tisa_frame_sep ty_list_scratch_decls st /\ tisa_keeps ty_list_scratch_decls st u /\
      tisa_readable ty_list_scratch_decls r /\ ty_list_input_apart st r /\
      off + 8 <= val(tisa_len st r)
      ==> ty_list_word u r off = ty_list_word st r off`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tisa_base u r = tisa_base st r /\ val(tisa_base st r) + val(tisa_len st r) < 2 EXP 64`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[TISA_KEEPS_REGIONS; TISA_SEP_BOUND]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ty_list_word; tisa_read] THEN AP_TERM_TAC THEN REWRITE_TAC[READ_BYTES_EQ] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tisa_keeps] o
    check (fun th -> concl th = `tisa_keeps ty_list_scratch_decls st u`)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ty_list_input_apart] o
    check (fun th -> concl th = `ty_list_input_apart st r`)) THEN
  REWRITE_TAC[TISA_WORD_ADD_OFFSETS] THEN
  SUBGOAL_THEN `val(word_add (tisa_base st r) (word(off + j))) = val(tisa_base st r) + off + j`
    SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let TY_LIST_ROW_KEYS_EXTEND = prove
 (`!st u old log added i.
      tisa_frame_sep ty_list_scratch_decls st /\ tisa_keeps ty_list_scratch_decls st u /\
      ty_list_input_apart st 0 /\ old + LENGTH log <= val(tisa_len st 0) DIV 16 /\
      i < old + LENGTH log
      ==> ty_list_row_key u old (APPEND log added) i = ty_list_row_key st old log i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ty_list_row_key] THEN ASM_CASES_TAC `i:num < old` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `16 * (old + LENGTH(log:((int64#int64)#num)list)) <= val(tisa_len st 0)` ASSUME_TAC THENL
     [MP_TAC(REWRITE_RULE[LE_RDIV_EQ; ARITH_EQ]
       (ASSUME `old + LENGTH(log:((int64#int64)#num)list) <= val(tisa_len st 0) DIV 16`)) THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `tisa_readable ty_list_scratch_decls 0` ASSUME_TAC THENL
     [REWRITE_TAC[tisa_readable; ty_list_scratch_decls; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[EL; HD; FST] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC TY_LIST_INPUT_WORD_KEEP THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `i - old < LENGTH(log:((int64#int64)#num)list)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[EL_APPEND]]]);;

let ty_list_chain = new_recursive_definition list_RECURSION
 `(ty_list_chain [] n (rows:num->int64#int64) i <=>
      i < n /\ rows i = (word 2,word 0)) /\
  (ty_list_chain (CONS h xs) n rows i <=>
      i < n /\ ?tail. rows i = (ty_list_cons_tag h,word tail) /\
        ty_list_chain xs n rows tail)`;;

let TY_LIST_CHAIN_EXTENDS = prove
 (`!xs n m rows next i. ty_list_chain xs n rows i /\ n <= m /\ (!j. j < n ==> next j = rows j)
      ==> ty_list_chain xs m next i`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ty_list_chain] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_ARITH_TAC;
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `tail:num` THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]]);;

let TY_LIST_PLAN_OPERAND_CHAIN_WP = prove
 (`!st old log xs.
      ty_list_reservation_plan st old log /\ ty_list_operand_readable st /\
      tisa_frame_sep ty_list_scratch_decls st /\ ty_list_input_apart st 0 /\
      ty_list_chain xs (old + LENGTH log) (ty_list_row_key st old log) (val(ty_list_word st 7 64))
      ==> tisa_wp ty_list_plan_operand
           (\u. ty_list_plan_header st u /\ tisa_keeps ty_list_scratch_decls st u /\
                ?added. LENGTH added <= 1 /\ ty_list_reservation_plan u old (APPEND log added) /\
                  ty_list_chain (CONS (ty_list_operand_type st) xs)
                    (old + LENGTH(APPEND log added)) (ty_list_row_key u old (APPEND log added))
                    (val(ty_list_word u 7 64)))
           (\k u. k = 2 /\ tisa_keeps ty_list_scratch_decls st u) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] TY_LIST_PLAN_OPERAND_WP) THEN
  ASM_REWRITE_TAC[tisa_wp; tisa_rwp] THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `u:tisa_state` THEN DISCH_TAC THEN
    SUBGOAL_THEN `tisa_keeps ty_list_scratch_decls st u` ASSUME_TAC THENL
     [MP_TAC(SPEC `st:tisa_state` TY_LIST_PLAN_OPERAND_FRAME) THEN ASM_REWRITE_TAC[tisa_state_of]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:tisa_state` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ty_list_search_pick`)) (concl th))) THEN
    ASM_REWRITE_TAC[ty_list_search_pick; ty_list_chain] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `next:((int64#int64)#num)list`
          (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)))
        ASSUME_TAC)) THEN
    SUBGOAL_THEN `?added. LENGTH added <= 1 /\ (next:((int64#int64)#num)list) = APPEND log added` MP_TAC THENL
     [UNDISCH_TAC `(next:((int64#int64)#num)list) = log \/ ?entry. next = APPEND log [entry]` THEN
      DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `entry:(int64#int64)#num` SUBST1_TAC)) THENL
       [EXISTS_TAC `[]:((int64#int64)#num)list`; EXISTS_TAC `[entry:(int64#int64)#num]`] THEN
      REWRITE_TAC[APPEND_NIL; LENGTH; LE_REFL; LE_0] THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `added:((int64#int64)#num)list` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `added:((int64#int64)#num)list` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `val(ty_list_word st 7 64)` THEN ASM_REWRITE_TAC[WORD_VAL] THEN
    MATCH_MP_TAC (SPECL [`xs:int64 list`; `old + LENGTH(log:((int64#int64)#num)list)`;
      `old + LENGTH(APPEND (log:((int64#int64)#num)list) added)`;
      `ty_list_row_key st old log`; `ty_list_row_key u old (APPEND log added)`;
      `val(ty_list_word st 7 64)`] TY_LIST_CHAIN_EXTENDS) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TY_LIST_ROW_KEYS_EXTEND THEN
    MP_TAC(REWRITE_RULE[ty_list_reservation_plan]
      (ASSUME `ty_list_reservation_plan st old (log:((int64#int64)#num)list)`)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `st:tisa_state` TY_LIST_PLAN_OPERAND_FRAME) THEN
    ASM_REWRITE_TAC[tisa_state_of] THEN ASM_MESON_TAC[]]);;
