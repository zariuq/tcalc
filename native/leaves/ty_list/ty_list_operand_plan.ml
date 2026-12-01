(* The key written for one operand is the dense type id and the current tail. *)

needs "native/leaves/ty_list/ty_list_probe_iteration.ml";;

let ty_list_read_operand_id = new_definition
 `ty_list_read_operand_id =
    TSeq (TInstr (TShift ShiftLeft TyU64 8 1 31))
    (TSeq (TInstr (TBin BinAdd TyU64 8 8 3))
    (TSeq (TSeq (TInstr (TLoadFrame TyPtr 9 14)) (TInstr (TLoad TyU64 8 7 9 9 (&8:int))))
    (TSeq (TInstr (TImm TyU64 10 (word 1)))
    (TSeq (TInstr (TBin BinSub TyU64 9 9 10))
    (TSeq (TInstr (TBin BinSub TyU64 8 9 8))
    (TSeq (TSeq (TInstr (TLoadFrame TyPtr 9 14)) (TInstr (TLoad TyU64 8 7 9 9 (&0:int))))
    (TSeq (TInstr (TBin BinAdd TyU64 8 8 9))
    (TSeq (TInstr (TLoadFrame TyPtr 9 12))
    (TSeq (TInstr (TAddr 6 9 9 (SOME 8) 3 (&0:int)))
    (TSeq (TInstr (TLoad TyU64 8 6 8 9 (&0:int)))
    (TSeq (TInstr (TLoadFrame TyPtr 9 6))
    (TSeq (TInstr (TAddr 3 9 9 (SOME 8) 3 (&0:int)))
    (TSeq (TInstr (TLoad TyU64 8 3 8 9 (&0:int)))
    (TSeq (TSeq (TInstr (TLoadFrame TyPtr 9 14)) (TInstr (TLoad TyU64 8 7 9 9 (&24:int))))
          (TInstr (TCmp CondUlt TyU64 10 8 (OpReg 9)))))))))))))))))`;;

let ty_list_write_operand_tag = new_definition
 `ty_list_write_operand_tag =
    TSeq (TInstr (TShift ShiftLeft TyU64 8 8 3))
    (TSeq (TInstr (TImm TyU64 9 (word 3)))
    (TSeq (TInstr (TBin BinAdd TyU64 8 8 9))
          (TSeq (TInstr (TLoadFrame TyPtr 9 14)) (TInstr (TStore 8 7 9 (&72:int) 8)))))`;;

let ty_list_write_operand_tail = new_definition
 `ty_list_write_operand_tail =
    TSeq (TSeq (TInstr (TLoadFrame TyPtr 8 14)) (TInstr (TLoad TyU64 8 7 8 8 (&64:int))))
         (TSeq (TInstr (TLoadFrame TyPtr 9 14)) (TInstr (TStore 8 7 9 (&80:int) 8)))`;;

let ty_list_write_operand_key = new_definition
 `ty_list_write_operand_key = TSeq ty_list_write_operand_tag ty_list_write_operand_tail`;;

let TY_LIST_EXEC_SEQUENCE = prove
 (`!first second. tisa_exec (TSeq first second) =
                  (\st. tisa_then (tisa_exec first st) (tisa_exec second))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN REWRITE_TAC[tisa_exec; ETA_AX]);;

let TY_LIST_PLAN_OPERAND_BLOCKS = prove
 (`!st. tisa_exec ty_list_plan_operand st =
    tisa_then (tisa_exec ty_list_read_operand_id st)
      (\u. tisa_then (tisa_exec (TIf 10 TSkip (TSeq (TInstr (TImm TyU64 11 (word 0))) (TReturn 2 11))) u)
        (\v. tisa_then (tisa_exec ty_list_write_operand_key v) (tisa_exec ty_list_search)))`,
  REWRITE_TAC[ty_list_plan_operand; ty_list_read_operand_id; ty_list_write_operand_key;
              ty_list_write_operand_tag; ty_list_write_operand_tail;
              TY_LIST_EXEC_SEQUENCE] THEN
  REPEAT(CHANGED_TAC(BETA_TAC THEN REWRITE_TAC[TY_LIST_SEQ_ASSOC])) THEN REWRITE_TAC[ETA_AX]);;

let ty_list_cons_tag = new_definition
 `ty_list_cons_tag (row:int64) = word_add (word_shl row 3) (word 3)`;;

let TY_LIST_WRITE_OPERAND_TAG_WP = prove
 (`!st. ty_list_commit_geometry st
      ==> tisa_wp ty_list_write_operand_tag
           (\u. (!r. r < 8 ==> tregs u r = tregs st r) /\
                tmem u = tmem(ty_list_scratch_put st 9 (ty_list_cons_tag(tregs st 8))))
           (\k u. F) st`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64 /\ 256 <= val(tisa_len st 7) /\
                ty_list_frame_apart st 7` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_commit_geometry]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ty_list_frame_apart]) THEN
  REWRITE_TAC[ty_list_write_operand_tag] THEN LEAF_FOCUS_TAC
   (TISA_VCG_TAC THEN
    REWRITE_TAC[ty_list_cons_tag; ty_list_scratch_put; TISA_TMEM_STORE] THEN
    TISA_STATE_NORM_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `r < 8 ==> ~(r = 8) /\ ~(r = 9) /\ ~(8 = r) /\ ~(9 = r)`]));;

let TY_LIST_WRITE_OPERAND_TAIL_WP = prove
 (`!st. ty_list_commit_geometry st
      ==> tisa_wp ty_list_write_operand_tail
           (\u. (!r. r < 8 ==> tregs u r = tregs st r) /\
                tmem u = tmem(ty_list_scratch_put st 10 (ty_list_word st 7 64)))
           (\k u. F) st`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64 /\ 256 <= val(tisa_len st 7)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ty_list_commit_geometry]; ALL_TAC] THEN
  REWRITE_TAC[ty_list_write_operand_tail] THEN LEAF_FOCUS_TAC
   (TISA_VCG_TAC THEN
    REWRITE_TAC[ty_list_scratch_put; ty_list_word; TISA_TMEM_STORE] THEN
    TISA_STATE_NORM_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `r < 8 ==> ~(r = 8) /\ ~(r = 9) /\ ~(8 = r) /\ ~(9 = r)`]));;

let TY_LIST_WRITE_OPERAND_KEY_WP = prove
 (`!st old log. ty_list_reservation_plan st old log
      ==> tisa_wp ty_list_write_operand_key
           (\u. ty_list_reservation_plan u old log /\
                (!r. r < 8 ==> tregs u r = tregs st r) /\
                ty_list_request u = (ty_list_cons_tag(tregs st 8),ty_list_word st 7 64) /\
                ty_list_plan_header st u)
           (\k u. F) st`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ty_list_commit_geometry st /\ 256 <= val(tisa_len st 7)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_reservation_plan; ty_list_commit_geometry]; ALL_TAC] THEN
  ABBREV_TAC `tag = ty_list_cons_tag(tregs st 8)` THEN
  ABBREV_TAC `tail = ty_list_word st 7 64` THEN
  ABBREV_TAC `a = ty_list_scratch_put st 9 (tag:int64)` THEN
  ABBREV_TAC `b = ty_list_scratch_put a 10 (tail:int64)` THEN
  SUBGOAL_THEN `ty_list_reservation_plan a old log /\ ty_list_reservation_plan b old log`
    STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN EXPAND_TAC "a" THEN
    ASM_SIMP_TAC[TY_LIST_SCRATCH_PUT_PLAN; ARITH_RULE `8 <= 9 /\ 9 < 16 /\ 8 <= 10 /\ 10 < 16`]; ALL_TAC] THEN
  MP_TAC(SPECL [`st:tisa_state`; `9`; `tag:int64`] TY_LIST_SCRATCH_PUT_VIEW) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `tisa_len a 7 = tisa_len st 7` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `7 < 12`]; ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_plan_header st b` ASSUME_TAC THENL
   [MATCH_MP_TAC TY_LIST_PLAN_HEADER_TRANS THEN EXISTS_TAC `a:tisa_state` THEN CONJ_TAC THENL
     [EXPAND_TAC "a"; EXPAND_TAC "b"] THEN
    MATCH_MP_TAC TY_LIST_SCRATCH_PLAN_HEADER THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`a:tisa_state`; `10`; `tail:int64`] TY_LIST_SCRATCH_PUT_VIEW) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ty_list_request b = (tag:int64,tail:int64)` ASSUME_TAC THENL
   [REWRITE_TAC[ty_list_request] THEN ONCE_REWRITE_TAC[ARITH_RULE `72 = 8 * 9`; ARITH_RULE `80 = 8 * 10`] THEN
    ASM_SIMP_TAC[ARITH_RULE `256 <= l ==> 8 * 9 + 8 <= l /\ 8 * 10 + 8 <= l`;
                 ARITH_RULE `9 = 10 <=> F`]; ALL_TAC] THEN
  REWRITE_TAC[ty_list_write_operand_key; TISA_WP_SEQ] THEN MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\s. (!r. r < 8 ==> tregs s r = tregs st r) /\ tmem s = tmem a` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC; MP_TAC(SPEC `st:tisa_state` TY_LIST_WRITE_OPERAND_TAG_WP) THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `s:tisa_state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `tregs s 0 = tregs a 0 /\ tmem s = tmem a` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `0 < 8`]; ALL_TAC] THEN
  MP_TAC(MP (SPECL [`a:tisa_state`; `s:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
                   TY_LIST_RESERVATION_SAME_VIEW)
            (ASSUME `tregs s 0 = tregs a 0 /\ tmem s = tmem a`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty_list_word s 7 64 = (tail:int64) /\ ty_list_commit_geometry s` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ONCE_REWRITE_TAC[ARITH_RULE `64 = 8 * 8`] THEN
      ASM_SIMP_TAC[ARITH_RULE `256 <= l ==> 8 * 8 + 8 <= l`; ARITH_RULE `8 = 9 <=> F`] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[ty_list_reservation_plan]];
    ALL_TAC] THEN
  SUBGOAL_THEN `tmem(ty_list_scratch_put s 10 (tail:int64)) = tmem b` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP (SPECL [`s:tisa_state`; `a:tisa_state`] TISA_SAME_VIEW)
                   (ASSUME `tregs s 0 = tregs a 0 /\ tmem s = tmem a`)) THEN
    STRIP_TAC THEN EXPAND_TAC "b" THEN REWRITE_TAC[ty_list_scratch_put; TISA_TMEM_STORE] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. (!r. r < 8 ==> tregs u r = tregs s r) /\ tmem u = tmem b` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:tisa_state` THEN STRIP_TAC THEN
    SUBGOAL_THEN `tregs u 0 = tregs b 0 /\ tmem u = tmem b` MP_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE `0 < 8`]; ALL_TAC] THEN
    DISCH_THEN(fun same ->
      let plan = MP (SPECL [`b:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
                           TY_LIST_RESERVATION_SAME_VIEW) same in
      let key = MP (SPECL [`b:tisa_state`; `u:tisa_state`] TY_LIST_REQUEST_VIEW) same in
      let header = MP (SPECL [`st:tisa_state`; `b:tisa_state`; `u:tisa_state`]
                       TY_LIST_PLAN_HEADER_VIEW) same in
      ASM_SIMP_TAC[CONJUNCT1 plan; key; header]);
    MP_TAC(SPEC `s:tisa_state` TY_LIST_WRITE_OPERAND_TAIL_WP) THEN ASM_REWRITE_TAC[]]);;

let TY_LIST_WRITE_OPERAND_SEARCH_WP = prove
 (`!st old log. ty_list_reservation_plan st old log
      ==> tisa_wp (TSeq ty_list_write_operand_key ty_list_search)
           (\u. ty_list_search_pick old log (ty_list_cons_tag(tregs st 8),ty_list_word st 7 64) u /\
                ty_list_plan_header st u)
           (\k u. k = 2) st`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[TISA_WP_SEQ] THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC
    `\u. ty_list_reservation_plan u old log /\
          (!r. r < 8 ==> tregs u r = tregs st r) /\
          ty_list_request u = (ty_list_cons_tag(tregs st 8),ty_list_word st 7 64) /\
          ty_list_plan_header st u` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:tisa_state` THEN STRIP_TAC THEN
    MATCH_MP_TAC TISA_WP_MONO THEN
    EXISTS_TAC `\v. ty_list_search_pick old log (ty_list_request u) v /\ ty_list_plan_header u v` THEN
    EXISTS_TAC `\k:num v:tisa_state. k = 2` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[TY_LIST_PLAN_HEADER_TRANS];
      MATCH_MP_TAC (SPECL [`u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] TY_LIST_SEARCH_WP) THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC TY_LIST_WRITE_OPERAND_KEY_WP THEN ASM_REWRITE_TAC[]]);;

(* The loop coordinates select an operand from the end of the list. *)

let ty_list_operand_position = new_definition
 `ty_list_operand_position st = 2 EXP 31 * val(tregs st 1) + val(tregs st 3)`;;

let ty_list_operand_index = new_definition
 `ty_list_operand_index st = val(ty_list_word st 7 0) +
     (val(ty_list_word st 7 8) - 1 - ty_list_operand_position st)`;;

let ty_list_operand_id = new_definition
 `ty_list_operand_id st = ty_list_word st 6 (8 * ty_list_operand_index st)`;;

let ty_list_operand_type = new_definition
 `ty_list_operand_type st = ty_list_word st 3 (8 * val(ty_list_operand_id st))`;;

let ty_list_operand_readable = new_definition
 `ty_list_operand_readable st <=>
    ty_list_operand_position st < val(ty_list_word st 7 8) /\
    8 * (val(ty_list_word st 7 0) + val(ty_list_word st 7 8)) <= val(tisa_len st 6) /\
    8 * val(ty_list_operand_id st) + 8 <= val(tisa_len st 3) /\
    val(tisa_base st 6) + val(tisa_len st 6) < 2 EXP 64 /\
    val(tisa_base st 3) + val(tisa_len st 3) < 2 EXP 64`;;

let TY_LIST_OPERAND_INDEX_EXACT = prove
 (`!st. ty_list_operand_readable st
      ==> val(word_add
            (word_sub
              (word_sub (ty_list_word st 7 8) (word 1))
              (word_add (word_shl (tregs st 1) 31) (tregs st 3)))
            (ty_list_word st 7 0)) = ty_list_operand_index st`,
  GEN_TAC THEN REWRITE_TAC[ty_list_operand_readable; ty_list_operand_position; ty_list_operand_index] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `tisa_len st 6` VAL_BOUND_64) THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word_shl (tregs st 1) 31) = 2 EXP 31 * val(tregs st 1)` ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_VAL_SHL_EXACT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add (word_shl (tregs st 1) 31) (tregs st 3)) =
                2 EXP 31 * val(tregs st 1) + val(tregs st 3)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_shl (tregs st 1) 31:int64`; `tregs st 3`] TISA_VAL_ADD_EXACT) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub (ty_list_word st 7 8) (word 1)) = val(ty_list_word st 7 8) - 1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`ty_list_word st 7 8`; `word 1:int64`] TISA_VAL_SUB_EXACT) THEN
    LEAF_VAL_NUMERALS_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_sub (word_sub (ty_list_word st 7 8) (word 1))
          (word_add (word_shl (tregs st 1) 31) (tregs st 3))) =
    val(ty_list_word st 7 8) - 1 - (2 EXP 31 * val(tregs st 1) + val(tregs st 3))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_sub (ty_list_word st 7 8) (word 1):int64`;
                  `word_add (word_shl (tregs st 1) 31) (tregs st 3):int64`] TISA_VAL_SUB_EXACT) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MP_TAC(SPECL [`word_sub (word_sub (ty_list_word st 7 8) (word 1))
                        (word_add (word_shl (tregs st 1) 31) (tregs st 3)):int64`;
                  `ty_list_word st 7 0`] TISA_VAL_ADD_EXACT) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let TY_LIST_INDEXED_LOAD_IN_RANGE = prove
 (`!st r i. 8 * i + 8 <= val(tisa_len st r) /\
             val(tisa_base st r) + val(tisa_len st r) < 2 EXP 64
      ==> tisa_inside st r (&(val(tisa_base st r)) + &i * &2 pow 3) 0 /\
          tisa_inside st r (&(val(word_add (tisa_base st r) (word(8 * i))))) 8`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add (tisa_base st r) (word(8 * i))) = val(tisa_base st r) + 8 * i` SUBST1_TAC THENL
   [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&(val(tisa_base st r)) + &i * &2 pow 3 = &(val(tisa_base st r) + 8 * i):int` SUBST1_TAC THENL
   [REWRITE_TAC[INT_REDUCE_CONV `(&2:int) pow 3`; INT_OF_NUM_ADD; INT_OF_NUM_MUL;
                ARITH_RULE `i * 8 = 8 * i`];
    REWRITE_TAC[TISA_INSIDE_NUM] THEN ASM_ARITH_TAC]);;

let TY_LIST_READ_OPERAND_ID_WP = prove
 (`!st old log. ty_list_reservation_plan st old log /\ ty_list_operand_readable st
      ==> tisa_wp ty_list_read_operand_id
           (\u. (!r. r < 8 ==> tregs u r = tregs st r) /\ tmem u = tmem st /\
                tregs u 8 = ty_list_operand_type st /\
                tregs u 10 =
                   (if val(ty_list_operand_type st) < old then word 1 else word 0))
           (\k u. F) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `val(word_add (word_sub (word_sub (ty_list_word st 7 8) (word 1))
                           (word_add (word_shl (tregs st 1) 31) (tregs st 3)))
                 (ty_list_word st 7 0)) = ty_list_operand_index st` ASSUME_TAC THENL
   [MATCH_MP_TAC TY_LIST_OPERAND_INDEX_EXACT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `8 * ty_list_operand_index st + 8 <= val(tisa_len st 6)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[ty_list_operand_readable] o
                 check (fun th -> concl th = `ty_list_operand_readable st`)) THEN
    REWRITE_TAC[ty_list_operand_index] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(ty_list_word st 7 24) = old` ASSUME_TAC THENL
   [SUBGOAL_THEN `ty_list_word st 7 24 = word old` SUBST1_TAC THENL
     [ASM_MESON_TAC[ty_list_reservation_plan; ty_list_log_rep];
      MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN
      MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
                   TY_LIST_PLAN_COUNT_BOUND) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64 /\ 256 <= val(tisa_len st 7)`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_reservation_plan; ty_list_commit_geometry]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_operand_readable] o
    check (fun th -> concl th = `ty_list_operand_readable st`)) THEN
  MP_TAC(SPECL [`st:tisa_state`; `6`; `ty_list_operand_index st`] TY_LIST_INDEXED_LOAD_IN_RANGE) THEN
  MP_TAC(SPECL [`st:tisa_state`; `3`; `val(ty_list_operand_id st)`] TY_LIST_INDEXED_LOAD_IN_RANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ty_list_operand_id; ty_list_word; WORD_ADD_0]) THEN
  REWRITE_TAC[ty_list_read_operand_id] THEN LEAF_FOCUS_TAC
   (TISA_VCG_TAC THEN
    REWRITE_TAC[ty_list_operand_type; ty_list_operand_id; ty_list_word] THEN TISA_STATE_NORM_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `r < 8 ==> ~(r = 8) /\ ~(r = 9) /\ ~(r = 10) /\
                                     ~(8 = r) /\ ~(9 = r) /\ ~(10 = r)`]));;

let TY_LIST_PLAN_OPERAND_WP = prove
 (`!st old log. ty_list_reservation_plan st old log /\ ty_list_operand_readable st
      ==> tisa_wp ty_list_plan_operand
           (\u. val(ty_list_operand_type st) < old /\
                ty_list_search_pick old log
                  (ty_list_cons_tag(ty_list_operand_type st),ty_list_word st 7 64) u /\
                ty_list_plan_header st u)
           (\k u. k = 2) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tisa_wp; TY_LIST_PLAN_OPERAND_BLOCKS; TISA_RWP_THEN] THEN REWRITE_TAC[GSYM tisa_wp] THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC
   `\u. (!r. r < 8 ==> tregs u r = tregs st r) /\ tmem u = tmem st /\
         tregs u 8 = ty_list_operand_type st /\
         tregs u 10 = (if val(ty_list_operand_type st) < old then word 1 else word 0)` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC (SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
                  TY_LIST_READ_OPERAND_ID_WP) THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `u:tisa_state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `tregs u 0 = tregs st 0 /\ tmem u = tmem st` MP_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `0 < 8`]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (SPECL [`st:tisa_state`; `u:tisa_state`; `old:num`;
                 `log:((int64#int64)#num)list`] TY_LIST_RESERVATION_SAME_VIEW)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty_list_plan_header st u` ASSUME_TAC THENL
   [MP_TAC(SPECL [`st:tisa_state`; `st:tisa_state`; `u:tisa_state`] TY_LIST_PLAN_HEADER_VIEW) THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < 8`; ty_list_plan_header]; ALL_TAC] THEN
  ASM_CASES_TAC `val(ty_list_operand_type st) < old` THEN
  ASM_REWRITE_TAC[TISA_WP_IF; tisa_bool; VAL_WORD_0; VAL_WORD_1; LE_0; LE_REFL;
    WORD_REDUCE_CONV `(word 1:int64) = word 0`; TISA_WP_SKIP] THENL
   [GEN_REWRITE_TAC I [GSYM TISA_WP_SEQ] THEN MATCH_MP_TAC TISA_WP_MONO THEN
    EXISTS_TAC `\v. ty_list_search_pick old log (ty_list_cons_tag(tregs u 8),ty_list_word u 7 64) v /\
                     ty_list_plan_header u v` THEN
    EXISTS_TAC `\k:num v:tisa_state. k = 2` THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[TY_LIST_PLAN_HEADER_TRANS];
      MP_TAC(SPECL [`u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
                   TY_LIST_WRITE_OPERAND_SEARCH_WP) THEN ASM_REWRITE_TAC[]];
    TISA_VCG_TAC]);;
