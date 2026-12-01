(* The insertion guards leave the work log unchanged. The writer runs only
   after the checks and installs one new reservation. *)

needs "native/leaves/ty_list/ty_list_reservations.ml";;

let ty_list_reserve_checks = new_definition
 `ty_list_reserve_checks =
    TSeq (TInstr (TLoadFrame TyPtr 11 14))
      (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&112:int)))
      (TSeq (TInstr (TCmp CondEq TyU64 11 11 (OpImm (word 0))))
      (TSeq (TIf 11 (TSeq (TInstr (TImm TyU64 11 (word 0))) (TReturn 2 11)) TSkip)
      (TSeq (TInstr (TLoadFrame TyPtr 8 14))
      (TSeq (TInstr (TLoad TyU64 8 7 8 8 (&48:int)))
      (TSeq (TInstr (TLoadFrame TyPtr 9 14))
      (TSeq (TInstr (TLoad TyU64 8 7 9 9 (&56:int)))
      (TSeq (TInstr (TCmp CondUlt TyU64 10 8 (OpReg 9)))
      (TSeq (TIf 10 TSkip (TSeq (TInstr (TImm TyU64 11 (word 0))) (TReturn 2 11)))
      (TSeq (TInstr (TLoadFrame TyPtr 9 14))
      (TSeq (TInstr (TLoad TyU64 8 7 9 9 (&24:int)))
      (TSeq (TInstr (TBin BinAdd TyU64 9 9 8))
      (TSeq (TInstr (TLoadFrame TyPtr 10 14))
      (TSeq (TInstr (TLoad TyU64 8 7 10 10 (&32:int)))
      (TSeq (TInstr (TCmp CondUlt TyU64 11 9 (OpReg 10)))
      (TIf 11 TSkip (TSeq (TInstr (TImm TyU64 11 (word 0))) (TReturn 2 11))))))))))))))))))`;;

let ty_list_reserve_writes = new_definition
 `ty_list_reserve_writes =
    TSeq (TInstr (TShift ShiftLeft TyU64 10 8 2))
      (TSeq (TInstr (TLoadFrame TyPtr 11 14))
      (TSeq (TInstr (TAddr 7 10 11 (SOME 10) 3 (&128:int)))
      (TSeq (TInstr (TLoadFrame TyPtr 11 14))
      (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&72:int)))
      (TSeq (TInstr (TStore 8 7 10 (&0:int) 11))
      (TSeq (TInstr (TLoadFrame TyPtr 11 14))
      (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&80:int)))
      (TSeq (TInstr (TStore 8 7 10 (&8:int) 11))
      (TSeq (TInstr (TLoadFrame TyPtr 11 14))
      (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&96:int)))
      (TSeq (TInstr (TStore 8 7 10 (&16:int) 11))
      (TSeq (TInstr (TLoadFrame TyPtr 11 14))
      (TSeq (TInstr (TStore 8 7 11 (&64:int) 9))
      (TSeq (TInstr (TImm TyU64 11 (word 1)))
      (TSeq (TInstr (TBin BinAdd TyU64 8 8 11))
      (TSeq (TInstr (TLoadFrame TyPtr 10 14))
      (TSeq (TInstr (TStore 8 7 10 (&48:int) 8))
      (TInstr (TImm TyBool 7 (word 0))))))))))))))))))))`;;

let TY_LIST_RESERVE_BLOCKS = prove
 (`!st. tisa_exec ty_list_plan_insertion st =
        tisa_then (tisa_exec ty_list_reserve_checks st) (\u. tisa_exec ty_list_reserve_writes u)`,
  REWRITE_TAC[ty_list_plan_insertion; ty_list_reserve_checks; ty_list_reserve_writes;
              tisa_exec; TY_LIST_SEQ_ASSOC] THEN REWRITE_TAC[ETA_AX]);;

let ty_list_reserve_fits = new_definition
 `ty_list_reserve_fits st old n <=>
    ~(ty_list_word st 7 112 = word 0) /\
    n < (val(tisa_len st 7) - 128) DIV 32 /\
    old + n < val(tisa_len st 0) DIV 16`;;

let TY_LIST_VAL_CAPACITY = prove
 (`!(w:int64) off d. val(word((val w - off) DIV d):int64) = (val w - off) DIV d`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN
  MP_TAC(SPECL [`val(w:int64) - off`; `d:num`] DIV_LE) THEN
  MP_TAC(ARITH_RULE `val(w:int64) - off <= val w`) THEN
  MP_TAC(ISPEC `w:int64` VAL_BOUND_64) THEN ARITH_TAC);;

let TY_LIST_RESERVE_CHECKS_WP = prove
 (`!st old n. ty_list_commit_ready st old n /\ ty_list_capacity_words st
      ==> tisa_wp ty_list_reserve_checks
          (\u. ty_list_reserve_fits st old n /\
               tregs u 0 = tregs st 0 /\ tmem u = tmem st /\
               tregs u 8 = word n /\ tregs u 9 = word(old + n))
          (\k u. k = 2 /\ ~ty_list_reserve_fits st old n) st`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ty_list_commit_ready; ty_list_commit_geometry; ty_list_capacity_words; ty_list_word] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word n:int64) = n /\ val(word(old + n):int64) = old + n`
     STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN
    MP_TAC(ISPEC `tisa_len st 0` VAL_BOUND_64) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASSUME_TAC(REWRITE_RULE[SUB_0]
    (SPECL [`tisa_len st 0`; `0`; `16`] TY_LIST_VAL_CAPACITY)) THEN
  ASSUME_TAC(SPECL [`tisa_len st 7`; `128`; `32`] TY_LIST_VAL_CAPACITY) THEN
  ASSUME_TAC(REWRITE_RULE[WORD_ADD]
    (ASSUME `val(word(old + n):int64) = old + n`)) THEN
  REWRITE_TAC[ty_list_reserve_checks] THEN LEAF_FOCUS_TAC
   (TISA_VCG_TAC THEN REWRITE_TAC[ty_list_reserve_fits; ty_list_word] THEN
    TISA_STATE_NORM_TAC THEN ASM_REWRITE_TAC[GSYM WORD_ADD] THEN ASM_ARITH_TAC));;

let TY_LIST_RESERVE_RANGE = prove
 (`!st old n. ty_list_commit_geometry st /\ ty_list_reserve_fits st old n
      ==> 8 * (16 + 4 * n + 2) + 8 <= val(tisa_len st 7)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_commit_geometry; ty_list_reserve_fits] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `32 * (n + 1) <= val(tisa_len st 7) - 128` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM LE_RDIV_EQ; ARITH_EQ; ARITH_RULE `n < m ==> n + 1 <= m`];
    ASM_ARITH_TAC]);;

let ty_list_reserved_state = new_definition
 `ty_list_reserved_state st old n =
    let b = tisa_base st 7 in
    let j = 4 * n in
    tisa_store (word_add b (word(8 * 6))) 8 (word(SUC n))
      (tisa_store (word_add b (word(8 * 8))) 8 (word(old + n))
        (tisa_store (word_add b (word(8 * (16 + j + 2)))) 8 (ty_list_word st 7 96)
          (tisa_store (word_add b (word(8 * (16 + j + 1)))) 8 (ty_list_word st 7 80)
            (tisa_store (word_add b (word(8 * (16 + j)))) 8 (ty_list_word st 7 72) st))))`;;

let TY_LIST_RESERVE_STORE_BOUNDS = ARITH_RULE
 `8 * (16 + 4 * n + 2) + 8 <= l
  ==> 8 * 6 + 8 <= l /\ 8 * 8 + 8 <= l /\
      8 * (16 + 4 * n) + 8 <= l /\ 8 * (16 + 4 * n + 1) + 8 <= l`;;

let TY_LIST_WORK_STORE_FWORD = prove
 (`!st u j v i. ty_list_commit_geometry st /\ tregs u 0 = tregs st 0 /\
                8 * j + 8 <= val(tisa_len st 7) /\ i < 24
    ==> tisa_fword (tisa_store (word_add (tisa_base st 7) (word(8 * j))) 8 v u) i =
        tisa_fword u i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_commit_geometry] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64 /\
                ty_list_frame_apart st 7` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add (tisa_base st 7) (word(8 * j))) = val(tisa_base st 7) + 8 * j`
    ASSUME_TAC THENL [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC TISA_FWORD_STORE_OUTSIDE THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ty_list_frame_apart]) THEN ASM_ARITH_TAC);;

let TY_LIST_RESERVED_STATE_FRAME = prove
 (`!st old n. ty_list_commit_geometry st /\ ty_list_reserve_fits st old n
      ==> tregs (ty_list_reserved_state st old n) 0 = tregs st 0 /\
          (!r. r < 12 ==> tisa_base (ty_list_reserved_state st old n) r = tisa_base st r /\
                          tisa_len (ty_list_reserved_state st old n) r = tisa_len st r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `n:num`] TY_LIST_RESERVE_RANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TY_LIST_RESERVE_STORE_BOUNDS) THEN
  SUBGOAL_THEN `!i. i < 24 ==> tisa_fword (ty_list_reserved_state st old n) i = tisa_fword st i`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[ty_list_reserved_state; LET_DEF; LET_END_DEF;
                 TY_LIST_WORK_STORE_FWORD; TISA_TREGS_STORE];
    CONJ_TAC THENL
     [REWRITE_TAC[ty_list_reserved_state; LET_DEF; LET_END_DEF; TISA_TREGS_STORE];
      ASM_SIMP_TAC[tisa_base; tisa_len;
                   ARITH_RULE `r < 12 ==> 2 * r < 24 /\ 2 * r + 1 < 24`]]]);;

let TY_LIST_WORK_STORE_READ = prove
 (`!st u i j v. val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64 /\
                8 * i + 8 <= val(tisa_len st 7) /\ 8 * j + 8 <= val(tisa_len st 7)
    ==> tisa_read (tisa_store (word_add (tisa_base st 7) (word(8 * i))) 8 v u)
                  (word_add (tisa_base st 7) (word(8 * j))) 8 =
        if j = i then v else tisa_read u (word_add (tisa_base st 7) (word(8 * j))) 8`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add (tisa_base st 7) (word(8 * i))) = val(tisa_base st 7) + 8 * i /\
                val(word_add (tisa_base st 7) (word(8 * j))) = val(tisa_base st 7) + 8 * j`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `j:num = i` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC TISA_READ_STORE_SAME; MATCH_MP_TAC TISA_READ_STORE_APART] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let TY_LIST_RESERVED_STATE_WORK = prove
 (`!st old n j. ty_list_commit_geometry st /\ ty_list_reserve_fits st old n /\
                8 * j + 8 <= val(tisa_len st 7)
    ==> ty_list_word (ty_list_reserved_state st old n) 7 (8 * j) =
        if j = 6 then word(SUC n) else if j = 8 then word(old + n)
        else if j = 16 + 4 * n + 2 then ty_list_word st 7 96
        else if j = 16 + 4 * n + 1 then ty_list_word st 7 80
        else if j = 16 + 4 * n then ty_list_word st 7 72 else ty_list_word st 7 (8 * j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `n:num`] TY_LIST_RESERVED_STATE_FRAME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `n:num`] TY_LIST_RESERVE_RANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TY_LIST_RESERVE_STORE_BOUNDS) THEN
  SUBGOAL_THEN `val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_commit_geometry]; ALL_TAC] THEN
  ASM_SIMP_TAC[ty_list_word; ARITH_RULE `7 < 12`] THEN
  ASM_SIMP_TAC[ty_list_reserved_state; LET_DEF; LET_END_DEF; TY_LIST_WORK_STORE_READ] THEN
  REWRITE_TAC[ty_list_word]);;

let TY_LIST_WORK_STORE_TABLE_READ = prove
 (`!st u j v r off. ty_list_commit_geometry st /\ 8 * j + 8 <= val(tisa_len st 7) /\
                    r < 3 /\ off + 8 <= val(tisa_len st r)
    ==> tisa_read (tisa_store (word_add (tisa_base st 7) (word(8 * j))) 8 v u)
                  (word_add (tisa_base st r) (word off)) 8 =
        tisa_read u (word_add (tisa_base st r) (word off)) 8`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_commit_geometry] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64 /\
                val(tisa_base st r) + val(tisa_len st r) < 2 EXP 64 /\
                ty_list_regions_apart st r 7` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add (tisa_base st 7) (word(8 * j))) = val(tisa_base st 7) + 8 * j /\
                val(word_add (tisa_base st r) (word off)) = val(tisa_base st r) + off`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC TISA_READ_STORE_APART THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ty_list_regions_apart]) THEN ASM_ARITH_TAC);;

let TY_LIST_RESERVED_STATE_TABLE = prove
 (`!st old n r off. ty_list_commit_geometry st /\ ty_list_reserve_fits st old n /\
                    r < 3 /\ off + 8 <= val(tisa_len st r)
    ==> ty_list_word (ty_list_reserved_state st old n) r off = ty_list_word st r off`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `n:num`] TY_LIST_RESERVED_STATE_FRAME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `n:num`] TY_LIST_RESERVE_RANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TY_LIST_RESERVE_STORE_BOUNDS) THEN
  ASM_SIMP_TAC[ty_list_word; ARITH_RULE `r < 3 ==> r < 12`] THEN
  ASM_SIMP_TAC[ty_list_reserved_state; LET_DEF; LET_END_DEF; TY_LIST_WORK_STORE_TABLE_READ]);;

let TY_LIST_RESERVED_STATE_OLD_WORK = prove
 (`!st old n j. ty_list_commit_geometry st /\ ty_list_reserve_fits st old n /\
                j < 16 + 4 * n /\ ~(j = 6) /\ ~(j = 8)
      ==> ty_list_word (ty_list_reserved_state st old n) 7 (8 * j) = ty_list_word st 7 (8 * j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `n:num`] TY_LIST_RESERVE_RANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `8 * j + 8 <= val(tisa_len st 7) /\
                ~(j = 16 + 4 * n) /\ ~(j = 16 + 4 * n + 1) /\ ~(j = 16 + 4 * n + 2)`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `n:num`; `j:num`] TY_LIST_RESERVED_STATE_WORK) THEN
  ASM_REWRITE_TAC[]);;

let TY_LIST_RESERVED_STATE_INSERTED = prove
 (`!st old n. ty_list_commit_geometry st /\ ty_list_reserve_fits st old n
      ==> let u = ty_list_reserved_state st old n in
          ty_list_word u 7 48 = word(SUC n) /\ ty_list_word u 7 64 = word(old + n) /\
          ty_list_word u 7 (128 + 32 * n) = ty_list_word st 7 72 /\
          ty_list_word u 7 (128 + 32 * n + 8) = ty_list_word st 7 80 /\
          ty_list_reserved_slot u n = val(ty_list_word st 7 96)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `n:num`] TY_LIST_RESERVE_RANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TY_LIST_RESERVE_STORE_BOUNDS) THEN
  MAP_EVERY (fun j -> MP_TAC(SPECL [`st:tisa_state`; `old:num`; `n:num`; j] TY_LIST_RESERVED_STATE_WORK))
    [`6`; `8`; `16 + 4 * n`; `16 + 4 * n + 1`; `16 + 4 * n + 2`] THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; ty_list_reserved_slot] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `8 * (16 + 4 * n) = 128 + 32 * n /\
                          8 * (16 + 4 * n + 1) = 128 + 32 * n + 8 /\
                          8 * (16 + 4 * n + 2) = 128 + 32 * n + 16`;
    ARITH_RULE `~(16 + 4 * n = 6) /\ ~(16 + 4 * n = 8) /\
                ~(16 + 4 * n + 1 = 6) /\ ~(16 + 4 * n + 1 = 8) /\
                ~(16 + 4 * n + 2 = 6) /\ ~(16 + 4 * n + 2 = 8) /\
                ~(16 + 4 * n = 16 + 4 * n + 1) /\ ~(16 + 4 * n = 16 + 4 * n + 2) /\
                ~(16 + 4 * n + 1 = 16 + 4 * n + 2)`] THEN MESON_TAC[]);;

let TY_LIST_RESERVED_STATE_OLD_ENTRY = prove
 (`!st old n i. ty_list_commit_geometry st /\ ty_list_reserve_fits st old n /\ i < n
      ==> let u = ty_list_reserved_state st old n in
          ty_list_word u 7 (128 + 32 * i) = ty_list_word st 7 (128 + 32 * i) /\
          ty_list_word u 7 (128 + 32 * i + 8) = ty_list_word st 7 (128 + 32 * i + 8) /\
          ty_list_reserved_slot u i = ty_list_reserved_slot st i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun j -> MP_TAC(SPECL [`st:tisa_state`; `old:num`; `n:num`; j] TY_LIST_RESERVED_STATE_OLD_WORK))
    [`16 + 4 * i`; `16 + 4 * i + 1`; `16 + 4 * i + 2`] THEN
  ASM_SIMP_TAC[LET_DEF; LET_END_DEF; ty_list_reserved_slot;
    ARITH_RULE `i < n ==> 16 + 4 * i < 16 + 4 * n /\
                         16 + 4 * i + 1 < 16 + 4 * n /\ 16 + 4 * i + 2 < 16 + 4 * n`;
    ARITH_RULE `~(16 + 4 * i = 6) /\ ~(16 + 4 * i = 8) /\
                ~(16 + 4 * i + 1 = 6) /\ ~(16 + 4 * i + 1 = 8) /\
                ~(16 + 4 * i + 2 = 6) /\ ~(16 + 4 * i + 2 = 8)`;
    ARITH_RULE `8 * (16 + 4 * i) = 128 + 32 * i /\
                8 * (16 + 4 * i + 1) = 128 + 32 * i + 8 /\
                8 * (16 + 4 * i + 2) = 128 + 32 * i + 16`] THEN MESON_TAC[]);;

let TY_LIST_RESERVED_STATE_LOG = prove
 (`!st old log. ty_list_commit_geometry st /\ ty_list_reserve_fits st old (LENGTH log) /\
                ty_list_log_rep st old log
      ==> ty_list_log_rep (ty_list_reserved_state st old (LENGTH log)) old
            (APPEND log [((ty_list_word st 7 72,ty_list_word st 7 80),val(ty_list_word st 7 96))])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `n = LENGTH (log:((int64#int64)#num)list)` THEN
  ABBREV_TAC `u = ty_list_reserved_state st old n` THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `n:num`] TY_LIST_RESERVED_STATE_INSERTED) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `n:num`; `3`] TY_LIST_RESERVED_STATE_OLD_WORK) THEN
  ASM_REWRITE_TAC[ARITH_RULE `3 < 16 + 4 * n /\ ~(3 = 6) /\ ~(3 = 8) /\ 8 * 3 = 24`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_log_rep] o
    check (fun th -> fst(strip_comb(concl th)) = `ty_list_log_rep`)) THEN
  ASM_REWRITE_TAC[ty_list_log_rep; LENGTH_APPEND; LENGTH; ARITH_RULE `n + SUC 0 = SUC n`] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `i:num < n` THENL
   [MP_TAC(SPECL [`st:tisa_state`; `old:num`; `n:num`; `i:num`] TY_LIST_RESERVED_STATE_OLD_ENTRY) THEN
    ASM_SIMP_TAC[LET_DEF; LET_END_DEF; EL_APPEND] THEN MESON_TAC[];
    SUBGOAL_THEN `i:num = n` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[EL_APPEND; LT_REFL; SUB_REFL; EL; HD; FST; SND]]]);;

let TY_LIST_RESERVE_WRITES_WP = prove
 (`!st old n. ty_list_commit_ready st old n /\ ty_list_reserve_fits st old n /\
              tregs st 8 = word n /\ tregs st 9 = word(old + n)
      ==> tisa_wp ty_list_reserve_writes
          (\u. tregs u 0 = tregs st 0 /\ tregs u 7 = word 0 /\
               tmem u = tmem(ty_list_reserved_state st old n))
          (\k u. F) st`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `128 + 32 * n + 24 <= val(tisa_len st 7)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `8 * (16 + 4 * n + 2) + 8 <= l ==> 128 + 32 * n + 24 <= l`) THEN
    MATCH_MP_TAC (SPECL [`st:tisa_state`; `old:num`; `n:num`] TY_LIST_RESERVE_RANGE) THEN
    ASM_MESON_TAC[ty_list_commit_ready]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_commit_ready; ty_list_commit_geometry;
                   ty_list_reserve_fits] o check (fun th -> is_conj(concl th))) THEN
  SUBGOAL_THEN `val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64 /\
                ty_list_frame_apart st 7` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word n:int64) = n` ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_shl (word n:int64) 2) = 4 * n` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`word n:int64`; `2`] TISA_VAL_SHL_EXACT) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ty_list_frame_apart]) THEN
  REWRITE_TAC[ty_list_reserve_writes] THEN LEAF_FOCUS_TAC
   (TISA_VCG_TAC THEN REWRITE_TAC[ty_list_reserved_state; ty_list_word; LET_DEF; LET_END_DEF;
                TISA_TMEM_STORE; ADD1] THEN
    TISA_STATE_NORM_TAC THEN ASM_REWRITE_TAC[GSYM WORD_ADD;
    ARITH_RULE `8 * 4 * n + 128 = 128 + 32 * n /\
                8 * (16 + 4 * n) = 128 + 32 * n /\
                8 * (16 + 4 * n + 1) = 128 + 32 * n + 8 /\
                8 * (16 + 4 * n + 2) = 128 + 32 * n + 16`; ADD_ASSOC]));;
