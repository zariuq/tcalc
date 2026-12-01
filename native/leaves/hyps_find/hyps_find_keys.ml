(* Decode the two words of a hypothesis row, including the packed head bound. *)

needs "Library/words.ml";;
needs "native/hol/plan_row_keys.ml";;

let PL_KEY_WORD64 = prove
 (`!k0 k1 tag a b.
     pl_key (val(k0:int64)) (val(k1:int64)) = (tag,a,b) <=>
     tag < 8 /\ a < 2 EXP 61 /\ k0 = word(tag + 8 * a) /\ val k1 = b`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[pl_key;PAIR_EQ] THEN STRIP_TAC THEN
    MP_TAC(MP (SPECL [`val(k0:int64)`;`8`] DIVISION) (ARITH_RULE `~(8 = 0)`)) THEN
    MP_TAC(REWRITE_RULE[DIMINDEX_64] (ISPEC `k0:int64` VAL_BOUND)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
    SUBGOAL_THEN `val(k0:int64) = tag + 8 * a`
      (fun th -> ACCEPT_TAC(SYM(REWRITE_RULE[th] (ISPEC `k0:int64` WORD_VAL)))) THEN
    ASM_ARITH_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `val(word(tag + 8 * a):int64) = tag + 8 * a` SUBST1_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[PL_KEY_PACK]]]);;

let HYPS_FIND_NIL_KEY = prove
 (`!k0 k1.
     pl_key (val(k0:int64)) (val(k1:int64)) = (5,0,0) <=> k0 = word 5 /\ k1 = word 0`,
  REWRITE_TAC[PL_KEY_WORD64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[VAL_EQ_0]);;

let HYPS_FIND_CELL_KEY = prove
 (`!k0 k1 a b.
     pl_key (val(k0:int64)) (val(k1:int64)) = (6,a,b) <=>
     a < 2 EXP 61 /\ k0 = word(6 + 8 * a) /\ val k1 = b`,
  REWRITE_TAC[PL_KEY_WORD64;ARITH_RULE `6 < 8`]);;

let HYPS_FIND_MAX_HEAD_KEY = prove
 (`!k1:int64. pl_key (val(word(6 + 8 * (2 EXP 61 - 1)):int64)) (val k1) =
              (6,2 EXP 61 - 1,val k1)`,
  REWRITE_TAC[HYPS_FIND_CELL_KEY] THEN CONV_TAC NUM_REDUCE_CONV);;

let HYPS_FIND_HEAD_OVERFLOW = prove
 (`!k0 k1 b. ~(pl_key (val(k0:int64)) (val(k1:int64)) = (6,2 EXP 61,b))`,
  REWRITE_TAC[HYPS_FIND_CELL_KEY;LT_REFL]);;
