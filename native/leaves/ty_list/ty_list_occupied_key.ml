(* Compare the two key words before selecting an existing row. *)

needs "native/leaves/ty_list/ty_list_occupied.ml";;

let ty_list_occupied_compare = new_definition
 `ty_list_occupied_compare r =
    TSeq (TInstr (TLoad TyU64 8 r 10 9 (&0:int)))
      (TSeq (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TInstr (TLoad TyU64 8 7 11 11 (&72:int))))
      (TSeq (TInstr (TCmp CondEq TyU64 11 10 (OpReg 11)))
      (TIf 11
        (TSeq (TInstr (TLoad TyU64 8 r 10 9 (&8:int)))
          (TSeq (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TInstr (TLoad TyU64 8 7 11 11 (&80:int))))
          (TSeq (TInstr (TCmp CondEq TyU64 11 10 (OpReg 11)))
          (TIf 11
            (TSeq (TSeq (TInstr (TLoadFrame TyPtr 10 14)) (TInstr (TStore 8 7 10 (&64:int) 8)))
                  (TInstr (TImm TyBool 7 (word 0)))) TSkip)))) TSkip)))`;;

let TY_LIST_OCCUPIED_COMPARE_WP = prove
 (`!st old log r off.
      ty_list_reservation_plan st old log /\ (r = 0 \/ r = 7) /\ off + 16 <= val(tisa_len st r) /\
      tregs st 9 = word_add (tisa_base st r) (word off)
      ==> tisa_wp (ty_list_occupied_compare r)
           (\u. (!j. j < 7 \/ j = 8 ==> tregs u j = tregs st j) /\
                (let same = (ty_list_word st r off = ty_list_word st 7 72 /\
                             ty_list_word st r (off + 8) = ty_list_word st 7 80) in
                 tregs u 7 = (if same then word 0 else tregs st 7) /\
                 tmem u = (if same then tmem(ty_list_scratch_put st 8 (tregs st 8)) else tmem st)))
           (\k u. F) st`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ty_list_commit_geometry st` MP_TAC THENL
   [ASM_MESON_TAC[ty_list_reservation_plan];
    REWRITE_TAC[ty_list_commit_geometry] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] THEN
  SUBGOAL_THEN `val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64 /\
                val(tisa_base st r) + val(tisa_len st r) < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `0 < 3`]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add (tisa_base st r) (word off):int64) = val(tisa_base st r) + off`
    ASSUME_TAC THENL [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ty_list_occupied_compare; LET_DEF; LET_END_DEF] THEN LEAF_FOCUS_TAC
   (TISA_VCG_TAC THEN
    REWRITE_TAC[ty_list_scratch_put; ty_list_word; TISA_TMEM_STORE] THEN
    TISA_STATE_NORM_TAC THEN
    ASM_SIMP_TAC[GSYM WORD_ADD; ADD_ASSOC; EQ_SYM_EQ;
      ARITH_RULE `j < 7 \/ j = 8 ==> ~(j = 7) /\ ~(j = 10) /\ ~(j = 11) /\
                                  ~(7 = j) /\ ~(10 = j) /\ ~(11 = j)`]));;

let TY_LIST_OCCUPIED_READ_BLOCKS = prove
 (`!st. tisa_exec ty_list_occupied_read st =
        tisa_then (tisa_instr (TCmp CondUlt TyU64 11 8 (OpReg 9)) st)
          (\u. tisa_exec
            (TIf 11
               (TSeq (TInstr (TShift ShiftLeft TyU64 10 8 1))
                 (TSeq (TInstr (TLoadFrame TyPtr 9 0))
                   (TSeq (TInstr (TAddr 0 9 9 (SOME 10) 3 (&0:int))) (ty_list_occupied_compare 0))))
               (TSeq (TInstr (TBin BinSub TyU64 10 8 9))
                 (TSeq (TInstr (TShift ShiftLeft TyU64 10 10 2))
                   (TSeq (TInstr (TLoadFrame TyPtr 9 14))
                     (TSeq (TInstr (TAddr 7 9 9 (SOME 10) 3 (&128:int))) (ty_list_occupied_compare 7)))))) u)`,
  REWRITE_TAC[ty_list_occupied_read; ty_list_occupied_compare; tisa_exec; TY_LIST_SEQ_ASSOC]);;
