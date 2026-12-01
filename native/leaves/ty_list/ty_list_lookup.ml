(* Search the prepared log at the selected slot. *)

needs "native/leaves/ty_list/ty_list_probe.ml";;

let ty_list_lookup_count = new_definition
 `ty_list_lookup_count =
    TSeq (TInstr (TLoadFrame TyPtr 9 14)) (TInstr (TLoad TyU64 8 7 9 9 (&48:int)))`;;

let ty_list_lookup_step = new_definition
 `ty_list_lookup_step =
    TSeq (TInstr (TShift ShiftLeft TyU64 10 8 2))
      (TSeq (TInstr (TLoadFrame TyPtr 11 14))
      (TSeq (TInstr (TAddr 7 10 11 (SOME 10) 3 (&128:int)))
      (TSeq (TInstr (TLoad TyU64 8 7 10 10 (&16:int)))
      (TSeq
      (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TInstr (TLoad TyU64 8 7 11 11 (&96:int))))
      (TSeq (TInstr (TCmp CondEq TyU64 11 10 (OpReg 11)))
      (TIf 11
      (TSeq
      (TSeq (TInstr (TLoadFrame TyPtr 10 14)) (TInstr (TLoad TyU64 8 7 10 10 (&24:int))))
      (TSeq (TInstr (TBin BinAdd TyU64 10 10 8))
      (TSeq (TInstr (TImm TyU64 11 (word 1)))
      (TSeq (TInstr (TBin BinAdd TyU64 10 10 11))
      (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TInstr (TStore 8 7 11 (&104:int) 10))))))) TSkip))))))`;;

let TY_LIST_LOOKUP_BLOCKS = prove
 (`ty_list_lookup_log =
     TSeq ty_list_lookup_count (TCountLoop 8 9 16777216 ty_list_lookup_step)`,
  REWRITE_TAC[ty_list_lookup_log; ty_list_lookup_count; ty_list_lookup_step]);;

let ty_list_lookup_prefix = new_recursive_definition num_RECURSION
 `(ty_list_lookup_prefix (log:(A#num)list) old slot v 0 = v) /\
  (ty_list_lookup_prefix log old slot v (SUC i) =
     if slot = SND(EL i log) then SUC(old + i)
     else ty_list_lookup_prefix log old slot v i)`;;

let TY_LIST_LOOKUP_PREFIX_CONS = prove
 (`!x (log:(A#num)list) old slot v i.
      ty_list_lookup_prefix (CONS x log) old slot v (SUC i) =
      ty_list_lookup_prefix log (SUC old) slot (if slot = SND x then SUC old else v) i`,
  REPEAT GEN_TAC THEN SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ty_list_lookup_prefix; EL; HD; TL; ADD_0;
                  ARITH_RULE `old + SUC i = SUC old + i`]);;

let TY_LIST_LOOKUP_PREFIX_FULL = prove
 (`!(log:(A#num)list) old slot v.
      ty_list_lookup_prefix log old slot v (LENGTH log) = ty_log_lookup log old slot v`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; TY_LIST_LOOKUP_PREFIX_CONS; ty_list_lookup_prefix; ty_log_lookup]);;

let TY_LIST_LOOKUP_COUNT_WP = prove
 (`!st old log. ty_list_reservation_plan st old log
      ==> tisa_wp ty_list_lookup_count
           (\u. (!r. r < 9 ==> tregs u r = tregs st r) /\ tmem u = tmem st /\
                tregs u 9 = word(LENGTH log)) (\k u. F) st`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TY_LIST_RESERVATION_PLAN_READY) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_commit_ready; ty_list_commit_geometry; ty_list_word] o
    check (fun th -> fst(strip_comb(concl th)) = `ty_list_commit_ready`)) THEN
  SUBGOAL_THEN `val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ty_list_lookup_count] THEN TISA_VCG_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `r < 9 ==> ~(r = 9) /\ ~(9 = r)`]);;

let TY_LIST_LOOKUP_STEP_WP = prove
 (`!st old log i.
      ty_list_reservation_plan st old log /\ i < LENGTH log /\ tregs st 8 = word i
      ==> tisa_wp ty_list_lookup_step
          (\u. (!r. r < 10 ==> tregs u r = tregs st r) /\
               tmem u = (if ty_list_word st 7 96 = word(SND(EL i log))
                         then tmem(ty_list_scratch_put st 13 (word(SUC(old + i))))
                         else tmem st))
          (\k u. F) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
          TY_LIST_RESERVATION_PLAN_READY) THEN
  ASM_REWRITE_TAC[ty_list_commit_ready; ty_list_commit_geometry; ty_list_word] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64 /\
                ty_list_frame_apart st 7` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word i:int64) = i` ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_shl (word i:int64) 2) = 4 * i` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`word i:int64`; `2`] TISA_VAL_SHL_EXACT) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `128 + 32 * i + 24 <= val(tisa_len st 7)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_word st 7 (128 + 32 * i + 16) =
                  word(SND(EL i (log:((int64#int64)#num)list)))` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_reservation_plan] o
      check (fun th -> concl th = `ty_list_reservation_plan st old log`)) THEN
    MP_TAC(SPEC `i:num` (CONJUNCT2(CONJUNCT2(REWRITE_RULE[ty_list_log_rep; ty_list_reserved_slot]
      (ASSUME `ty_list_log_rep st old (log:((int64#int64)#num)list)`))))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `word:num->int64` o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[WORD_VAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tisa_read st (word_add (tisa_base st 7) (word((8 * val(word_shl (word i:int64) 2) + 128) + 16))) 8 =
      word(SND(EL i (log:((int64#int64)#num)list)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `(8 * 4 * i + 128) + 16 = 128 + 32 * i + 16`;
                    GSYM ty_list_word];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ty_list_frame_apart]) THEN
  REWRITE_TAC[ty_list_lookup_step] THEN LEAF_FOCUS_TAC
   (TISA_VCG_TAC THEN
    REWRITE_TAC[ty_list_scratch_put; ty_list_word; TISA_TMEM_STORE; ADD1] THEN
    TISA_STATE_NORM_TAC THEN
    ASM_SIMP_TAC[GSYM WORD_ADD; ADD_ASSOC; EQ_SYM_EQ;
      ARITH_RULE `r < 10 ==> ~(r = 10) /\ ~(10 = r) /\ ~(r = 11) /\ ~(11 = r)`]));;
