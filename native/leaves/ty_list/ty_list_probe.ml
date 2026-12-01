(* Select a bounded slot and read its entry in the published hash table. *)

needs "native/leaves/ty_list/ty_list_reserve_step.ml";;

let ty_list_probe_head = new_definition
 `ty_list_probe_head =
    TSeq (TInstr (TLoadFrame TyPtr 8 14))
      (TSeq (TInstr (TLoad TyU64 8 7 8 8 (&88:int)))
      (TSeq (TInstr (TBin BinAdd TyU64 8 8 5))
      (TSeq (TInstr (TImm TyU64 9 (word 1)))
      (TSeq (TInstr (TBin BinSub TyU64 9 6 9))
      (TSeq (TInstr (TBin BinAnd TyU64 8 8 9))
      (TSeq (TInstr (TLoadFrame TyPtr 9 14))
      (TSeq (TInstr (TStore 8 7 9 (&96:int) 8))
      (TSeq (TInstr (TLoadFrame TyPtr 9 2))
      (TSeq (TInstr (TAddr 1 9 9 (SOME 8) 3 (&0:int)))
      (TSeq (TInstr (TLoad TyU64 8 1 8 9 (&0:int)))
      (TSeq (TInstr (TLoadFrame TyPtr 9 14))
      (TInstr (TStore 8 7 9 (&104:int) 8)))))))))))))`;;

let ty_list_probe_tail = new_definition
 `ty_list_probe_tail =
    TSeq (TInstr (TCmp CondEq TyU64 10 8 (OpImm (word 0))))
      (TSeq (TIf 10 ty_list_lookup_log TSkip)
      (TSeq (TInstr (TLoadFrame TyPtr 8 14))
      (TSeq (TInstr (TLoad TyU64 8 7 8 8 (&104:int)))
      (TSeq (TInstr (TCmp CondEq TyU64 10 8 (OpImm (word 0))))
      (TIf 10 ty_list_plan_insertion ty_list_check_occupied)))))`;;

let TY_LIST_PROBE_BLOCKS = prove
 (`!st. tisa_exec ty_list_probe st =
        tisa_then (tisa_exec ty_list_probe_head st) (\u. tisa_exec ty_list_probe_tail u)`,
  REWRITE_TAC[ty_list_probe; ty_list_probe_head; ty_list_probe_tail;
              tisa_exec; TY_LIST_SEQ_ASSOC] THEN REWRITE_TAC[ETA_AX]);;

let ty_list_probe_slot = new_definition
 `ty_list_probe_slot st =
    word_and (word_add (ty_list_word st 7 88) (tregs st 5))
             (word_sub (tregs st 6) (word 1))`;;

let TY_LIST_PROBE_SLOT_BOUND = prove
 (`!st. 0 < val(tregs st 6) ==> val(ty_list_probe_slot st) < val(tregs st 6)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word_sub (tregs st 6) (word 1)) = val(tregs st 6) - 1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`tregs st 6`; `word 1:int64`] TISA_VAL_SUB_EXACT) THEN
    LEAF_VAL_NUMERALS_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[ty_list_probe_slot] THEN
    MP_TAC(ISPECL [`word_add (ty_list_word st 7 88) (tregs st 5)`;
                   `word_sub (tregs st 6) (word 1)`] (CONJUNCT2 VAL_WORD_AND_LE)) THEN
    ASM_ARITH_TAC]);;

let ty_list_probe_head_memory = new_definition
 `ty_list_probe_head_memory st =
    let b = tisa_base st 7 in
    let p = ty_list_probe_slot st in
    tmem(tisa_store (word_add b (word 104)) 8 (ty_list_word st 1 (8 * val p))
           (tisa_store (word_add b (word 96)) 8 p st))`;;

let TY_LIST_PROBE_HEAD_WP = prove
 (`!st. ty_list_commit_geometry st /\ 0 < val(tregs st 6) /\
         val(tregs st 6) = val(tisa_len st 1) DIV 8
    ==> tisa_wp ty_list_probe_head
         (\u. (!r. r < 8 ==> tregs u r = tregs st r) /\
              tregs u 8 = ty_list_word st 1 (8 * val(ty_list_probe_slot st)) /\
              tmem u = ty_list_probe_head_memory st)
         (\k u. F) st`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `8 * val(ty_list_probe_slot st) + 8 <= val(tisa_len st 1)` ASSUME_TAC THENL
   [MP_TAC(SPEC `st:tisa_state` TY_LIST_PROBE_SLOT_BOUND) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `8 * x + 8 = 8 * (x + 1)`] THEN
    SIMP_TAC[GSYM LE_RDIV_EQ; ARITH_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_commit_geometry] o
    check (fun th -> concl th = `ty_list_commit_geometry st`)) THEN
  SUBGOAL_THEN `val(tisa_base st 1) + val(tisa_len st 1) < 2 EXP 64 /\
                val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64 /\
                ty_list_frame_apart st 7 /\ ty_list_regions_apart st 1 7`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ARITH_RULE `1 < 3`]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ty_list_frame_apart; ty_list_regions_apart;
                              ty_list_probe_slot; ty_list_word]) THEN
  REWRITE_TAC[ty_list_probe_head] THEN LEAF_FOCUS_TAC
   (TISA_VCG_TAC THEN
    REWRITE_TAC[ty_list_probe_head_memory; LET_DEF; LET_END_DEF; ty_list_probe_slot;
                ty_list_word; TISA_TMEM_STORE] THEN
    TISA_STATE_NORM_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `r < 8 ==> ~(r = 8) /\ ~(8 = r) /\ ~(r = 9) /\ ~(9 = r)`]));;

let ty_list_scratch_put = new_definition
 `ty_list_scratch_put st j v = tisa_store (word_add (tisa_base st 7) (word(8 * j))) 8 v st`;;

let TY_LIST_SCRATCH_PUT_VIEW = prove
 (`!st j v. ty_list_commit_geometry st /\ 8 * j + 8 <= val(tisa_len st 7)
      ==> let u = ty_list_scratch_put st j v in
          tregs u 0 = tregs st 0 /\ ty_list_commit_geometry u /\
          (!r. r < 12 ==> tisa_base u r = tisa_base st r /\ tisa_len u r = tisa_len st r) /\
          (!r off. r < 3 /\ off + 8 <= val(tisa_len st r)
                   ==> ty_list_word u r off = ty_list_word st r off) /\
          (!k. 8 * k + 8 <= val(tisa_len st 7)
               ==> ty_list_word u 7 (8 * k) = if k = j then v else ty_list_word st 7 (8 * k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `u = ty_list_scratch_put st j (v:int64)` THEN
  SUBGOAL_THEN `tregs u 0 = tregs st 0 /\ (!i. i < 24 ==> tisa_fword u i = tisa_fword st i)`
    STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[ty_list_scratch_put; TISA_TREGS_STORE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TY_LIST_WORK_STORE_FWORD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!r. r < 12 ==> tisa_base u r = tisa_base st r /\ tisa_len u r = tisa_len st r`
    ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[tisa_base; tisa_len; ARITH_RULE `r < 12 ==> 2 * r < 24 /\ 2 * r + 1 < 24`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `ty_list_commit_geometry st` THEN
    REWRITE_TAC[ty_list_commit_geometry; ty_list_frame_apart; ty_list_regions_apart] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < 12 /\ 1 < 12 /\ 2 < 12 /\ 7 < 12`;
      ARITH_RULE `r < 3 \/ r = 7 ==> r < 12`; ARITH_RULE `r < 3 ==> r < 12`];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ty_list_word; ARITH_RULE `r < 3 ==> r < 12`] THEN
    EXPAND_TAC "u" THEN REWRITE_TAC[ty_list_scratch_put] THEN
    ASM_SIMP_TAC[TY_LIST_WORK_STORE_TABLE_READ];
    GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[ty_list_word; ARITH_RULE `7 < 12`] THEN
    SUBGOAL_THEN `val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64` ASSUME_TAC THENL
     [ASM_MESON_TAC[ty_list_commit_geometry]; ALL_TAC] THEN
    EXPAND_TAC "u" THEN REWRITE_TAC[ty_list_scratch_put] THEN
    ASM_SIMP_TAC[TY_LIST_WORK_STORE_READ]]);;

let TY_LIST_SCRATCH_PUT_PLAN = prove
 (`!st old log j v. ty_list_reservation_plan st old log /\ 8 <= j /\ j < 16
      ==> ty_list_reservation_plan (ty_list_scratch_put st j v) old log`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `128 + 32 * LENGTH (log:((int64#int64)#num)list) <= val(tisa_len st 7)`
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
           TY_LIST_RESERVATION_PLAN_READY) THEN
    ASM_REWRITE_TAC[ty_list_commit_ready] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_reservation_plan] o
    check (fun th -> concl th = `ty_list_reservation_plan st old log`)) THEN
  SUBGOAL_THEN `256 <= val(tisa_len st 7) /\ 8 <= val(tisa_len st 2)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_commit_geometry]; ALL_TAC] THEN
  ABBREV_TAC `u = ty_list_scratch_put st j (v:int64)` THEN
  MP_TAC(SPECL [`st:tisa_state`; `j:num`; `v:int64`] TY_LIST_SCRATCH_PUT_VIEW) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `!k. k < 8 ==> ty_list_word u 7 (8 * k) = ty_list_word st 7 (8 * k)`
    ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `k < 8 /\ 256 <= l ==> 8 * k + 8 <= l`;
                 ARITH_RULE `k < 8 /\ 8 <= j ==> ~(k = j)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `ty_log_ok (log:((int64#int64)#num)list) (val(tisa_len st 1) DIV 8)
                          (\i. val(ty_list_word u 1 (8 * i)))` ASSUME_TAC THENL
   [MATCH_MP_TAC (ISPECL [`log:((int64#int64)#num)list`; `val(tisa_len st 1) DIV 8`;
                   `\i. val(ty_list_word st 1 (8 * i))`; `\i. val(ty_list_word u 1 (8 * i))`]
                  TY_LIST_LOG_SLOT_VIEW) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `8 * i + 8 <= val(tisa_len st 1)` ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `8 * i + 8 = 8 * (i + 1)`] THEN
      ASM_SIMP_TAC[GSYM LE_RDIV_EQ; ARITH_EQ; ARITH_RULE `i < m ==> i + 1 <= m`];
      ASM_SIMP_TAC[ARITH_RULE `1 < 3`]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_log_rep u old (log:((int64#int64)#num)list)` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_log_rep] o
      check (fun th -> concl th = `ty_list_log_rep st old (log:((int64#int64)#num)list)`)) THEN
    SUBGOAL_THEN `ty_list_word u 7 24 = ty_list_word st 7 24 /\
                  ty_list_word u 7 48 = ty_list_word st 7 48` STRIP_ASSUME_TAC THENL
     [MAP_EVERY (fun k -> MP_TAC(SPEC k (ASSUME
         `!k. k < 8 ==> ty_list_word u 7 (8 * k) = ty_list_word st 7 (8 * k)`))) [`3`; `6`] THEN
      CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[];
      ASM_REWRITE_TAC[ty_list_log_rep]] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `8 * (16 + 4 * i) + 8 <= val(tisa_len st 7) /\
                  8 * (16 + 4 * i + 1) + 8 <= val(tisa_len st 7) /\
                  8 * (16 + 4 * i + 2) + 8 <= val(tisa_len st 7)`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ty_list_word u 7 (128 + 32 * i) = ty_list_word st 7 (128 + 32 * i) /\
                 ty_list_word u 7 (128 + 32 * i + 8) = ty_list_word st 7 (128 + 32 * i + 8) /\
                 ty_list_reserved_slot u i = ty_list_reserved_slot st i`
      STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ty_list_reserved_slot;
       ARITH_RULE `128 + 32 * i = 8 * (16 + 4 * i) /\
                   128 + 32 * i + 8 = 8 * (16 + 4 * i + 1) /\
                   128 + 32 * i + 16 = 8 * (16 + 4 * i + 2)`] THEN
      ASM_SIMP_TAC[ARITH_RULE `j < 16 ==> ~(16 + 4 * i = j) /\ ~(16 + 4 * i + 1 = j) /\ ~(16 + 4 * i + 2 = j)`];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_capacity_words u` ASSUME_TAC THENL
   [UNDISCH_TAC `ty_list_capacity_words st` THEN REWRITE_TAC[ty_list_capacity_words] THEN
    MAP_EVERY (fun k -> MP_TAC(SPEC k (ASSUME
       `!k. k < 8 ==> ty_list_word u 7 (8 * k) = ty_list_word st 7 (8 * k)`))) [`4`; `5`; `7`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[ARITH_RULE `0 < 12 /\ 1 < 12 /\ 7 < 12`] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ty_list_reservation_plan; ARITH_RULE `0 < 12 /\ 1 < 12 /\ 7 < 12 /\ 2 < 3 /\ 0 + 8 = 8`]);;
