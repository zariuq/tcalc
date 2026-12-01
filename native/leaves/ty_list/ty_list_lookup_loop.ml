(* The counted search implements the logical log lookup at the selected slot. *)

needs "native/leaves/ty_list/ty_list_lookup.ml";;

let ty_list_lookup_at = new_definition
 `ty_list_lookup_at st old log selected initial i u <=>
    ty_list_reservation_plan u old log /\
    tregs u 9 = word(LENGTH log) /\ ty_list_word u 7 96 = selected /\
    ty_list_word u 7 104 = word(ty_list_lookup_prefix log old (val selected) initial i) /\
    (!r. r < 8 ==> tregs u r = tregs st r)`;;

let TY_LIST_LOOKUP_AT_VIEW = prove
 (`!st s u old log selected initial i.
      (!r. r < 8 ==> tregs u r = tregs s r) /\ tregs u 9 = tregs s 9 /\ tmem u = tmem s
      ==> (ty_list_lookup_at st old log selected initial i u <=>
           ty_list_lookup_at st old log selected initial i s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
          TY_LIST_RESERVATION_SAME_VIEW) THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < 8`] THEN STRIP_TAC THEN ASM_SIMP_TAC[ty_list_lookup_at]);;

let TY_LIST_LOOKUP_AT_SETINDEX = prove
 (`!st s old log selected initial i (v:int64).
      ty_list_lookup_at st old log selected initial i (tisa_setreg 8 v s) <=>
      ty_list_lookup_at st old log selected initial i s`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC TY_LIST_LOOKUP_AT_VIEW THEN
  SIMP_TAC[TISA_TREGS_SETREG; TISA_TMEM_SETREG;
           ARITH_RULE `r < 8 ==> ~(r = 8) /\ ~(8 = r)`; ARITH_RULE `~(9 = 8)`]);;

let TY_LIST_LOOKUP_SLOT_VAL = prove
 (`!st old log i. ty_list_reservation_plan st old log /\ i < LENGTH log
       ==> val(word(SND(EL i log)):int64) = SND(EL i log)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_reservation_plan; ty_log_ok; GSYM ALL_EL] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `SND(EL i (log:((int64#int64)#num)list)) < val(tisa_len st 1) DIV 8`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN
  MP_TAC(SPECL [`val(tisa_len st 1)`; `8`] DIV_LE) THEN
  MP_TAC(ISPEC `tisa_len st 1` VAL_BOUND_64) THEN ASM_ARITH_TAC);;

let TY_LIST_LOOKUP_WRITE = prove
 (`!st old log (v:int64). ty_list_reservation_plan st old log
      ==> let u = ty_list_scratch_put st 13 v in
          ty_list_reservation_plan u old log /\ tregs u = tregs st /\
          ty_list_word u 7 96 = ty_list_word st 7 96 /\ ty_list_word u 7 104 = v`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `ty_list_commit_geometry st /\ 256 <= val(tisa_len st 7)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_reservation_plan; ty_list_commit_geometry]; ALL_TAC] THEN
  ASM_SIMP_TAC[TY_LIST_SCRATCH_PUT_PLAN; ARITH_RULE `8 <= 13 /\ 13 < 16`] THEN
  MP_TAC(SPECL [`st:tisa_state`; `13`; `v:int64`] TY_LIST_SCRATCH_PUT_VIEW) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ty_list_word (ty_list_scratch_put st 13 v) 7 (8 * 12) = ty_list_word st 7 (8 * 12) /\
                ty_list_word (ty_list_scratch_put st 13 v) 7 (8 * 13) = v` MP_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `256 <= l ==> 8 * 12 + 8 <= l /\ 8 * 13 + 8 <= l`;
                ARITH_RULE `~(12 = 13)`];
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ty_list_scratch_put; TISA_TREGS_STORE]]);;

let TY_LIST_LOOKUP_ADVANCE_WP = prove
 (`!st s old log selected initial i.
      ty_list_lookup_at st old log selected initial i s /\
      i < LENGTH log /\ tregs s 8 = word i
      ==> tisa_wp ty_list_lookup_step (ty_list_lookup_at st old log selected initial (SUC i))
            (\k u. F) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_lookup_at] o
    check (fun th -> fst(strip_comb(concl th)) = `ty_list_lookup_at`)) THEN
  SUBGOAL_THEN `(selected:int64) = word(SND(EL i (log:((int64#int64)#num)list))) <=>
                  val selected = SND(EL i log)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `i:num`] TY_LIST_LOOKUP_SLOT_VAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM VAL_EQ; th]);
    ALL_TAC] THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. (!r. r < 10 ==> tregs u r = tregs s r) /\
                    tmem u = (if ty_list_word s 7 96 = word(SND(EL i (log:((int64#int64)#num)list)))
                              then tmem(ty_list_scratch_put s 13 (word(SUC(old + i))))
                              else tmem s)` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC (SPECL [`s:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `i:num`]
                   TY_LIST_LOOKUP_STEP_WP) THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `u:tisa_state` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `val(selected:int64) = SND(EL i (log:((int64#int64)#num)list))` THENL
   [ABBREV_TAC `v = ty_list_scratch_put s 13 (word(SUC(old + i)))` THEN
    MP_TAC(SPECL [`s:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `word(SUC(old + i)):int64`]
            TY_LIST_LOOKUP_WRITE) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ty_list_lookup_at st old log selected initial (SUC i) v` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ty_list_lookup_at; ty_list_lookup_prefix]; ALL_TAC] THEN
    MP_TAC(SPECL [`st:tisa_state`; `v:tisa_state`; `u:tisa_state`; `old:num`;
                  `log:((int64#int64)#num)list`; `selected:int64`; `initial:num`; `SUC i`]
            TY_LIST_LOOKUP_AT_VIEW) THEN
    ASM_SIMP_TAC[ARITH_RULE `9 < 10 /\ (r < 8 ==> r < 10)`];
    SUBGOAL_THEN `ty_list_lookup_at st old log selected initial (SUC i) s` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ty_list_lookup_at; ty_list_lookup_prefix]; ALL_TAC] THEN
    MP_TAC(SPECL [`st:tisa_state`; `s:tisa_state`; `u:tisa_state`; `old:num`;
                  `log:((int64#int64)#num)list`; `selected:int64`; `initial:num`; `SUC i`]
            TY_LIST_LOOKUP_AT_VIEW) THEN
    ASM_SIMP_TAC[ARITH_RULE `9 < 10 /\ (r < 8 ==> r < 10)`]]);;

let TY_LIST_LOOKUP_LOOP_WP = prove
 (`!st s old log selected initial.
      ty_list_lookup_at st old log selected initial 0 s
      ==> tisa_wp (TCountLoop 8 9 16777216 ty_list_lookup_step)
            (ty_list_lookup_at st old log selected initial (LENGTH log)) (\k u. F) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `n = LENGTH (log:((int64#int64)#num)list)` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_lookup_at] o
    check (fun th -> fst(strip_comb(concl th)) = `ty_list_lookup_at`)) THEN
  SUBGOAL_THEN `n <= 16777216` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
           TY_LIST_RESERVATION_PLAN_READY) THEN ASM_REWRITE_TAC[ty_list_commit_ready] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(tregs s 9) = n /\ ~(16777216 < n)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC TISA_WP_COUNT_LOOP THEN
  EXISTS_TAC `\N i u. N = (n:num) /\ ty_list_lookup_at st old log selected initial i u` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[GSYM ADD1; ETA_AX] THEN
    MATCH_MP_TAC TY_LIST_LOOKUP_ADVANCE_WP THEN
    ASM_REWRITE_TAC[TY_LIST_LOOKUP_AT_SETINDEX; TISA_TREGS_SETREG] THEN ASM_ARITH_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[TY_LIST_LOOKUP_AT_SETINDEX] THEN ASM_MESON_TAC[]]);;

let TY_LIST_LOOKUP_LOG_WP = prove
 (`!st old log. ty_list_reservation_plan st old log
      ==> tisa_wp ty_list_lookup_log
           (\u. ty_list_reservation_plan u old log /\
                ty_list_word u 7 96 = ty_list_word st 7 96 /\
                ty_list_word u 7 104 =
                  word(ty_log_lookup log old (val(ty_list_word st 7 96)) (val(ty_list_word st 7 104))) /\
                (!r. r < 8 ==> tregs u r = tregs st r)) (\k u. F) st`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[TY_LIST_LOOKUP_BLOCKS; TISA_WP_SEQ] THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. (!r. r < 9 ==> tregs u r = tregs st r) /\ tmem u = tmem st /\
                  tregs u 9 = word(LENGTH (log:((int64#int64)#num)list))` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC (SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
                   TY_LIST_LOOKUP_COUNT_WP) THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `s:tisa_state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `s:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
          TY_LIST_RESERVATION_SAME_VIEW) THEN ASM_SIMP_TAC[ARITH_RULE `0 < 9`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty_list_lookup_at st old log (ty_list_word st 7 96) (val(ty_list_word st 7 104)) 0 s`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[ty_list_lookup_at; ty_list_lookup_prefix; WORD_VAL; ARITH_RULE `r < 8 ==> r < 9`];
    ALL_TAC] THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `ty_list_lookup_at st old log (ty_list_word st 7 96) (val(ty_list_word st 7 104)) (LENGTH log)` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ty_list_lookup_at; TY_LIST_LOOKUP_PREFIX_FULL] THEN MESON_TAC[];
    MATCH_MP_TAC TY_LIST_LOOKUP_LOOP_WP THEN ASM_REWRITE_TAC[]]);;

let TY_LIST_LOOKUP_OVERLAY_WP = prove
 (`!st old log. ty_list_reservation_plan st old log /\ ty_list_word st 7 104 = word 0 /\
                ty_list_word st 1 (8 * val(ty_list_word st 7 96)) = word 0
      ==> tisa_wp ty_list_lookup_log
           (\u. ty_list_reservation_plan u old log /\
                ty_list_word u 7 96 = ty_list_word st 7 96 /\
                ty_list_word u 7 104 =
                  word(ty_log_slot log old (\i. val(ty_list_word st 1 (8 * i))) (val(ty_list_word st 7 96))) /\
                (!r. r < 8 ==> tregs u r = tregs st r)) (\k u. F) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] TY_LIST_LOOKUP_LOG_WP) THEN
  ASM_REWRITE_TAC[ty_log_slot; VAL_WORD_0]);;
