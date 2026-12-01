(* A probe keeps the request, its hash and the planning header. *)

needs "native/leaves/ty_list/ty_list_search.ml";;

let ty_list_search_keys = new_definition
 `ty_list_search_keys st u <=>
    !j. j < 3 \/ j = 14 \/ (9 <= j /\ j <= 11)
         ==> ty_list_word u 7 (8 * j) = ty_list_word st 7 (8 * j)`;;

let TY_LIST_KEYS_PLAN_HEADER = prove
 (`!st u. ty_list_search_keys st u ==> ty_list_plan_header st u`,
  REWRITE_TAC[ty_list_search_keys; ty_list_plan_header] THEN MESON_TAC[]);;

let TY_LIST_SEARCH_KEYS_TRANS = prove
 (`!st v u. ty_list_search_keys st v /\ ty_list_search_keys v u ==> ty_list_search_keys st u`,
  REWRITE_TAC[ty_list_search_keys] THEN MESON_TAC[]);;

let TY_LIST_SEARCH_KEYS_VIEW = prove
 (`!st v u. tregs u 0 = tregs v 0 /\ tmem u = tmem v
      ==> (ty_list_search_keys st u <=> ty_list_search_keys st v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:tisa_state`; `v:tisa_state`] TISA_SAME_VIEW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[ty_list_search_keys; ty_list_word]);;

let TY_LIST_SEARCH_KEYS_SETREG = prove
 (`!st u j (w:int64). ~(j = 0)
      ==> (ty_list_search_keys st (tisa_setreg j w u) <=> ty_list_search_keys st u)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC TY_LIST_SEARCH_KEYS_VIEW THEN
  ASM_SIMP_TAC[TISA_TREGS_SETREG; TISA_TMEM_SETREG; EQ_SYM_EQ]);;

let TY_LIST_SCRATCH_KEYS = prove
 (`!st j (w:int64). ty_list_commit_geometry st /\ 8 * j + 8 <= val(tisa_len st 7) /\
                   3 <= j /\ ~(j = 14) /\ (j < 9 \/ 11 < j)
      ==> ty_list_search_keys st (ty_list_scratch_put st j w)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`st:tisa_state`; `j:num`; `w:int64`] TY_LIST_SCRATCH_PUT_VIEW) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN REWRITE_TAC[ty_list_search_keys] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `256 <= val(tisa_len st 7)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_commit_geometry]; ALL_TAC] THEN
  SUBGOAL_THEN `8 * k + 8 <= val(tisa_len st 7) /\ ~(k = j)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[]]);;

let TY_LIST_LOOKUP_STEP_KEYS_WP = prove
 (`!st old log i. ty_list_reservation_plan st old log /\ i < LENGTH log /\ tregs st 8 = word i
      ==> tisa_wp ty_list_lookup_step (ty_list_search_keys st) (\k u. F) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. (!r. r < 10 ==> tregs u r = tregs st r) /\
                    tmem u = (if ty_list_word st 7 96 = word(SND(EL i (log:((int64#int64)#num)list)))
                              then tmem(ty_list_scratch_put st 13 (word(SUC(old + i))))
                              else tmem st)` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC (SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `i:num`]
                   TY_LIST_LOOKUP_STEP_WP) THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `u:tisa_state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `tregs u 0 = tregs st 0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `0 < 10`]; ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_commit_geometry st /\ 256 <= val(tisa_len st 7)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_reservation_plan; ty_list_commit_geometry]; ALL_TAC] THEN
  ASM_CASES_TAC `ty_list_word st 7 96 = word(SND(EL i (log:((int64#int64)#num)list)))` THENL
   [ABBREV_TAC `w = ty_list_scratch_put st 13 (word(SUC(old + i)))` THEN
    SUBGOAL_THEN `ty_list_search_keys st w /\ tregs w 0 = tregs st 0` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN CONJ_TAC THENL
       [MATCH_MP_TAC TY_LIST_SCRATCH_KEYS THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        REWRITE_TAC[ty_list_scratch_put; TISA_TREGS_STORE]];
      SUBGOAL_THEN `tregs u 0 = tregs w 0 /\ tmem u = tmem w` MP_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun views -> ACCEPT_TAC(EQ_MP
        (SYM(MP (SPECL [`st:tisa_state`; `w:tisa_state`; `u:tisa_state`] TY_LIST_SEARCH_KEYS_VIEW) views))
        (ASSUME `ty_list_search_keys st w`)))];
    SUBGOAL_THEN `tregs u 0 = tregs st 0 /\ tmem u = tmem st` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun views -> REWRITE_TAC
     [MP (SPECL [`st:tisa_state`; `st:tisa_state`; `u:tisa_state`] TY_LIST_SEARCH_KEYS_VIEW) views;
      ty_list_search_keys])]);;

let TY_LIST_LOOKUP_KEYS_ADVANCE_WP = prove
 (`!st s old log selected initial i.
      ty_list_lookup_at st old log selected initial i s /\ ty_list_search_keys st s /\
      i < LENGTH log /\ tregs s 8 = word i
      ==> tisa_wp ty_list_lookup_step
            (\u. ty_list_lookup_at st old log selected initial (SUC i) u /\ ty_list_search_keys st u)
            (\k u. F) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `s:tisa_state`; `old:num`; `log:((int64#int64)#num)list`;
                `selected:int64`; `initial:num`; `i:num`] TY_LIST_LOOKUP_ADVANCE_WP) THEN
  MP_TAC(SPECL [`s:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `i:num`]
         TY_LIST_LOOKUP_STEP_KEYS_WP) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ty_list_lookup_at]; ALL_TAC] THEN
  ASM_REWRITE_TAC[tisa_wp; tisa_rwp] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[TY_LIST_SEARCH_KEYS_TRANS]);;

let TY_LIST_LOOKUP_LOOP_KEYS_WP = prove
 (`!st s old log selected initial.
      ty_list_lookup_at st old log selected initial 0 s /\ ty_list_search_keys st s
      ==> tisa_wp (TCountLoop 8 9 16777216 ty_list_lookup_step)
            (\u. ty_list_lookup_at st old log selected initial (LENGTH log) u /\ ty_list_search_keys st u)
            (\k u. F) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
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
  EXISTS_TAC `\N i u. N = (n:num) /\ ty_list_lookup_at st old log selected initial i u /\ ty_list_search_keys st u` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[GSYM ADD1; ETA_AX] THEN
    MATCH_MP_TAC TY_LIST_LOOKUP_KEYS_ADVANCE_WP THEN
    ASM_SIMP_TAC[TY_LIST_LOOKUP_AT_SETINDEX; TISA_TREGS_SETREG; TY_LIST_SEARCH_KEYS_SETREG;
      ARITH_RULE `~(8 = 0)`] THEN ASM_ARITH_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[TY_LIST_LOOKUP_AT_SETINDEX; TY_LIST_SEARCH_KEYS_SETREG; ARITH_RULE `~(8 = 0)`] THEN ASM_MESON_TAC[]]);;

let TY_LIST_LOOKUP_KEYS_WP = prove
 (`!st old log. ty_list_reservation_plan st old log
      ==> tisa_wp ty_list_lookup_log
           (\u. ty_list_reservation_plan u old log /\ ty_list_search_keys st u) (\k u. F) st`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[TY_LIST_LOOKUP_BLOCKS; TISA_WP_SEQ] THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. (!r. r < 9 ==> tregs u r = tregs st r) /\ tmem u = tmem st /\
                  tregs u 9 = word(LENGTH(log:((int64#int64)#num)list))` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC (SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
                   TY_LIST_LOOKUP_COUNT_WP) THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `s:tisa_state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `s:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
         TY_LIST_RESERVATION_SAME_VIEW) THEN ASM_SIMP_TAC[ARITH_RULE `0 < 9`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty_list_lookup_at st old log (ty_list_word st 7 96) (val(ty_list_word st 7 104)) 0 s /\
                ty_list_search_keys st s` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[ty_list_lookup_at; ty_list_lookup_prefix; WORD_VAL; ARITH_RULE `r < 8 ==> r < 9`];
      MP_TAC(SPECL [`st:tisa_state`; `st:tisa_state`; `s:tisa_state`] TY_LIST_SEARCH_KEYS_VIEW) THEN
      ASM_SIMP_TAC[ty_list_search_keys; ARITH_RULE `0 < 9`]];
    ALL_TAC] THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. ty_list_lookup_at st old log (ty_list_word st 7 96) (val(ty_list_word st 7 104)) (LENGTH log) u /\
                   ty_list_search_keys st u` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ty_list_lookup_at] THEN MESON_TAC[];
    MATCH_MP_TAC TY_LIST_LOOKUP_LOOP_KEYS_WP THEN ASM_REWRITE_TAC[]]);;

let TY_LIST_PROBE_HEAD_KEYS_WP = prove
 (`!st old log. ty_list_reservation_plan st old log /\ 0 < val(tregs st 6) /\
                val(tregs st 6) = val(tisa_len st 1) DIV 8
      ==> tisa_wp ty_list_probe_head
           (\u. ty_list_reservation_plan u old log /\ ty_list_search_keys st u) (\k u. F) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty_list_commit_geometry st /\ 256 <= val(tisa_len st 7)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_reservation_plan; ty_list_commit_geometry]; ALL_TAC] THEN
  ABBREV_TAC `p = ty_list_probe_slot st` THEN
  ABBREV_TAC `e = ty_list_word st 1 (8 * val(p:int64))` THEN
  ABBREV_TAC `a = ty_list_scratch_put st 12 (p:int64)` THEN
  ABBREV_TAC `b = ty_list_scratch_put a 13 (e:int64)` THEN
  SUBGOAL_THEN `ty_list_reservation_plan a old log /\ ty_list_reservation_plan b old log`
    STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN EXPAND_TAC "a" THEN
    ASM_SIMP_TAC[TY_LIST_SCRATCH_PUT_PLAN; ARITH_RULE `8 <= 12 /\ 12 < 16 /\ 8 <= 13 /\ 13 < 16`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`st:tisa_state`; `12`; `p:int64`] TY_LIST_SCRATCH_PUT_VIEW) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `tisa_len a 7 = tisa_len st 7 /\ tisa_base a 7 = tisa_base st 7`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `7 < 12`]; ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_search_keys st b /\ tregs b 0 = tregs st 0 /\
                tmem b = ty_list_probe_head_memory st` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TY_LIST_SEARCH_KEYS_TRANS THEN EXISTS_TAC `a:tisa_state` THEN CONJ_TAC THENL
       [EXPAND_TAC "a"; EXPAND_TAC "b"] THEN MATCH_MP_TAC TY_LIST_SCRATCH_KEYS THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      EXPAND_TAC "b" THEN REWRITE_TAC[ty_list_scratch_put; TISA_TREGS_STORE] THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "b" THEN REWRITE_TAC[ty_list_scratch_put; ty_list_probe_head_memory; LET_DEF; LET_END_DEF] THEN
      ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "a" THEN REWRITE_TAC[ty_list_scratch_put] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. (!r. r < 8 ==> tregs u r = tregs st r) /\
                        tregs u 8 = ty_list_word st 1 (8 * val(ty_list_probe_slot st)) /\
                        tmem u = ty_list_probe_head_memory st` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC TY_LIST_PROBE_HEAD_WP THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `u:tisa_state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `tregs u 0 = tregs b 0 /\ tmem u = tmem b` MP_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `0 < 8`]; ALL_TAC] THEN
  DISCH_THEN(fun views ->
    let plan = MP (SPECL [`b:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
                          TY_LIST_RESERVATION_SAME_VIEW) views in
    let keys = MP (SPECL [`st:tisa_state`; `b:tisa_state`; `u:tisa_state`] TY_LIST_SEARCH_KEYS_VIEW) views in
    ASM_REWRITE_TAC[CONJUNCT1 plan; keys]));;

let TY_LIST_PROBE_RESOLVE_KEYS_WP = prove
 (`!st old log. ty_list_reservation_plan st old log
      ==> tisa_wp ty_list_probe_resolve
           (\u. ty_list_reservation_plan u old log /\ ty_list_search_keys st u) (\k u. F) st`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ty_list_probe_resolve] THEN TISA_VCG_TAC THENL
   [MATCH_MP_TAC TISA_WP_MONO THEN
    EXISTS_TAC `\u. ty_list_reservation_plan u old log /\ ty_list_search_keys (tisa_setreg 10 (word 1) st) u` THEN
    EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TY_LIST_SEARCH_KEYS_TRANS THEN
      EXISTS_TAC `tisa_setreg 10 (word 1) st` THEN
      ASM_SIMP_TAC[TY_LIST_SEARCH_KEYS_SETREG; ty_list_search_keys; ARITH_RULE `~(10 = 0)`];
      MATCH_MP_TAC TY_LIST_LOOKUP_KEYS_WP THEN
      ASM_SIMP_TAC[TY_LIST_PROBE_SCRATCH_REGS; ARITH_RULE `8 <= 10`]];
    ASM_SIMP_TAC[TY_LIST_PROBE_SCRATCH_REGS; TY_LIST_SEARCH_KEYS_SETREG; ty_list_search_keys;
                 ARITH_RULE `8 <= 10 /\ ~(10 = 0)`]]);;

let TY_LIST_PROBE_TEST_KEYS_WP = prove
 (`!st. ty_list_commit_geometry st
      ==> tisa_wp ty_list_probe_test (ty_list_search_keys st) (\k u. F) st`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64 /\ 256 <= val(tisa_len st 7)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ty_list_commit_geometry]; ALL_TAC] THEN
  REWRITE_TAC[ty_list_probe_test] THEN TISA_VCG_TAC THEN
  ASM_SIMP_TAC[TY_LIST_SEARCH_KEYS_SETREG; ty_list_search_keys; ARITH_RULE `~(8 = 0) /\ ~(10 = 0)`]);;

let TY_LIST_PROBE_PREPARE_KEYS_WP = prove
 (`!st old log. ty_list_reservation_plan st old log /\ 0 < val(tregs st 6) /\
                val(tregs st 6) = val(tisa_len st 1) DIV 8
      ==> tisa_wp ty_list_probe_prepare (ty_list_search_keys st) (\k u. F) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ty_list_probe_prepare; TISA_WP_SEQ] THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. ty_list_reservation_plan u old log /\ ty_list_search_keys st u` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC TY_LIST_PROBE_HEAD_KEYS_WP THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `s:tisa_state` THEN STRIP_TAC THEN MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. ty_list_reservation_plan u old log /\ ty_list_search_keys s u` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC TY_LIST_PROBE_RESOLVE_KEYS_WP THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `u:tisa_state` THEN STRIP_TAC THEN MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `ty_list_search_keys u` THEN EXISTS_TAC `\k:num u:tisa_state. F` THEN
  BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[TY_LIST_SEARCH_KEYS_TRANS];
    MATCH_MP_TAC TY_LIST_PROBE_TEST_KEYS_WP THEN ASM_MESON_TAC[ty_list_reservation_plan]]);;
