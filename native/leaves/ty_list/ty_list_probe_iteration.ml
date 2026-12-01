(* One search iteration either picks a row, advances, or stops before publication. *)

needs "native/leaves/ty_list/ty_list_search_keys.ml";;
needs "native/hol/tisa_wp_early.ml";;

let ty_list_request = new_definition
 `ty_list_request st = (ty_list_word st 7 72,ty_list_word st 7 80)`;;

let ty_list_row_key = new_definition
 `ty_list_row_key st old (log:((int64#int64)#num)list) i =
    if i < old then (ty_list_word st 0 (16 * i),ty_list_word st 0 (16 * i + 8))
    else FST(EL (i - old) log)`;;

let TY_LIST_REQUEST_VIEW = prove
 (`!st u. tregs u 0 = tregs st 0 /\ tmem u = tmem st
      ==> ty_list_request u = ty_list_request st`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP TISA_SAME_VIEW) THEN
  ASM_SIMP_TAC[ty_list_request; ty_list_word]);;

let TY_LIST_KEYS_REQUEST = prove
 (`!st u. ty_list_search_keys st u ==> ty_list_request u = ty_list_request st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_search_keys; ty_list_request] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `9` th) THEN MP_TAC(SPEC `10` th)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let TY_LIST_PLAN_COUNT_BOUND = prove
 (`!st old log. ty_list_reservation_plan st old log ==> old + LENGTH log < 2 EXP 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_reservation_plan] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`val(tisa_len st 0)`; `16`] DIV_LE) THEN
  MP_TAC(ISPEC `tisa_len st 0` VAL_BOUND_64) THEN ASM_ARITH_TAC);;

let TY_LIST_REUSE_ROW_RESULT = prove
 (`!st u old log r off.
      ty_list_reservation_plan st old log /\ ty_list_reuse_row st r off u /\
      tregs st 7 = word 1
      ==> ty_list_reservation_plan u old log /\ ty_list_plan_header st u /\ tregs u 6 = tregs st 6 /\
          ty_list_request u = ty_list_request st /\
          (tregs u 7 = word 1 \/
           (tregs u 7 = word 0 /\ ty_list_word u 7 64 = tregs st 8 /\
            (ty_list_word st r off,ty_list_word st r (off + 8)) = ty_list_request st /\
            (!j. j + 8 <= val(tisa_len st 0) ==> ty_list_word u 0 j = ty_list_word st 0 j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty_list_reservation_plan u old (log:((int64#int64)#num)list) /\
                 ty_list_plan_header st u` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`st:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`;
                         `r:num`; `off:num`] TY_LIST_REUSE_ROW_PLAN) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_reuse_row; LET_DEF; LET_END_DEF] o
    check (fun th -> concl th = `ty_list_reuse_row st r off u`)) THEN
  ASM_SIMP_TAC[ARITH_RULE `6 < 7`] THEN
  ASM_CASES_TAC `ty_list_word st r off = ty_list_word st 7 72 /\
                 ty_list_word st r (off + 8) = ty_list_word st 7 80` THEN
  ASM_REWRITE_TAC[WORD_REDUCE_CONV `(word 0:int64) = word 1`] THENL
   [ALL_TAC;
    MATCH_MP_TAC TY_LIST_REQUEST_VIEW THEN ASM_SIMP_TAC[ARITH_RULE `0 < 7`]] THEN
  SUBGOAL_THEN `ty_list_commit_geometry st /\ 256 <= val(tisa_len st 7)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_reservation_plan; ty_list_commit_geometry]; ALL_TAC] THEN
  ABBREV_TAC `v = ty_list_scratch_put st 8 (tregs st 8)` THEN
  MP_TAC(SPECL [`st:tisa_state`; `8`; `tregs st 8`] TY_LIST_SCRATCH_PUT_VIEW) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ty_list_word v 7 64 = tregs st 8 /\ ty_list_word v 7 72 = ty_list_word st 7 72 /\
                ty_list_word v 7 80 = ty_list_word st 7 80` STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ARITH_RULE `64 = 8 * 8`; ARITH_RULE `72 = 8 * 9`; ARITH_RULE `80 = 8 * 10`] THEN
    ASM_SIMP_TAC[ARITH_RULE `256 <= l ==> 8 * 8 + 8 <= l /\ 8 * 9 + 8 <= l /\ 8 * 10 + 8 <= l`;
                 ARITH_RULE `9 = 8 <=> F`; ARITH_RULE `10 = 8 <=> F`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`v:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
         TY_LIST_RESERVATION_SAME_VIEW) THEN ASM_SIMP_TAC[ARITH_RULE `0 < 7`] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[ty_list_request; ARITH_RULE `0 < 3`]);;

let TY_LIST_OCCUPIED_RESULT = prove
 (`!st old log.
      ty_list_reservation_plan st old log /\ ~(tregs st 8 = word 0) /\ tregs st 7 = word 1
      ==> ?u. tisa_exec ty_list_check_occupied st = TCont u /\ ty_list_reservation_plan u old log /\
              ty_list_plan_header st u /\ tregs u 6 = tregs st 6 /\ ty_list_request u = ty_list_request st /\
              (tregs u 7 = word 1 \/
               (tregs u 7 = word 0 /\ val(ty_list_word u 7 64) < old + LENGTH log /\
                ty_list_row_key u old log (val(ty_list_word u 7 64)) = ty_list_request st))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] TY_LIST_OCCUPIED_RUN) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:tisa_state` (X_CHOOSE_THEN `u:tisa_state` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `u:tisa_state` THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `i = val(tregs st 8) - 1` THEN
  SUBGOAL_THEN `tregs v 6 = tregs st 6 /\ tregs v 7 = word 1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `6 < 8 /\ 7 < 8`]; ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_request v = ty_list_request st` ASSUME_TAC THENL
   [MATCH_MP_TAC TY_LIST_REQUEST_VIEW THEN ASM_SIMP_TAC[ARITH_RULE `0 < 8`]; ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_plan_header st v` ASSUME_TAC THENL
   [MP_TAC(SPECL [`st:tisa_state`; `st:tisa_state`; `v:tisa_state`] TY_LIST_PLAN_HEADER_VIEW) THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < 8`; ty_list_plan_header]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  ASM_CASES_TAC `i < old + LENGTH(log:((int64#int64)#num)list)` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `val(word i:int64) = i` ASSUME_TAC THENL
     [MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN
      MP_TAC(SPECL [`v:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] TY_LIST_PLAN_COUNT_BOUND) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `i < old` THEN ASM_REWRITE_TAC[] THENL
     [DISCH_TAC THEN
      MP_TAC(SPECL [`v:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`;
                     `0`; `16 * i`] TY_LIST_REUSE_ROW_RESULT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP TY_LIST_PLAN_HEADER_TRANS
        (CONJ (ASSUME `ty_list_plan_header st v`) (CONJUNCT1(CONJUNCT2 th)))) THEN STRIP_ASSUME_TAC th) THEN
      ASM_REWRITE_TAC[ty_list_row_key; WORD_REDUCE_CONV `(word 0:int64) = word 1`] THEN
      SUBGOAL_THEN `16 * (old + LENGTH(log:((int64#int64)#num)list)) <= val(tisa_len v 0)` ASSUME_TAC THENL
       [MP_TAC(REWRITE_RULE[ty_list_reservation_plan; LE_RDIV_EQ; ARITH_EQ]
          (ASSUME `ty_list_reservation_plan v old (log:((int64#int64)#num)list)`)) THEN ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `ty_list_word u 0 (16 * i) = ty_list_word v 0 (16 * i) /\
                    ty_list_word u 0 (16 * i + 8) = ty_list_word v 0 (16 * i + 8)` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC (ASSUME `!j. j + 8 <= val(tisa_len v 0)
                                                ==> ty_list_word u 0 j = ty_list_word v 0 j`) THEN ASM_ARITH_TAC;
        ASM_REWRITE_TAC[]];
      DISCH_TAC THEN
      MP_TAC(SPECL [`v:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`;
                     `7`; `128 + 32 * (i - old)`] TY_LIST_REUSE_ROW_RESULT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP TY_LIST_PLAN_HEADER_TRANS
        (CONJ (ASSUME `ty_list_plan_header st v`) (CONJUNCT1(CONJUNCT2 th)))) THEN STRIP_ASSUME_TAC th) THEN
      ASM_REWRITE_TAC[ty_list_row_key; WORD_REDUCE_CONV `(word 0:int64) = word 1`] THEN
      SUBGOAL_THEN `i - old < LENGTH(log:((int64#int64)#num)list)` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `ty_list_log_rep v old (log:((int64#int64)#num)list)` MP_TAC THENL
       [ASM_MESON_TAC[ty_list_reservation_plan]; ALL_TAC] THEN
      REWRITE_TAC[ty_list_log_rep] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i - old:num` o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      UNDISCH_TAC `(ty_list_word v 7 (128 + 32 * (i - old)),ty_list_word v 7 ((128 + 32 * (i - old)) + 8)) =
                    ty_list_request st` THEN
      ASM_REWRITE_TAC[GSYM ADD_ASSOC; PAIR]];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let ty_list_search_pick = new_definition
 `ty_list_search_pick old log key u <=> tregs u 7 = word 0 /\
    ?next. (next = log \/ ?entry. next = APPEND log [entry]) /\
           ty_list_reservation_plan u old next /\ val(ty_list_word u 7 64) < old + LENGTH next /\
           ty_list_row_key u old next (val(ty_list_word u 7 64)) = key`;;

let ty_list_search_active = new_definition
 `ty_list_search_active old log n key u <=>
    ty_list_reservation_plan u old log /\ (val(tregs u 6) = n /\ ty_list_request u = key) /\ tregs u 7 = word 1`;;

let TY_LIST_PROBE_WP = prove
 (`!st old log n key. ty_list_search_active old log n key st /\ 0 < n /\ n = val(tisa_len st 1) DIV 8
      ==> tisa_wp ty_list_probe
           (\u. ty_list_plan_header st u /\
                (ty_list_search_pick old log key u \/ ty_list_search_active old log n key u))
           (\k u. k = 2) st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_search_active] THEN STRIP_TAC THEN
  REWRITE_TAC[tisa_wp; TY_LIST_PROBE_DECISION_BLOCKS; TISA_RWP_THEN] THEN REWRITE_TAC[GSYM tisa_wp] THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\v. ty_list_probe_resolved (tregs st) old log (ty_list_probe_slot st) v /\
                   tregs v 8 = ty_list_word v 7 104 /\
                   tregs v 10 = (if ty_list_word v 7 104 = word 0 then word 1 else word 0) /\
                   ty_list_request v = key /\ ty_list_plan_header st v` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `0 < val(tregs st 6) /\ val(tregs st 6) = val(tisa_len st 1) DIV 8`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    let inputs = [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] in
    MP_TAC(SPECL inputs TY_LIST_PROBE_PREPARE_WP) THEN
    MP_TAC(SPECL inputs TY_LIST_PROBE_PREPARE_KEYS_WP) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[tisa_wp; tisa_rwp; BETA_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    CONJ_TAC THEN ASM_MESON_TAC[TY_LIST_KEYS_REQUEST; TY_LIST_KEYS_PLAN_HEADER]] THEN
  X_GEN_TAC `v:tisa_state` THEN STRIP_TAC THEN
  ASM_CASES_TAC `ty_list_word v 7 104 = word 0` THENL
   [MATCH_MP_TAC TISA_WP_MONO THEN
    EXISTS_TAC `\u. ty_list_reserve_fits v old (LENGTH log) /\ tregs u 7 = word 0 /\
                    ty_list_word u 7 64 = word(old + LENGTH log) /\
                    ty_list_reservation_plan u old (APPEND log [ty_list_selected_entry v]) /\
                    ty_list_plan_header v u` THEN
    EXISTS_TAC `\k:num u:tisa_state. k = 2 /\
                   ~ty_list_reserve_fits v old (LENGTH(log:((int64#int64)#num)list))` THEN
    BETA_TAC THEN REWRITE_TAC[TAUT `p /\ q ==> p`] THEN CONJ_TAC THENL
     [X_GEN_TAC `u:tisa_state` THEN STRIP_TAC THEN CONJ_TAC THENL
       [ASM_MESON_TAC[TY_LIST_PLAN_HEADER_TRANS]; ALL_TAC] THEN
      DISJ1_TAC THEN REWRITE_TAC[ty_list_search_pick] THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `APPEND log [ty_list_selected_entry v]` THEN
      ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `val(word(old + LENGTH(log:((int64#int64)#num)list)):int64) = old + LENGTH log`
        ASSUME_TAC THENL
       [MP_TAC(SPECL [`u:tisa_state`; `old:num`; `APPEND log [ty_list_selected_entry v]`]
               TY_LIST_PLAN_COUNT_BOUND) THEN ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN DISCH_TAC THEN
        MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN ASM_ARITH_TAC;
        ASM_REWRITE_TAC[ty_list_row_key; ADD_SUB2; LT_REFL; SUB_REFL; EL_APPEND; EL; HD;
          ARITH_RULE `~(old + n < old) /\ old + n < old + n + 1`] THEN
        UNDISCH_TAC `ty_list_request v = key` THEN
        REWRITE_TAC[ty_list_request; ty_list_selected_entry; FST] THEN
        DISCH_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
      MATCH_MP_TAC (SPECL [`v:tisa_state`; `tregs st`; `old:num`; `log:((int64#int64)#num)list`;
        `ty_list_probe_slot st`] TY_LIST_PROBE_INSERT_WP) THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `ty_list_reservation_plan v old (log:((int64#int64)#num)list) /\
                  val(tregs v 6) = n /\ tregs v 7 = word 1 /\ ~(tregs v 8 = word 0)` STRIP_ASSUME_TAC THENL
     [MP_TAC(REWRITE_RULE[ty_list_probe_resolved]
      (ASSUME `ty_list_probe_resolved (tregs st) old log (ty_list_probe_slot st) v`)) THEN
      STRIP_TAC THEN ASM_SIMP_TAC[ARITH_RULE `6 < 8 /\ 7 < 8`] THEN
      UNDISCH_TAC `~(ty_list_word v 7 104 = word 0)` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[tisa_wp] THEN MP_TAC(SPEC `v:tisa_state` TY_LIST_PROBE_CHOICE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(MP
      (SPECL [`v:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] TY_LIST_OCCUPIED_RESULT)
      (CONJ (ASSUME `ty_list_reservation_plan v old (log:((int64#int64)#num)list)`)
        (CONJ (ASSUME `~(tregs v 8 = word 0)`) (ASSUME `tregs v 7 = word 1`)))) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:tisa_state` STRIP_ASSUME_TAC) THEN
    ASSUME_TAC(MATCH_MP TY_LIST_PLAN_HEADER_TRANS
      (CONJ (ASSUME `ty_list_plan_header st v`) (ASSUME `ty_list_plan_header v u`))) THEN
    ASM_REWRITE_TAC[TISA_RWP_CONT; ty_list_search_active; ty_list_search_pick;
      WORD_REDUCE_CONV `(word 0:int64) = word 1`] THEN
    EXISTS_TAC `log:((int64#int64)#num)list` THEN ASM_REWRITE_TAC[]]);;

let ty_list_probe_decls = new_definition
 `ty_list_probe_decls =
    [(1,0,1); (1,0,1); (0,0,1); (0,0,1); (0,0,1); (0,0,1); (0,0,1); (2,256,8)]`;;

let TY_LIST_PROBE_REGIONS = prove
 (`(!r. tisa_readable ty_list_probe_decls r <=> r < 2 \/ r = 7) /\
   (!r. tisa_rw ty_list_probe_decls r <=> r = 7)`,
  REWRITE_TAC[tisa_readable; tisa_rw; ty_list_probe_decls; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONJ_TAC THEN TY_LIST_REGION_CASES_TAC);;

let TY_LIST_PROBE_FRAME = prove
 (`!st. ty_list_commit_geometry st
      ==> tisa_frame_sep ty_list_probe_decls st /\
          tisa_keeps ty_list_probe_decls st (tisa_state_of(tisa_exec ty_list_probe st))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `tisa_frame_sep ty_list_probe_decls st` ASSUME_TAC THENL
   [REWRITE_TAC[tisa_frame_sep; TY_LIST_PROBE_REGIONS] THEN CONJ_TAC THENL
     [REWRITE_TAC[ty_list_probe_decls; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_MESON_TAC[ty_list_commit_geometry; ty_list_frame_apart;
                    ARITH_RULE `r < 2 ==> r < 3`]];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TISA_KEEPS_EXEC THEN
    ASM_SIMP_TAC[ty_list_probe; ty_list_lookup_log; ty_list_plan_insertion; ty_list_check_occupied;
      tisa_stmt_ok; tisa_instr_ok; TY_LIST_PROBE_REGIONS] THEN CONV_TAC NUM_REDUCE_CONV]);;

let TY_LIST_PROBE_CAPACITY = prove
 (`!st u. ty_list_commit_geometry st /\ tisa_exec ty_list_probe st = TCont u
      ==> tisa_len u 1 = tisa_len st 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `st:tisa_state` TY_LIST_PROBE_FRAME) THEN
  ASM_REWRITE_TAC[tisa_state_of] THEN STRIP_TAC THEN
  REWRITE_TAC[tisa_len] THEN
  MATCH_MP_TAC (SPECL [`ty_list_probe_decls`; `st:tisa_state`; `u:tisa_state`] TISA_FWORD_KEEP) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let TY_LIST_PROBE_ITERATION_WP = prove
 (`!st old log n key. ty_list_search_active old log n key st /\ 0 < n /\ n = val(tisa_len st 1) DIV 8
      ==> tisa_wp ty_list_probe
           (\u. ty_list_plan_header st u /\
                (ty_list_search_pick old log key u \/
                 (ty_list_search_active old log n key u /\ n = val(tisa_len u 1) DIV 8)))
           (\k u. k = 2) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `n:num`; `key:int64#int64`] TY_LIST_PROBE_WP) THEN
  ASM_REWRITE_TAC[tisa_wp; tisa_rwp; BETA_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `u:tisa_state` THEN DISCH_TAC THEN
    SUBGOAL_THEN `tisa_len u 1 = tisa_len st 1` ASSUME_TAC THENL
     [MATCH_MP_TAC TY_LIST_PROBE_CAPACITY THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[ty_list_search_active; ty_list_reservation_plan]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:tisa_state` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `ty_list_search_pick`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let TY_LIST_SEARCH_ACTIVE_SETINDEX = prove
 (`!st old log n key (i:int64).
      ty_list_search_active old log n key (tisa_setreg 5 i st) <=> ty_list_search_active old log n key st`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `tisa_setreg 5 (i:int64) st`; `old:num`; `log:((int64#int64)#num)list`]
         TY_LIST_RESERVATION_SAME_VIEW) THEN
  SIMP_TAC[ty_list_search_active; ty_list_request; TISA_TREGS_SETREG; TISA_TMEM_SETREG;
    ARITH_RULE `~(0 = 5) /\ ~(6 = 5) /\ ~(7 = 5)`] THEN MESON_TAC[]);;

let TY_LIST_SEARCH_ITERATE_WP = prove
 (`!st old log n key. ty_list_search_active old log n key st /\ n = val(tisa_len st 1) DIV 8 /\ n <= 16777216
      ==> tisa_wp (TEarlyLoop 5 6 7 16777216 ty_list_probe)
           (\u. ty_list_plan_header st u /\
                (ty_list_search_pick old log key u \/ ty_list_search_active old log n key u))
           (\k u. k = 2) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `n = val(tisa_len st 1) DIV 8` THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `val(tregs st 6) = n` ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_search_active]; ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_plan_header st st` ASSUME_TAC THENL
   [REWRITE_TAC[ty_list_plan_header]; ALL_TAC] THEN
  MATCH_MP_TAC TISA_WP_EARLY_LOOP THEN
  EXISTS_TAC `\N (i:num) u. N = (n:num) /\ ty_list_search_active old log n key u /\
                    val(tisa_len u 1) DIV 8 = n /\ ty_list_plan_header st u` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ty_list_search_active old log n key (tisa_setreg 5 (word j) s0) /\
                  val(tisa_len (tisa_setreg 5 (word j) s0) 1) DIV 8 = n /\
                  ty_list_plan_header st (tisa_setreg 5 (word j) s0)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[TY_LIST_SEARCH_ACTIVE_SETINDEX; TISA_LEN_SETREG; TY_LIST_PLAN_HEADER_SETREG;
                   ARITH_RULE `~(0 = 5) /\ ~(5 = 0)`];
      ALL_TAC] THEN
    SUBGOAL_THEN `tregs (tisa_setreg 5 (word j) s0) 7 = word 1` ASSUME_TAC THENL
     [ACCEPT_TAC(CONJUNCT2(CONJUNCT2(REWRITE_RULE[ty_list_search_active]
        (ASSUME `ty_list_search_active old log n key (tisa_setreg 5 (word j) s0)`)))); ALL_TAC] THEN
    ASM_REWRITE_TAC[tisa_bool; VAL_WORD_1; LE_REFL; WORD_REDUCE_CONV `(word 1:int64) = word 0`] THEN
    MATCH_MP_TAC TISA_WP_MONO THEN
    EXISTS_TAC `\u. ty_list_plan_header (tisa_setreg 5 (word j) s0) u /\
                     (ty_list_search_pick old log key u \/
                      (ty_list_search_active old log n key u /\ n = val(tisa_len u 1) DIV 8))` THEN
    EXISTS_TAC `\k:num u:tisa_state. k = 2` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `u:tisa_state` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      ASSUME_TAC(MATCH_MP TY_LIST_PLAN_HEADER_TRANS
        (CONJ (ASSUME `ty_list_plan_header st (tisa_setreg 5 (word j) s0)`)
              (ASSUME `ty_list_plan_header (tisa_setreg 5 (word j) s0) u`))) THEN
      DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THENL
       [ASSUME_TAC(CONJUNCT1(REWRITE_RULE[ty_list_search_pick]
          (ASSUME `ty_list_search_pick old log key u`))) THEN
        ASM_REWRITE_TAC[tisa_bool; VAL_WORD_0; LE_0];
        ASSUME_TAC(CONJUNCT2(CONJUNCT2(REWRITE_RULE[ty_list_search_active]
          (ASSUME `ty_list_search_active old log n key u`)))) THEN
        ASM_REWRITE_TAC[tisa_bool; VAL_WORD_1; LE_REFL;
          WORD_REDUCE_CONV `(word 1:int64) = word 0`]];
      MATCH_MP_TAC (SPECL [`tisa_setreg 5 (word j) s0`; `old:num`; `log:((int64#int64)#num)list`;
                           `n:num`; `key:int64#int64`] TY_LIST_PROBE_ITERATION_WP) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[TY_LIST_SEARCH_ACTIVE_SETINDEX; TY_LIST_PLAN_HEADER_SETREG; ARITH_RULE `~(5 = 0)`]]);;

let TY_LIST_SEARCH_TAIL_WP = prove
 (`!st initial old log n key. ty_list_plan_header initial st /\
         (ty_list_search_pick old log key st \/ ty_list_search_active old log n key st)
      ==> tisa_wp (TIf 7 (TSeq (TInstr (TImm TyU64 11 (word 0))) (TReturn 2 11)) TSkip)
           (\u. ty_list_search_pick old log key u /\ ty_list_plan_header initial u) (\k u. k = 2) st`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
   [SUBGOAL_THEN `tregs st 7 = word 0` ASSUME_TAC THENL
     [ASM_MESON_TAC[ty_list_search_pick]; ALL_TAC] THEN
    ASM_REWRITE_TAC[TISA_WP_IF; tisa_bool; VAL_WORD_0; LE_0; TISA_WP_SKIP];
    SUBGOAL_THEN `tregs st 7 = word 1` ASSUME_TAC THENL
     [ASM_MESON_TAC[ty_list_search_active]; ALL_TAC] THEN
    ASM_REWRITE_TAC[TISA_WP_IF; tisa_bool; VAL_WORD_1; LE_REFL;
      WORD_REDUCE_CONV `(word 1:int64) = word 0`] THEN TISA_VCG_TAC]);;

let TY_LIST_SEARCH_WP = prove
 (`!st old log. ty_list_reservation_plan st old log
      ==> tisa_wp ty_list_search
           (\u. ty_list_search_pick old log (ty_list_request st) u /\ ty_list_plan_header st u)
           (\k u. k = 2) st`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `key = ty_list_request st` THEN
  REWRITE_TAC[tisa_wp; TY_LIST_SEARCH_BLOCKS; TISA_RWP_THEN] THEN REWRITE_TAC[GSYM tisa_wp] THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. ty_list_reservation_plan u old log /\
                   (!r. r < 6 ==> tregs u r = tregs st r) /\
                   tregs u 6 = word(val(tisa_len u 1) DIV 8) /\ tregs u 7 = word 1 /\
                   ty_list_word u 7 88 = ty_list_hash (ty_list_word st 7 72) (ty_list_word st 7 80) /\
                   ty_list_word u 7 72 = ty_list_word st 7 72 /\ ty_list_word u 7 80 = ty_list_word st 7 80 /\
                   ty_list_plan_header st u` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC (SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
                   TY_LIST_SEARCH_HEAD_WP) THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `s:tisa_state` THEN STRIP_TAC THEN
  ABBREV_TAC `n = val(tisa_len s 1) DIV 8` THEN
  SUBGOAL_THEN `n <= 16777216` ASSUME_TAC THENL
   [SUBGOAL_THEN `ty_list_capacity_words s` MP_TAC THENL
     [ASM_MESON_TAC[ty_list_reservation_plan]; REWRITE_TAC[ty_list_capacity_words] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word n:int64) = n` ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_search_active old log n key s` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ty_list_search_active; ty_list_request] THEN
    ACCEPT_TAC(REWRITE_RULE[ty_list_request] (ASSUME `ty_list_request st = key`));
    ALL_TAC] THEN
  REWRITE_TAC[TISA_WP_SEQ] THEN MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. ty_list_plan_header s u /\
                   (ty_list_search_pick old log key u \/ ty_list_search_active old log n key u)` THEN
  EXISTS_TAC `\k:num u:tisa_state. k = 2` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:tisa_state` THEN STRIP_TAC THEN MATCH_MP_TAC
      (SPECL [`u:tisa_state`; `st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `n:num`; `key:int64#int64`]
             TY_LIST_SEARCH_TAIL_WP) THEN ASM_MESON_TAC[TY_LIST_PLAN_HEADER_TRANS];
    MATCH_MP_TAC (SPECL [`s:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `n:num`; `key:int64#int64`]
                   TY_LIST_SEARCH_ITERATE_WP) THEN ASM_REWRITE_TAC[]]);;

let TY_LIST_LOG_ROW_KEY = prove
 (`!st old log i. ty_list_reservation_plan st old log /\ old <= i /\ i < old + LENGTH log
      ==> (ty_list_word st 7 (128 + 32 * (i - old)),
           ty_list_word st 7 ((128 + 32 * (i - old)) + 8)) = ty_list_row_key st old log i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i - old < LENGTH(log:((int64#int64)#num)list) /\ ~(i < old)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ASSUME `ty_list_reservation_plan st old (log:((int64#int64)#num)list)`) THEN
  REWRITE_TAC[ty_list_reservation_plan; ty_list_log_rep] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ty_list_row_key; GSYM ADD_ASSOC; PAIR]);;

let TY_LIST_REUSE_MISS = prove
 (`!st u r off. ty_list_reuse_row st r off u /\ tregs u 7 = word 1
      ==> ~((ty_list_word st r off,ty_list_word st r (off + 8)) = ty_list_request st)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_reuse_row; ty_list_request; PAIR_EQ; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[WORD_REDUCE_CONV `(word 0:int64) = word 1`]);;

let TY_LIST_OCCUPIED_MISS = prove
 (`!st u old log.
      ty_list_reservation_plan st old log /\ ~(tregs st 8 = word 0) /\
      tisa_exec ty_list_check_occupied st = TCont u /\ tregs u 7 = word 1 /\
      val(tregs st 8) - 1 < old + LENGTH log
      ==> ~(ty_list_row_key st old log (val(tregs st 8) - 1) = ty_list_request st)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] TY_LIST_OCCUPIED_RUN) THEN
  ASM_REWRITE_TAC[TISA_RESULT_INJ; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:tisa_state` (X_CHOOSE_THEN `w:tisa_state` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `w:tisa_state = u` SUBST_ALL_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `i = val(tregs st 8) - 1` THEN
  SUBGOAL_THEN `!r off. ty_list_word v r off = ty_list_word st r off` ASSUME_TAC THENL
   [MP_TAC(SPECL [`v:tisa_state`; `st:tisa_state`] TISA_SAME_VIEW) THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < 8`; ty_list_word] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `i < old` THENL
   [FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[ASSUME `i < old`] o check (is_cond o concl)) THEN
    MP_TAC(SPECL [`v:tisa_state`; `u:tisa_state`; `0`; `16 * i`] TY_LIST_REUSE_MISS) THEN
    ASM_REWRITE_TAC[ty_list_row_key; ty_list_request];
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[ASSUME `~(i < old)`] o check (is_cond o concl)) THEN
    SUBGOAL_THEN `(ty_list_word st 7 (128 + 32 * (i - old)),
                   ty_list_word st 7 ((128 + 32 * (i - old)) + 8)) = ty_list_row_key st old log i`
     ASSUME_TAC THENL
     [MATCH_MP_TAC TY_LIST_LOG_ROW_KEY THEN ASM_REWRITE_TAC[GSYM NOT_LT]; ALL_TAC] THEN
    MP_TAC(SPECL [`v:tisa_state`; `u:tisa_state`; `7`;
                               `128 + 32 * (i - old)`] TY_LIST_REUSE_MISS) THEN
    ASM_REWRITE_TAC[ty_list_request]]);;

let TY_LIST_PROBE_ENTRY_VALUE = prove
 (`!regs old log selected st. ty_list_probe_resolved regs old log selected st
      ==> val(ty_list_word st 7 104) =
          ty_log_slot log old (\i. val(ty_list_word st 1 (8 * i))) (val selected)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_probe_resolved] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN
  REWRITE_TAC[ty_log_slot] THEN BETA_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[VAL_BOUND_64] THEN
  MATCH_MP_TAC TY_LIST_SLOT_LOOKUP_BOUND THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < 2 EXP 64`] THEN
  MATCH_MP_TAC (SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
                 TY_LIST_PLAN_COUNT_BOUND) THEN ASM_REWRITE_TAC[]);;

(* A continuing probe certifies the occupied slot it passed. A reservation
   records the exact key and slot exposed by the empty probe. *)
let TY_LIST_PROBE_SLOT_EVIDENCE = prove
 (`!st u old log.
      ty_list_reservation_plan st old log /\ 0 < val(tregs st 6) /\
      val(tregs st 6) = val(tisa_len st 1) DIV 8 /\ tregs st 7 = word 1 /\
      tisa_exec ty_list_probe st = TCont u
      ==> ?v. tisa_exec ty_list_probe_prepare st = TCont v /\
              ty_list_search_keys st v /\
              ty_list_probe_resolved (tregs st) old log (ty_list_probe_slot st) v /\
              let row = ty_log_slot log old (\i. val(ty_list_word v 1 (8 * i)))
                                      (val(ty_list_probe_slot st)) in
              if row = 0 then
                tregs u 7 = word 0 /\ ~(ty_list_word st 7 112 = word 0) /\
                ty_list_reservation_plan u old
                  (APPEND log [(ty_list_request st,val(ty_list_probe_slot st))])
              else
                ty_list_reservation_plan u old log /\
                (tregs u 7 = word 1 /\ row - 1 < old + LENGTH log
                 ==> ~(ty_list_row_key v old log (row - 1) = ty_list_request st))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let args = [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] in
  MP_TAC(SPECL args TY_LIST_PROBE_PREPARE_WP) THEN
  MP_TAC(SPECL args TY_LIST_PROBE_PREPARE_KEYS_WP) THEN
  ASM_REWRITE_TAC[tisa_wp] THEN
  MP_TAC(ISPEC `tisa_exec ty_list_probe_prepare st` TISA_RESULT_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `v:tisa_state` ASSUME_TAC)
     (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `v:tisa_state` ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[TISA_RWP_CONT; TISA_RWP_STOP] THEN
  DISCH_THEN ASSUME_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  EXISTS_TAC `v:tisa_state` THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `ty_list_request v = ty_list_request st /\ tregs v 7 = word 1 /\
                ty_list_reservation_plan v old (log:((int64#int64)#num)list)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[TY_LIST_KEYS_REQUEST; ty_list_probe_resolved; ARITH_RULE `7 < 8`]; ALL_TAC] THEN
  SUBGOAL_THEN `val(ty_list_word v 7 104) =
          ty_log_slot (log:((int64#int64)#num)list) old (\i. val(ty_list_word v 1 (8 * i)))
                      (val(ty_list_probe_slot st))` (ASSUME_TAC o SYM) THENL
   [MATCH_MP_TAC (SPECL [`tregs st`; `old:num`; `log:((int64#int64)#num)list`;
                         `ty_list_probe_slot st`; `v:tisa_state`] TY_LIST_PROBE_ENTRY_VALUE) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASSUME_TAC(REWRITE_RULE[TY_LIST_PROBE_DECISION_BLOCKS; tisa_then;
    ASSUME `tisa_exec ty_list_probe_prepare st = TCont v`]
    (ASSUME `tisa_exec ty_list_probe st = TCont u`)) THEN
  ASM_CASES_TAC `ty_list_word v 7 104 = word 0` THEN ASM_REWRITE_TAC[VAL_EQ_0] THENL
   [MP_TAC(SPECL [`v:tisa_state`; `tregs st`; `old:num`; `log:((int64#int64)#num)list`;
                  `ty_list_probe_slot st`] TY_LIST_PROBE_INSERT_WP) THEN
    ASM_REWRITE_TAC[tisa_wp; TISA_RWP_CONT] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(ty_list_word st 7 112 = word 0)` ASSUME_TAC THENL
     [MP_TAC(SPEC `14` (REWRITE_RULE[ty_list_search_keys] (ASSUME `ty_list_search_keys st v`))) THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      MP_TAC(REWRITE_RULE[ty_list_reserve_fits]
        (ASSUME `ty_list_reserve_fits v old (LENGTH(log:((int64#int64)#num)list))`)) THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ty_list_selected_entry v = (ty_list_request st,val(ty_list_probe_slot st))`
      ASSUME_TAC THENL
     [REWRITE_TAC[ty_list_selected_entry; GSYM ty_list_request] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ty_list_probe_resolved];
      UNDISCH_TAC `ty_list_reservation_plan u old (APPEND log [ty_list_selected_entry v])` THEN
      ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `tisa_exec ty_list_check_occupied v = TCont u` ASSUME_TAC THENL
     [MP_TAC(SPEC `v:tisa_state` TY_LIST_PROBE_CHOICE) THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(tregs v 8 = word 0)` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`v:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
                  TY_LIST_OCCUPIED_PRESERVES_PLAN) THEN
    ASM_REWRITE_TAC[TISA_RESULT_INJ; UNWIND_THM1] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`v:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
                  TY_LIST_OCCUPIED_MISS) THEN ASM_REWRITE_TAC[]]);;
