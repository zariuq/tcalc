(* A bounded search certifies the first empty slot against the unchanged
   published rows and the existing reservation log. *)

needs "native/leaves/ty_list/ty_list_probe_iteration.ml";;

let TY_LIST_PROBE_PREPARE_FRAME = prove
 (`!st u. ty_list_commit_geometry st /\ tisa_exec ty_list_probe_prepare st = TCont u
      ==> tisa_keeps ty_list_probe_decls st u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `st:tisa_state` TY_LIST_PROBE_FRAME) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ty_list_probe_prepare`; `ty_list_probe_decls`; `st:tisa_state`] TISA_KEEPS_EXEC) THEN
  ASM_REWRITE_TAC[tisa_state_of] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[ty_list_probe_prepare; ty_list_probe_head; ty_list_probe_resolve;
    ty_list_probe_test; ty_list_lookup_log; tisa_stmt_ok; tisa_instr_ok; TY_LIST_PROBE_REGIONS] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let TY_LIST_PROBE_WORD_KEEP = prove
 (`!st u r off. ty_list_commit_geometry st /\ tisa_keeps ty_list_probe_decls st u /\
      r < 2 /\ off + 8 <= val(tisa_len st r)
      ==> ty_list_word u r off = ty_list_word st r off`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tisa_frame_sep ty_list_probe_decls st /\ tisa_readable ty_list_probe_decls r`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[TY_LIST_PROBE_FRAME; TY_LIST_PROBE_REGIONS]; ALL_TAC] THEN
  MP_TAC(SPECL [`ty_list_probe_decls`; `st:tisa_state`; `u:tisa_state`; `r:num`] TISA_KEEPS_REGIONS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ty_list_word; tisa_read] THEN AP_TERM_TAC THEN REWRITE_TAC[READ_BYTES_EQ] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o SPEC `word_add (word_add (tisa_base st r) (word off)) (word i):int64` o
    CONJUNCT2 o REWRITE_RULE[tisa_keeps] o
    check (fun th -> concl th = `tisa_keeps ty_list_probe_decls st u`)) THEN
  REWRITE_TAC[tisa_writable; TY_LIST_PROBE_REGIONS; UNWIND_THM2; TISA_WORD_ADD_OFFSETS] THEN
  MP_TAC(REWRITE_RULE[ty_list_commit_geometry]
     (ASSUME `ty_list_commit_geometry st`)) THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(tisa_base st r) + val(tisa_len st r) < 2 EXP 64 /\
                ty_list_frame_apart st r /\ ty_list_regions_apart st r 7` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `r < 2 ==> r < 3`]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add (tisa_base st r) (word(off + i)):int64) = val(tisa_base st r) + (off + i)`
    SUBST1_TAC THENL
   [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;
    RULE_ASSUM_TAC(REWRITE_RULE[ty_list_frame_apart; ty_list_regions_apart]) THEN ASM_ARITH_TAC]);;

let TY_LIST_PROBE_SLOT_KEEP = prove
 (`!st u (log:((int64#int64)#num)list) old p.
      ty_list_commit_geometry st /\ tisa_keeps ty_list_probe_decls st u /\
      p < val(tisa_len st 1) DIV 8
      ==> ty_log_slot log old (\i. val(ty_list_word u 1 (8 * i))) p =
          ty_log_slot log old (\i. val(ty_list_word st 1 (8 * i))) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ty_log_slot] THEN BETA_TAC THEN
  SUBGOAL_THEN `ty_list_word u 1 (8 * p) = ty_list_word st 1 (8 * p)` SUBST1_TAC THENL
   [MATCH_MP_TAC TY_LIST_PROBE_WORD_KEEP THEN ASM_REWRITE_TAC[ARITH_RULE `1 < 2`] THEN
    MP_TAC(ASSUME `p < val(tisa_len st 1) DIV 8`) THEN
    REWRITE_TAC[ARITH_RULE `p < n <=> p + 1 <= n`; LE_RDIV_EQ; ARITH_EQ] THEN ARITH_TAC;
    REFL_TAC]);;

let TY_LIST_PROBE_ROW_KEEP = prove
 (`!st u old log i.
      ty_list_commit_geometry st /\ tisa_keeps ty_list_probe_decls st u /\
      old <= val(tisa_len st 0) DIV 16
      ==> ty_list_row_key u old log i = ty_list_row_key st old log i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ty_list_row_key] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
  SUBGOAL_THEN `16 * old <= val(tisa_len st 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `old <= val(tisa_len st 0) DIV 16` THEN REWRITE_TAC[LE_RDIV_EQ; ARITH_EQ] THEN ARITH_TAC;
    CONJ_TAC THEN MATCH_MP_TAC TY_LIST_PROBE_WORD_KEEP THEN ASM_REWRITE_TAC[ARITH_RULE `0 < 2`] THEN
    ASM_ARITH_TAC]);;

let TY_LIST_OCCUPIED_ACTIVE_VIEW = prove
 (`!st u old log.
      ty_list_reservation_plan st old log /\ ~(tregs st 8 = word 0) /\
      tisa_exec ty_list_check_occupied st = TCont u /\ tregs u 7 = word 1
      ==> tregs u 0 = tregs st 0 /\ tmem u = tmem st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] TY_LIST_OCCUPIED_RUN) THEN
  ASM_REWRITE_TAC[TISA_RESULT_INJ; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:tisa_state` (X_CHOOSE_THEN `w:tisa_state` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `w:tisa_state = u` SUBST_ALL_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `tregs v 0 = tregs st 0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `0 < 8`]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o check (is_cond o concl)) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[ty_list_reuse_row; LET_DEF; LET_END_DEF] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[ARITH_RULE `0 < 7`] THEN
    FIRST_ASSUM(MP_TAC o check (fun th -> can (find_term is_cond) (concl th) &&
      can (find_term ((=) `tmem u`)) (concl th))) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `tregs u 7` && is_cond(rand(concl th)))) THEN
    ASM_REWRITE_TAC[WORD_REDUCE_CONV `(word 1:int64) = word 0`];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let ty_list_probe_index = new_definition
 `ty_list_probe_index (h:int64) n d =
    val(word_and (word_add h (word d)) (word_sub (word n) (word 1)))`;;

let ty_list_probe_miss = new_definition
 `ty_list_probe_miss st old log key p <=>
    let row = ty_log_slot log old (\i. val(ty_list_word st 1 (8 * i))) p in
    ~(row = 0) /\ (row - 1 < old + LENGTH log ==> ~(ty_list_row_key st old log (row - 1) = key))`;;

let ty_list_first_empty = new_definition
 `ty_list_first_empty st old log key h n d <=>
    d < n /\ ty_log_slot log old (\i. val(ty_list_word st 1 (8 * i))) (ty_list_probe_index h n d) = 0 /\
    (!e. e < d ==> ty_list_probe_miss st old log key (ty_list_probe_index h n e))`;;

let TY_LIST_PROBE_INDEX = prove
 (`!st s n d. ty_list_search_keys st s /\ val(tregs s 6) = n /\ tregs s 5 = word d
      ==> val(ty_list_probe_slot s) = ty_list_probe_index (ty_list_word st 7 88) n d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty_list_word s 7 88 = ty_list_word st 7 88` ASSUME_TAC THENL
   [MP_TAC(SPEC `11` (REWRITE_RULE[ty_list_search_keys] (ASSUME `ty_list_search_keys st s`))) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    let index_word = REWRITE_RULE[WORD_VAL]
          (AP_TERM `word:num->int64` (ASSUME `val(tregs s 6) = n`)) in
    ASM_REWRITE_TAC[ty_list_probe_slot; ty_list_probe_index; index_word]]);;

let ty_list_search_frame = new_definition
 `ty_list_search_frame st old log n key s <=>
    ty_list_search_active old log n key s /\ tisa_keeps ty_list_probe_decls st s /\
    ty_list_search_keys st s`;;

let TY_LIST_SEARCH_FRAME_SETINDEX = prove
 (`!st s old log n key w.
      ty_list_search_frame st old log n key (tisa_setreg 5 w s) <=>
      ty_list_search_frame st old log n key s`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[ty_list_search_frame; TY_LIST_SEARCH_ACTIVE_SETINDEX; TY_LIST_SEARCH_KEYS_SETREG;
    tisa_keeps; TISA_TREGS_SETREG; TISA_TMEM_SETREG; ARITH_RULE `~(0 = 5) /\ ~(5 = 0)`]);;

(* Read each probe against the tables at the start of the search. *)
let TY_LIST_PROBE_CERTIFICATE_WP = prove
 (`!st s old log n key j.
      ty_list_commit_geometry st /\ n = val(tisa_len st 1) DIV 8 /\ 0 < n /\
      ty_list_search_frame st old log n key s /\ tregs s 5 = word j
      ==> tisa_wp ty_list_probe
           (\u. let p = ty_list_probe_index (ty_list_word st 7 88) n j in
                (tregs u 7 = word 0 /\
                 (ty_list_reservation_plan u old log \/
                  ~(ty_list_word st 7 112 = word 0) /\ ty_log_slot log old (\i. val(ty_list_word st 1 (8 * i))) p = 0 /\
                  ty_list_reservation_plan u old (APPEND log [(key,p)]))) \/
                (ty_list_search_frame st old log n key u /\ ty_list_probe_miss st old log key p))
           (\k u. k = 2) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_search_frame] o
    check (fun th -> fst(strip_comb(concl th)) = `ty_list_search_frame`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_search_active] o
    check (fun th -> fst(strip_comb(concl th)) = `ty_list_search_active`)) THEN
  SUBGOAL_THEN `ty_list_commit_geometry s /\ tisa_frame_sep ty_list_probe_decls st` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_reservation_plan; TY_LIST_PROBE_FRAME]; ALL_TAC] THEN
  SUBGOAL_THEN `tisa_len s 0 = tisa_len st 0 /\ tisa_len s 1 = tisa_len st 1` STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun r -> MP_TAC(SPECL [`ty_list_probe_decls`; `st:tisa_state`; `s:tisa_state`; r]
                                    TISA_KEEPS_REGIONS)) [`0`; `1`] THEN
    ASM_REWRITE_TAC[TY_LIST_PROBE_REGIONS] THEN CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < val(tisa_len st 1) DIV 8` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `old <= val(tisa_len st 0) DIV 16` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[ty_list_reservation_plan]
           (ASSUME `ty_list_reservation_plan s old (log:((int64#int64)#num)list)`)) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `p = val(ty_list_probe_slot s)` THEN
  SUBGOAL_THEN `ty_list_probe_index (ty_list_word st 7 88) n j = p /\ p < val(tisa_len st 1) DIV 8`
    STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC TY_LIST_PROBE_INDEX THEN ASM_REWRITE_TAC[];
      MP_TAC(SPEC `s:tisa_state` TY_LIST_PROBE_SLOT_BOUND) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`s:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `n:num`; `key:int64#int64`]
               TY_LIST_PROBE_ITERATION_WP) THEN
  ASM_REWRITE_TAC[tisa_wp; tisa_rwp; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `u:tisa_state` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`s:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
               TY_LIST_PROBE_SLOT_EVIDENCE) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:tisa_state` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `tisa_keeps ty_list_probe_decls st v` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`ty_list_probe_decls`; `st:tisa_state`; `s:tisa_state`; `v:tisa_state`]
                        TISA_KEEPS_TRANS) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TY_LIST_PROBE_PREPARE_FRAME THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ty_log_slot (log:((int64#int64)#num)list) old (\i. val(ty_list_word v 1 (8 * i))) p =
                ty_log_slot log old (\i. val(ty_list_word st 1 (8 * i))) p` ASSUME_TAC THENL
   [MATCH_MP_TAC TY_LIST_PROBE_SLOT_KEEP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. ty_list_row_key v old (log:((int64#int64)#num)list) i = ty_list_row_key st old log i`
    ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC TY_LIST_PROBE_ROW_KEEP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `row = ty_log_slot (log:((int64#int64)#num)list) old (\i. val(ty_list_word st 1 (8 * i))) p` THEN
  let table = ASSUME
    `ty_log_slot (log:((int64#int64)#num)list) old (\i. val(ty_list_word v 1 (8 * i))) p = row` in
  let rows = ASSUME
    `!i. ty_list_row_key v old (log:((int64#int64)#num)list) i = ty_list_row_key st old log i` in
  ASM_CASES_TAC `row = 0` THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[table; ASSUME `row = 0`] o check (is_cond o concl)) THEN
    SUBGOAL_THEN `ty_list_word s 7 112 = ty_list_word st 7 112` ASSUME_TAC THENL
     [MP_TAC(SPEC `14` (REWRITE_RULE[ty_list_search_keys] (ASSUME `ty_list_search_keys st s`))) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `ty_list_word s 7 112 = ty_list_word st 7 112`]) THEN
      ASM_REWRITE_TAC[]];
    FIRST_ASSUM(CONJUNCTS_THEN ASSUME_TAC o REWRITE_RULE[table; rows; ASSUME `~(row = 0)`] o
      check (is_cond o concl))] THEN
  ASM_CASES_TAC `tregs u 7 = word 0` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ty_list_search_active old log n key u` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      let branches = CONJUNCT2(MP (SPEC `u:tisa_state` th)
                              (ASSUME `tisa_exec ty_list_probe s = TCont u`)) in
      let active = CONJUNCT1(REWRITE_RULE[ty_list_search_pick; ASSUME `~(tregs u 7 = word 0)`] branches) in
      REWRITE_TAC[ASSUME `n = val(tisa_len st 1) DIV 8`] THEN ACCEPT_TAC active);
    ALL_TAC] THEN
  ASSUME_TAC(REWRITE_RULE[ASSUME `n = val(tisa_len st 1) DIV 8`]
                (ASSUME `ty_list_search_active old log n key u`)) THEN
  ASSUME_TAC(CONJUNCT2(CONJUNCT2(REWRITE_RULE[ty_list_search_active]
                     (ASSUME `ty_list_search_active old log n key u`)))) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `tregs u 7 = word 1 /\ row - 1 < old + LENGTH(log:((int64#int64)#num)list)
      ==> ~(ty_list_row_key st old log (row - 1) = key)` THEN
    ASM_REWRITE_TAC[ty_list_probe_miss; LET_DEF; LET_END_DEF]] THEN
  MP_TAC(SPECL [`s:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] TY_LIST_PROBE_PREPARE_WP) THEN
  ASM_REWRITE_TAC[tisa_wp; TISA_RWP_CONT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(ty_list_word v 7 104) = row` ASSUME_TAC THENL
   [MP_TAC(SPECL [`tregs s`; `old:num`; `log:((int64#int64)#num)list`;
                  `ty_list_probe_slot s`; `v:tisa_state`] TY_LIST_PROBE_ENTRY_VALUE) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `tisa_exec ty_list_check_occupied v = TCont u /\ ~(tregs v 8 = word 0)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `~(ty_list_word v 7 104 = word 0)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `v:tisa_state` TY_LIST_PROBE_CHOICE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(REWRITE_RULE[TY_LIST_PROBE_DECISION_BLOCKS; tisa_then;
      ASSUME `tisa_exec ty_list_probe_prepare s = TCont v`]
      (ASSUME `tisa_exec ty_list_probe s = TCont u`)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `tregs u 0 = tregs v 0 /\ tmem u = tmem v` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`v:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
                        TY_LIST_OCCUPIED_ACTIVE_VIEW) THEN
    ASM_REWRITE_TAC[] THEN ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[ty_list_probe_resolved]
       (ASSUME `ty_list_probe_resolved (tregs s) old (log:((int64#int64)#num)list) (ty_list_probe_slot s) v`)));
    ALL_TAC] THEN
  REWRITE_TAC[ty_list_search_frame] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `tisa_keeps ty_list_probe_decls st v` THEN ASM_REWRITE_TAC[tisa_keeps];
    MP_TAC(SPECL [`s:tisa_state`; `v:tisa_state`; `u:tisa_state`] TY_LIST_SEARCH_KEYS_VIEW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_MESON_TAC[TY_LIST_SEARCH_KEYS_TRANS]]);;

let ty_list_search_done = new_definition
 `ty_list_search_done st old log n key u <=>
    tregs u 7 = word 0 /\
    (ty_list_reservation_plan u old log \/
     ?d. ty_list_first_empty st old log key (ty_list_word st 7 88) n d /\
         ty_list_reservation_plan u old
           (APPEND log [(key,ty_list_probe_index (ty_list_word st 7 88) n d)]))`;;

(* Use the real early-exit loop to extend the prefix of occupied nonmatches. *)
let TY_LIST_SEARCH_ITERATE_FIRST_EMPTY_WP = prove
 (`!st old log n key.
      ty_list_search_active old log n key st /\ n = val(tisa_len st 1) DIV 8 /\ n <= 16777216
      ==> tisa_wp (TEarlyLoop 5 6 7 16777216 ty_list_probe)
            (\u. (ty_list_search_done st old log n key u /\
                  (ty_list_word st 7 112 = word 0 ==> ty_list_reservation_plan u old log)) \/
                 tregs u 7 = word 1)
            (\k u. k = 2) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `n = val(tisa_len st 1) DIV 8` THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `val(tregs st 6) = n /\ ty_list_commit_geometry st` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_search_active; ty_list_reservation_plan]; ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_search_frame st old log n key st` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ty_list_search_frame; TISA_KEEPS_REFL; ty_list_search_keys]; ALL_TAC] THEN
  MATCH_MP_TAC TISA_WP_EARLY_LOOP THEN
  EXISTS_TAC `\N j s. N = (n:num) /\ ty_list_search_frame st old log n key s /\
     (!i. i < j ==> ty_list_probe_miss st old log key
                       (ty_list_probe_index (ty_list_word st 7 88) n i))` THEN
  ASM_REWRITE_TAC[LT] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC `s = tisa_setreg 5 (word j) s0` THEN
    SUBGOAL_THEN `ty_list_search_frame st old log n key s /\ tregs s 5 = word j` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN ASM_REWRITE_TAC[TY_LIST_SEARCH_FRAME_SETINDEX; TISA_TREGS_SETREG]; ALL_TAC] THEN
    SUBGOAL_THEN `tregs s 7 = word 1` ASSUME_TAC THENL
     [ASM_MESON_TAC[ty_list_search_frame; ty_list_search_active]; ALL_TAC] THEN
    ASM_REWRITE_TAC[tisa_bool; VAL_WORD_1; LE_REFL; WORD_REDUCE_CONV `(word 1:int64) = word 0`] THEN
    MATCH_MP_TAC TISA_WP_MONO THEN
    EXISTS_TAC `\u. let p = ty_list_probe_index (ty_list_word st 7 88) n j in
                (tregs u 7 = word 0 /\
                 (ty_list_reservation_plan u old log \/
                  ~(ty_list_word st 7 112 = word 0) /\ ty_log_slot log old (\i. val(ty_list_word st 1 (8 * i))) p = 0 /\
                  ty_list_reservation_plan u old (APPEND log [(key,p)]))) \/
                (ty_list_search_frame st old log n key u /\ ty_list_probe_miss st old log key p)` THEN
    EXISTS_TAC `\k:num u:tisa_state. k = 2` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `u:tisa_state` THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
      DISCH_THEN(DISJ_CASES_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THENL
       [SUBGOAL_THEN `ty_list_search_done st old log n key u` ASSUME_TAC THENL
         [ASM_REWRITE_TAC[ty_list_search_done] THEN
          ASM_CASES_TAC `ty_list_reservation_plan u old (log:((int64#int64)#num)list)` THEN
          ASM_REWRITE_TAC[] THEN EXISTS_TAC `j:num` THEN
          ASM_REWRITE_TAC[ty_list_first_empty] THEN ASM_MESON_TAC[];
          ASM_REWRITE_TAC[tisa_bool; VAL_WORD_0; LE_0; WORD_REDUCE_CONV `(word 0:int64) = word 1`] THEN
          DISCH_TAC THEN FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[ASSUME `ty_list_word st 7 112 = word 0`]
            o check (is_disj o concl))];
        SUBGOAL_THEN `tregs u 7 = word 1` ASSUME_TAC THENL
         [ASM_MESON_TAC[ty_list_search_frame; ty_list_search_active]; ALL_TAC] THEN
        ASM_REWRITE_TAC[tisa_bool; VAL_WORD_1; LE_REFL; WORD_REDUCE_CONV `(word 1:int64) = word 0`] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `i < j \/ i = j` STRIP_ASSUME_TAC THENL
         [ASM_ARITH_TAC; ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]]];
      MATCH_MP_TAC (SPECL [`st:tisa_state`; `s:tisa_state`; `old:num`; `log:((int64#int64)#num)list`;
                           `n:num`; `key:int64#int64`; `j:num`] TY_LIST_PROBE_CERTIFICATE_WP) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    REPEAT GEN_TAC THEN STRIP_TAC THEN DISJ2_TAC THEN
    ASM_REWRITE_TAC[TISA_TREGS_SETREG; ARITH_RULE `~(7 = 5) /\ ~(5 = 7)`] THEN
    ASM_MESON_TAC[ty_list_search_frame; ty_list_search_active]]);;

let TY_LIST_SEARCH_FIRST_EMPTY_RUN = prove
 (`!st u old log.
      ty_list_reservation_plan st old log /\ tisa_exec ty_list_search st = TCont u
      ==> ?s. tisa_exec ty_list_search_head st = TCont s /\
              tisa_keeps ty_list_probe_decls st s /\
              ty_list_word s 7 88 = ty_list_hash (ty_list_word st 7 72) (ty_list_word st 7 80) /\
              ty_list_search_done s old log (val(tisa_len s 1) DIV 8) (ty_list_request st) u /\
              (ty_list_word st 7 112 = word 0 ==> ty_list_reservation_plan u old log)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `tisa_exec ty_list_search_head st` TISA_RESULT_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `s:tisa_state` ASSUME_TAC)
    (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `s:tisa_state` ASSUME_TAC))) THENL
   [ALL_TAC;
    UNDISCH_TAC `tisa_exec ty_list_search st = TCont u` THEN
    ASM_REWRITE_TAC[TY_LIST_SEARCH_BLOCKS; tisa_then; TISA_RESULT_DISTINCT]] THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] TY_LIST_SEARCH_HEAD_WP) THEN
  ASM_REWRITE_TAC[tisa_wp; TISA_RWP_CONT] THEN STRIP_TAC THEN
  EXISTS_TAC `s:tisa_state` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `tisa_frame_sep ty_list_probe_decls st` ASSUME_TAC THENL
     [ASM_MESON_TAC[TY_LIST_PROBE_FRAME; ty_list_reservation_plan]; ALL_TAC] THEN
    MP_TAC(SPECL [`ty_list_search_head`; `ty_list_probe_decls`; `st:tisa_state`] TISA_KEEPS_EXEC) THEN
    ASM_REWRITE_TAC[tisa_state_of] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[ty_list_search_head; ty_list_search_hash; ty_list_search_fields;
      tisa_stmt_ok; tisa_instr_ok; TY_LIST_PROBE_REGIONS] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_word s 7 112 = ty_list_word st 7 112` ASSUME_TAC THENL
   [MP_TAC(SPEC `14` (REWRITE_RULE[ty_list_plan_header] (ASSUME `ty_list_plan_header st s`))) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `n = val(tisa_len s 1) DIV 8` THEN
  SUBGOAL_THEN `n <= 16777216` ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_reservation_plan; ty_list_capacity_words]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word n:int64) = n` ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_search_active old log n (ty_list_request st) s` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ty_list_search_active; ty_list_request]; ALL_TAC] THEN
  let search_run = REWRITE_RULE[ETA_AX] (ONCE_REWRITE_RULE[tisa_exec]
    (REWRITE_RULE[TY_LIST_SEARCH_BLOCKS; tisa_then;
      ASSUME `tisa_exec ty_list_search_head st = TCont s`]
      (ASSUME `tisa_exec ty_list_search st = TCont u`))) in
  MP_TAC(SPECL [`s:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `n:num`; `ty_list_request st`]
               TY_LIST_SEARCH_ITERATE_FIRST_EMPTY_WP) THEN
  ASM_REWRITE_TAC[tisa_wp] THEN
  MP_TAC(ISPEC `tisa_exec (TEarlyLoop 5 6 7 16777216 ty_list_probe) s` TISA_RESULT_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `v:tisa_state` ASSUME_TAC)
    (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `v:tisa_state` ASSUME_TAC))) THENL
   [ALL_TAC;
    MP_TAC search_run THEN ASM_REWRITE_TAC[tisa_then; TISA_RESULT_DISTINCT]] THEN
  let tail_run = REWRITE_RULE[tisa_then;
    ASSUME `tisa_exec (TEarlyLoop 5 6 7 16777216 ty_list_probe) s = TCont v`] search_run in
  ASM_REWRITE_TAC[TISA_RWP_CONT] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC) THENL
   [SUBGOAL_THEN `tregs v 7 = word 0` ASSUME_TAC THENL
     [ASM_MESON_TAC[ty_list_search_done];
      MP_TAC tail_run THEN ASM_REWRITE_TAC[tisa_exec; TISA_RESULT_INJ; tisa_bool; VAL_WORD_0; LE_0] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
    MP_TAC tail_run THEN ASM_REWRITE_TAC[tisa_exec; tisa_instr; tisa_then; TISA_FINISH_STOP; TISA_RESULT_DISTINCT;
                    tisa_bool; VAL_WORD_1; LE_REFL; WORD_REDUCE_CONV `(word 1:int64) = word 0`]]);;

(* The same vacancy admits a different key and rejects the existing key.
   Checking occupancy without comparing keys would admit both. *)
let TY_LIST_DUPLICATE_PROBE_CONTROL = prove
 (`!st key other.
      ty_list_word st 1 0 = word 0 /\ ty_list_word st 1 8 = word 0 /\ ~(key = other)
      ==> ty_list_first_empty st 0 [(key,0)] other (word 0) 2 1 /\
          ~ty_list_first_empty st 0 [(key,0)] key (word 0) 2 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ty_list_first_empty; ARITH_RULE `e < 1 <=> e = 0`; FORALL_UNWIND_THM2;
              ty_list_probe_index; ty_list_probe_miss; LET_DEF; LET_END_DEF] THEN
  CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[ty_log_slot; ty_log_lookup; SND] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[VAL_WORD_0; ty_list_row_key; LENGTH; EL; HD; FST] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[EL; HD; FST]);;
