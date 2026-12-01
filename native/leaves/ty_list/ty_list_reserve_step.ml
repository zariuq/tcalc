(* A successful insertion extends the represented log by one reservation. *)

needs "native/leaves/ty_list/ty_list_reserve.ml";;

let ty_list_selected_entry = new_definition
 `ty_list_selected_entry st =
    ((ty_list_word st 7 72,ty_list_word st 7 80),val(ty_list_word st 7 96))`;;

let TY_LIST_RESERVED_STATE_CONFIG = prove
 (`!st old n. ty_list_commit_geometry st /\ ty_list_capacity_words st /\ ty_list_reserve_fits st old n
    ==> let u = ty_list_reserved_state st old n in
        ty_list_commit_geometry u /\ ty_list_capacity_words u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `n:num`] TY_LIST_RESERVED_STATE_FRAME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ty_list_commit_geometry st` THEN
    REWRITE_TAC[ty_list_commit_geometry; ty_list_frame_apart; ty_list_regions_apart] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < 12 /\ 1 < 12 /\ 2 < 12 /\ 7 < 12`;
      ARITH_RULE `r < 3 \/ r = 7 ==> r < 12`; ARITH_RULE `r < 3 ==> r < 12`];
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_capacity_words] o
      check (fun th -> concl th = `ty_list_capacity_words st`)) THEN
    MAP_EVERY (fun j -> MP_TAC(SPECL [`st:tisa_state`; `old:num`; `n:num`; j]
                                  TY_LIST_RESERVED_STATE_OLD_WORK)) [`4`; `5`; `7`] THEN
    ASM_REWRITE_TAC[ARITH_RULE `4 < 16 + 4 * n /\ 5 < 16 + 4 * n /\ 7 < 16 + 4 * n`;
                    ty_list_capacity_words] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < 12 /\ 1 < 12 /\ 7 < 12`] THEN MESON_TAC[]]);;

let TY_LIST_LOG_SLOT_VIEW = prove
 (`!(log:(A#num)list) bound slots slots'.
      (!i. i < bound ==> slots' i = slots i) /\ ty_log_ok log bound slots
      ==> ty_log_ok log bound slots'`,
  REWRITE_TAC[ty_log_ok; GSYM ALL_EL] THEN MESON_TAC[]);;

let TY_LIST_RESERVED_STATE_PLAN = prove
 (`!st old log.
     ty_list_reservation_plan st old log /\ ty_list_reserve_fits st old (LENGTH log) /\
     SND(ty_list_selected_entry st) < val(tisa_len st 1) DIV 8 /\
     ty_log_slot log old (\i. val(ty_list_word st 1 (8 * i))) (SND(ty_list_selected_entry st)) = 0
     ==> ty_list_reservation_plan (ty_list_reserved_state st old (LENGTH log)) old
           (APPEND log [ty_list_selected_entry st])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `n = LENGTH (log:((int64#int64)#num)list)` THEN
  ABBREV_TAC `u = ty_list_reserved_state st old n` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_reservation_plan] o
    check (fun th -> concl th = `ty_list_reservation_plan st old log`)) THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `n:num`] TY_LIST_RESERVED_STATE_FRAME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `n:num`] TY_LIST_RESERVED_STATE_CONFIG) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty_list_word u 2 0 = ty_list_word st 2 0 /\
                (!i. i < val(tisa_len st 1) DIV 8
                     ==> ty_list_word u 1 (8 * i) = ty_list_word st 1 (8 * i))`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "u" THEN MATCH_MP_TAC TY_LIST_RESERVED_STATE_TABLE THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ty_list_commit_geometry; ARITH_RULE `2 < 3 /\ 0 + 8 = 8`];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "u" THEN
      MATCH_MP_TAC TY_LIST_RESERVED_STATE_TABLE THEN ASM_REWRITE_TAC[ARITH_RULE `1 < 3`] THEN
      REWRITE_TAC[ARITH_RULE `8 * i + 8 = 8 * (i + 1)`] THEN
      ASM_SIMP_TAC[GSYM LE_RDIV_EQ; ARITH_EQ; ARITH_RULE `i < m ==> i + 1 <= m`]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_log_rep u old (APPEND log [ty_list_selected_entry st])` ASSUME_TAC THENL
   [MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] TY_LIST_RESERVED_STATE_LOG) THEN
    ASM_REWRITE_TAC[ty_list_selected_entry]; ALL_TAC] THEN
  SUBGOAL_THEN `ty_log_ok (APPEND log [ty_list_selected_entry st]) (val(tisa_len st 1) DIV 8)
                         (\i. val(ty_list_word u 1 (8 * i)))` ASSUME_TAC THENL
   [MATCH_MP_TAC (ISPECL [`APPEND log [ty_list_selected_entry st]`;
                          `val(tisa_len st 1) DIV 8`;
                          `\i. val(ty_list_word st 1 (8 * i))`;
                          `\i. val(ty_list_word u 1 (8 * i))`] TY_LIST_LOG_SLOT_VIEW) THEN
    BETA_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`log:((int64#int64)#num)list`; `old:num`;
                    `\i. val(ty_list_word st 1 (8 * i))`; `val(tisa_len st 1) DIV 8`;
                    `FST(ty_list_selected_entry st)`; `SND(ty_list_selected_entry st)`]
                  TY_LOG_RESERVE) THEN ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_reserve_fits] o
    check (fun th -> concl th = `ty_list_reserve_fits st old n`)) THEN
  ASM_SIMP_TAC[ty_list_reservation_plan; LENGTH_APPEND; LENGTH;
               ARITH_RULE `0 < 12 /\ 1 < 12 /\ 7 < 12`] THEN ASM_ARITH_TAC);;

let TY_LIST_RESERVATION_SAME_VIEW = prove
 (`!st u old log. tregs u 0 = tregs st 0 /\ tmem u = tmem st
      ==> (ty_list_reservation_plan u old log <=> ty_list_reservation_plan st old log) /\
          (ty_list_reserve_fits u old (LENGTH log) <=> ty_list_reserve_fits st old (LENGTH log)) /\
          ty_list_selected_entry u = ty_list_selected_entry st /\
          (!r i. ty_list_word u r i = ty_list_word st r i) /\ tisa_len u 1 = tisa_len st 1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TISA_SAME_VIEW) THEN
  ASM_SIMP_TAC[ty_list_reservation_plan; ty_list_reserve_fits; ty_list_capacity_words;
    ty_list_log_rep; ty_list_reserved_slot; ty_list_word; ty_list_commit_geometry;
    ty_list_frame_apart; ty_list_regions_apart; ty_list_selected_entry]);;

(* The input interval, Y count and append flag stay fixed during planning. *)
let ty_list_plan_header = new_definition
 `ty_list_plan_header st u <=>
    !j. j < 3 \/ j = 14 ==> ty_list_word u 7 (8 * j) = ty_list_word st 7 (8 * j)`;;

let TY_LIST_PLAN_HEADER_TRANS = prove
 (`!st v u. ty_list_plan_header st v /\ ty_list_plan_header v u ==> ty_list_plan_header st u`,
  REWRITE_TAC[ty_list_plan_header] THEN MESON_TAC[]);;

let TY_LIST_PLAN_HEADER_VIEW = prove
 (`!st v u. tregs u 0 = tregs v 0 /\ tmem u = tmem v
      ==> (ty_list_plan_header st u <=> ty_list_plan_header st v)`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP TISA_SAME_VIEW) THEN
  ASM_SIMP_TAC[ty_list_plan_header; ty_list_word]);;

let TY_LIST_PLAN_HEADER_SETREG = prove
 (`!st u r w. ~(r = 0)
      ==> (ty_list_plan_header st (tisa_setreg r w u) <=> ty_list_plan_header st u)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC TY_LIST_PLAN_HEADER_VIEW THEN
  ASM_SIMP_TAC[TISA_TREGS_SETREG; TISA_TMEM_SETREG; EQ_SYM_EQ]);;

let TY_LIST_PLAN_HEADER_RESERVED = prove
 (`!st old n. ty_list_commit_geometry st /\ ty_list_reserve_fits st old n
      ==> ty_list_plan_header st (ty_list_reserved_state st old n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ty_list_plan_header] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `256 <= val(tisa_len st 7)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_commit_geometry]; ALL_TAC] THEN
  SUBGOAL_THEN `8 * j + 8 <= val(tisa_len st 7) /\ ~(j = 6) /\ ~(j = 8) /\
                 ~(j = 16 + 4 * n) /\ ~(j = 16 + 4 * n + 1) /\ ~(j = 16 + 4 * n + 2)`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[TY_LIST_RESERVED_STATE_WORK]]);;

let TY_LIST_RESERVE_WP = prove
 (`!st old log.
     ty_list_reservation_plan st old log /\
     SND(ty_list_selected_entry st) < val(tisa_len st 1) DIV 8 /\
     ty_log_slot log old (\i. val(ty_list_word st 1 (8 * i))) (SND(ty_list_selected_entry st)) = 0
     ==> tisa_wp ty_list_plan_insertion
           (\u. ty_list_reserve_fits st old (LENGTH log) /\ tregs u 7 = word 0 /\
                ty_list_word u 7 64 = word(old + LENGTH log) /\
                ty_list_reservation_plan u old (APPEND log [ty_list_selected_entry st]) /\
                ty_list_plan_header st u)
           (\k u. k = 2 /\ ~ty_list_reserve_fits st old (LENGTH log)) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `n = LENGTH (log:((int64#int64)#num)list)` THEN
  REWRITE_TAC[tisa_wp; TY_LIST_RESERVE_BLOCKS; TISA_RWP_THEN] THEN REWRITE_TAC[GSYM tisa_wp] THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. ty_list_reserve_fits st old n /\
                    tregs u 0 = tregs st 0 /\ tmem u = tmem st /\
                    tregs u 8 = word n /\ tregs u 9 = word(old + n)` THEN
  EXISTS_TAC `\k:num u:tisa_state. k = 2 /\ ~ty_list_reserve_fits st old n` THEN
  BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC (SPECL [`st:tisa_state`; `old:num`; `n:num`] TY_LIST_RESERVE_CHECKS_WP) THEN
    ASM_MESON_TAC[TY_LIST_RESERVATION_PLAN_READY; ty_list_reservation_plan]] THEN
  X_GEN_TAC `v:tisa_state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `v:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
          TY_LIST_RESERVATION_SAME_VIEW) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty_list_commit_ready v old n /\ ty_list_commit_geometry v`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[TY_LIST_RESERVATION_PLAN_READY; ty_list_commit_ready]; ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_reservation_plan (ty_list_reserved_state v old n) old
                         (APPEND log [ty_list_selected_entry st])` ASSUME_TAC THENL
   [MP_TAC(SPECL [`v:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] TY_LIST_RESERVED_STATE_PLAN) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_plan_header st (ty_list_reserved_state v old n)` ASSUME_TAC THENL
   [MATCH_MP_TAC TY_LIST_PLAN_HEADER_TRANS THEN EXISTS_TAC `v:tisa_state` THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`st:tisa_state`; `st:tisa_state`; `v:tisa_state`] TY_LIST_PLAN_HEADER_VIEW) THEN
      ASM_REWRITE_TAC[ty_list_plan_header];
      ASM_SIMP_TAC[TY_LIST_PLAN_HEADER_RESERVED]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`v:tisa_state`; `old:num`; `n:num`] TY_LIST_RESERVED_STATE_FRAME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`v:tisa_state`; `old:num`; `n:num`] TY_LIST_RESERVED_STATE_INSERTED) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. tregs u 0 = tregs v 0 /\ tregs u 7 = word 0 /\
                      tmem u = tmem(ty_list_reserved_state v old n)` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:tisa_state` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`ty_list_reserved_state v old n`;
                  `u:tisa_state`; `old:num`; `APPEND log [ty_list_selected_entry st]`]
           TY_LIST_RESERVATION_SAME_VIEW) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`st:tisa_state`; `ty_list_reserved_state v old n`; `u:tisa_state`]
                 TY_LIST_PLAN_HEADER_VIEW) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC (SPECL [`v:tisa_state`; `old:num`; `n:num`] TY_LIST_RESERVE_WRITES_WP) THEN
    ASM_REWRITE_TAC[]]);;
