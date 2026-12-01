(* Search begins with the key hash and the live slot-table capacity. *)

needs "native/leaves/ty_list/ty_list_occupied_access.ml";;

let ty_list_search_hash = new_definition
 `ty_list_search_hash =
    TSeq (TSeq (TInstr (TLoadFrame TyPtr 8 14)) (TInstr (TLoad TyU64 8 7 8 8 (&72:int))))
      (TSeq (TSeq (TInstr (TLoadFrame TyPtr 9 14)) (TInstr (TLoad TyU64 8 7 9 9 (&80:int))))
      (TSeq (TInstr (TBin BinXor TyU64 8 8 9))
      (TSeq (TInstr (TImm TyU64 9 (word 11400714819323198485)))
      (TSeq (TInstr (TBin BinMulLo TyU64 8 8 9))
      (TSeq (TInstr (TShift ShiftRightU TyU64 9 8 29))
      (TSeq (TInstr (TBin BinXor TyU64 8 8 9))
            (TSeq (TInstr (TLoadFrame TyPtr 9 14)) (TInstr (TStore 8 7 9 (&88:int) 8)))))))))`;;

let ty_list_search_fields = new_definition
 `ty_list_search_fields =
    TSeq (TSeq (TInstr (TLoadFrame TyPtr 6 14)) (TInstr (TLoad TyU64 8 7 6 6 (&40:int))))
         (TInstr (TImm TyBool 7 (word 1)))`;;

let ty_list_search_head = new_definition
 `ty_list_search_head = TSeq ty_list_search_hash ty_list_search_fields`;;

let ty_list_hash = new_definition
 `ty_list_hash (x:int64) y =
    let mixed = word_mul (word_xor x y) (word 11400714819323198485) in
    word_xor mixed (word_ushr mixed 29)`;;

let TY_LIST_SEARCH_BLOCKS = prove
 (`!st. tisa_exec ty_list_search st =
        tisa_then (tisa_exec ty_list_search_head st)
          (\u. tisa_exec
            (TSeq (TEarlyLoop 5 6 7 16777216 ty_list_probe)
              (TIf 7 (TSeq (TInstr (TImm TyU64 11 (word 0))) (TReturn 2 11)) TSkip)) u)`,
  REWRITE_TAC[ty_list_search; ty_list_search_head; ty_list_search_hash; ty_list_search_fields;
              tisa_exec; TY_LIST_SEQ_ASSOC]);;

let TY_LIST_SEARCH_HASH_WP = prove
 (`!st. ty_list_commit_geometry st
      ==> tisa_wp ty_list_search_hash
           (\u. (!r. r < 8 ==> tregs u r = tregs st r) /\
                tmem u = tmem(ty_list_scratch_put st 11
                  (ty_list_hash (ty_list_word st 7 72) (ty_list_word st 7 80)))) (\k u. F) st`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64 /\ 256 <= val(tisa_len st 7) /\
                ty_list_frame_apart st 7` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_commit_geometry]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ty_list_frame_apart]) THEN
  REWRITE_TAC[ty_list_search_hash] THEN LEAF_FOCUS_TAC
   (TISA_VCG_TAC THEN
    REWRITE_TAC[ty_list_scratch_put; ty_list_hash; ty_list_word; TISA_TMEM_STORE; LET_DEF; LET_END_DEF] THEN
    TISA_STATE_NORM_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `r < 8 ==> ~(r = 8) /\ ~(r = 9) /\ ~(8 = r) /\ ~(9 = r)`]));;

let TY_LIST_SEARCH_FIELDS_WP = prove
 (`!st. ty_list_commit_geometry st
      ==> tisa_wp ty_list_search_fields
           (\u. (!r. r < 6 ==> tregs u r = tregs st r) /\ tmem u = tmem st /\
                tregs u 6 = ty_list_word st 7 40 /\ tregs u 7 = word 1) (\k u. F) st`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64 /\ 256 <= val(tisa_len st 7)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ty_list_commit_geometry]; ALL_TAC] THEN
  REWRITE_TAC[ty_list_search_fields] THEN TISA_VCG_TAC THEN
  ASM_SIMP_TAC[ty_list_word; ARITH_RULE `r < 6 ==> ~(r = 6) /\ ~(r = 7) /\ ~(6 = r) /\ ~(7 = r)`]);;

let TY_LIST_SCRATCH_PLAN_HEADER = prove
 (`!st j w. ty_list_commit_geometry st /\ 8 * j + 8 <= val(tisa_len st 7) /\ 3 <= j /\ ~(j = 14)
      ==> ty_list_plan_header st (ty_list_scratch_put st j w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `j:num`; `w:int64`] TY_LIST_SCRATCH_PUT_VIEW) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN REWRITE_TAC[ty_list_plan_header] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `256 <= val(tisa_len st 7)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_commit_geometry]; ALL_TAC] THEN
  SUBGOAL_THEN `8 * k + 8 <= val(tisa_len st 7) /\ ~(k = j)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[]]);;

let TY_LIST_SEARCH_HEAD_WP = prove
 (`!st old log. ty_list_reservation_plan st old log
      ==> tisa_wp ty_list_search_head
           (\u. ty_list_reservation_plan u old log /\
                (!r. r < 6 ==> tregs u r = tregs st r) /\
                tregs u 6 = word(val(tisa_len u 1) DIV 8) /\ tregs u 7 = word 1 /\
                ty_list_word u 7 88 = ty_list_hash (ty_list_word st 7 72) (ty_list_word st 7 80) /\
                ty_list_word u 7 72 = ty_list_word st 7 72 /\ ty_list_word u 7 80 = ty_list_word st 7 80 /\
                ty_list_plan_header st u)
           (\k u. F) st`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `h = ty_list_hash (ty_list_word st 7 72) (ty_list_word st 7 80)` THEN
  ABBREV_TAC `v = ty_list_scratch_put st 11 (h:int64)` THEN
  SUBGOAL_THEN `ty_list_commit_geometry st /\ 256 <= val(tisa_len st 7)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ty_list_reservation_plan; ty_list_commit_geometry]; ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_reservation_plan v old (log:((int64#int64)#num)list)` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN ASM_SIMP_TAC[TY_LIST_SCRATCH_PUT_PLAN; ARITH_RULE `8 <= 11 /\ 11 < 16`]; ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_plan_header st v` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN MATCH_MP_TAC TY_LIST_SCRATCH_PLAN_HEADER THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`st:tisa_state`; `11`; `h:int64`] TY_LIST_SCRATCH_PUT_VIEW) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  REWRITE_TAC[ty_list_search_head; TISA_WP_SEQ] THEN MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. (!r. r < 8 ==> tregs u r = tregs st r) /\ tmem u = tmem v` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    EXPAND_TAC "v" THEN EXPAND_TAC "h" THEN ASM_SIMP_TAC[TY_LIST_SEARCH_HASH_WP]] THEN
  X_GEN_TAC `s:tisa_state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`v:tisa_state`; `s:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
         TY_LIST_RESERVATION_SAME_VIEW) THEN ASM_SIMP_TAC[ARITH_RULE `0 < 8`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty_list_plan_header st s` ASSUME_TAC THENL
   [MP_TAC(SPECL [`st:tisa_state`; `v:tisa_state`; `s:tisa_state`] TY_LIST_PLAN_HEADER_VIEW) THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < 8`]; ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_commit_geometry s /\ ty_list_capacity_words s` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_reservation_plan]; ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_word s 7 88 = h /\ ty_list_word s 7 72 = ty_list_word st 7 72 /\
                                        ty_list_word s 7 80 = ty_list_word st 7 80` STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ARITH_RULE `88 = 8 * 11`; ARITH_RULE `72 = 8 * 9`; ARITH_RULE `80 = 8 * 10`] THEN
    ASM_SIMP_TAC[ARITH_RULE `256 <= n ==> 8 * 11 + 8 <= n /\ 8 * 9 + 8 <= n /\ 8 * 10 + 8 <= n`;
                 ARITH_RULE `9 = 11 <=> F`; ARITH_RULE `10 = 11 <=> F`];
    ALL_TAC] THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. (!r. r < 6 ==> tregs u r = tregs s r) /\ tmem u = tmem s /\
                   tregs u 6 = ty_list_word s 7 40 /\ tregs u 7 = word 1` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[TY_LIST_SEARCH_FIELDS_WP]] THEN
  X_GEN_TAC `u:tisa_state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
         TY_LIST_RESERVATION_SAME_VIEW) THEN ASM_SIMP_TAC[ARITH_RULE `0 < 6`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty_list_plan_header st u` ASSUME_TAC THENL
   [MP_TAC(SPECL [`st:tisa_state`; `s:tisa_state`; `u:tisa_state`] TY_LIST_PLAN_HEADER_VIEW) THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < 6`]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_capacity_words] o
    check (fun th -> concl th = `ty_list_capacity_words s`)) THEN
  ASM_SIMP_TAC[ARITH_RULE `r < 6 ==> r < 8`] THEN
  UNDISCH_TAC `ty_list_word s 7 40 = word(val(tisa_len s 1) DIV 8)` THEN
  UNDISCH_TAC `ty_list_word s 7 88 = h` THEN
  UNDISCH_TAC `ty_list_word s 7 72 = ty_list_word st 7 72` THEN
  UNDISCH_TAC `ty_list_word s 7 80 = ty_list_word st 7 80` THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let TY_LIST_REUSE_ROW_PLAN = prove
 (`!st u old log r off. ty_list_reservation_plan st old log /\ ty_list_reuse_row st r off u
      ==> ty_list_reservation_plan u old log /\ ty_list_plan_header st u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_reuse_row; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ABBREV_TAC `v = if ty_list_word st r off = ty_list_word st 7 72 /\
                     ty_list_word st r (off + 8) = ty_list_word st 7 80
                  then ty_list_scratch_put st 8 (tregs st 8) else st` THEN
  SUBGOAL_THEN `ty_list_reservation_plan v old (log:((int64#int64)#num)list) /\
                ty_list_plan_header st v /\ tregs u 0 = tregs v 0 /\ tmem u = tmem v` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN COND_CASES_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC TY_LIST_SCRATCH_PUT_PLAN THEN ASM_REWRITE_TAC[ARITH_RULE `8 <= 8 /\ 8 < 16`];
        SUBGOAL_THEN `ty_list_commit_geometry st /\ 256 <= val(tisa_len st 7)` STRIP_ASSUME_TAC THENL
         [ASM_MESON_TAC[ty_list_reservation_plan; ty_list_commit_geometry]; ALL_TAC] THEN
        MATCH_MP_TAC TY_LIST_SCRATCH_PLAN_HEADER THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        ASM_SIMP_TAC[ty_list_scratch_put; TISA_TREGS_STORE; ARITH_RULE `0 < 7`];
        ASM_SIMP_TAC[ty_list_scratch_put; TISA_TREGS_STORE; ARITH_RULE `0 < 7`]];
      ASM_SIMP_TAC[ty_list_plan_header; ARITH_RULE `0 < 7`]];
    let shared = CONJ (ASSUME `tregs u 0 = tregs v 0`) (ASSUME `tmem u = tmem v`) in
    let view = MP (SPECL [`v:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
                   TY_LIST_RESERVATION_SAME_VIEW) shared in
    let header = MP (SPECL [`st:tisa_state`; `v:tisa_state`; `u:tisa_state`]
                    TY_LIST_PLAN_HEADER_VIEW) shared in
    ASM_REWRITE_TAC[CONJUNCT1 view; header]]);;

let TY_LIST_OCCUPIED_PRESERVES_PLAN = prove
 (`!st old log. ty_list_reservation_plan st old log /\ ~(tregs st 8 = word 0)
      ==> ?u. tisa_exec ty_list_check_occupied st = TCont u /\ ty_list_reservation_plan u old log`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] TY_LIST_OCCUPIED_RUN) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:tisa_state` (X_CHOOSE_THEN `u:tisa_state` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `u:tisa_state` THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `i = val(tregs st 8) - 1` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  ASM_CASES_TAC `i < old + LENGTH(log:((int64#int64)#num)list)` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `i < old` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_MESON_TAC[TY_LIST_REUSE_ROW_PLAN];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;
