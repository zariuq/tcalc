(* The probe resolves a selected slot before choosing whether to reserve it. *)

needs "native/leaves/ty_list/ty_list_lookup_loop.ml";;

let TY_LIST_PROBE_HEAD_PLAN_WP = prove
 (`!st old log. ty_list_reservation_plan st old log /\ 0 < val(tregs st 6) /\
                 val(tregs st 6) = val(tisa_len st 1) DIV 8
      ==> tisa_wp ty_list_probe_head
           (\u. ty_list_reservation_plan u old log /\
                (!r. r < 8 ==> tregs u r = tregs st r) /\
                ty_list_word u 7 96 = ty_list_probe_slot st /\
                val(ty_list_word u 7 96) < val(tisa_len u 1) DIV 8 /\
                ty_list_word u 7 104 = ty_list_word u 1 (8 * val(ty_list_word u 7 96)) /\
                tregs u 8 = ty_list_word u 7 104) (\k u. F) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty_list_commit_geometry st /\ 256 <= val(tisa_len st 7)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_reservation_plan; ty_list_commit_geometry]; ALL_TAC] THEN
  ABBREV_TAC `p = ty_list_probe_slot st` THEN
  ABBREV_TAC `e = ty_list_word st 1 (8 * val(p:int64))` THEN
  SUBGOAL_THEN `val(p:int64) < val(tisa_len st 1) DIV 8 /\ 8 * val p + 8 <= val(tisa_len st 1)`
    STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `st:tisa_state` TY_LIST_PROBE_SLOT_BOUND) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `8 * x + 8 = 8 * (x + 1)`] THEN
    SIMP_TAC[GSYM LE_RDIV_EQ; ARITH_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `a = ty_list_scratch_put st 12 (p:int64)` THEN
  ABBREV_TAC `b = ty_list_scratch_put a 13 (e:int64)` THEN
  SUBGOAL_THEN `ty_list_reservation_plan a old log /\ ty_list_reservation_plan b old log`
    STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN EXPAND_TAC "a" THEN
    ASM_SIMP_TAC[TY_LIST_SCRATCH_PUT_PLAN; ARITH_RULE `8 <= 12 /\ 12 < 16 /\ 8 <= 13 /\ 13 < 16`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`st:tisa_state`; `12`; `p:int64`] TY_LIST_SCRATCH_PUT_VIEW) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`a:tisa_state`; `13`; `e:int64`] TY_LIST_SCRATCH_PUT_VIEW) THEN
  ASM_SIMP_TAC[LET_DEF; LET_END_DEF; ARITH_RULE `7 < 12`] THEN ANTS_TAC THENL
   [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ty_list_word b 7 (8 * 12) = p /\ ty_list_word b 7 (8 * 13) = e /\
                ty_list_word b 1 (8 * val(p:int64)) = e /\ val(tisa_len b 1) = val(tisa_len st 1)`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `256 <= l ==> 8 * 12 + 8 <= l /\ 8 * 13 + 8 <= l`;
                 ARITH_RULE `~(12 = 13) /\ 1 < 3 /\ 1 < 12 /\ 7 < 12`];
    ALL_TAC] THEN
  SUBGOAL_THEN `tmem b = ty_list_probe_head_memory st` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN REWRITE_TAC[ty_list_scratch_put; ty_list_probe_head_memory; LET_DEF; LET_END_DEF] THEN
    ASM_SIMP_TAC[ARITH_RULE `7 < 12`] THEN
    EXPAND_TAC "a" THEN REWRITE_TAC[ty_list_scratch_put] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. (!r. r < 8 ==> tregs u r = tregs st r) /\
                        tregs u 8 = ty_list_word st 1 (8 * val(ty_list_probe_slot st)) /\
                        tmem u = ty_list_probe_head_memory st` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC TY_LIST_PROBE_HEAD_WP THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `u:tisa_state` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
          TY_LIST_RESERVATION_SAME_VIEW) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `0 < 8`] THEN ASM_MESON_TAC[]; STRIP_TAC] THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN ASM_SIMP_TAC[]);;

let ty_list_lookup_decls = new_definition
 `ty_list_lookup_decls =
    [(0,0,1); (0,0,1); (0,0,1); (0,0,1); (0,0,1); (0,0,1); (0,0,1); (2,256,8)]`;;

let TY_LIST_LOOKUP_REGION = prove
 (`(!r. tisa_readable ty_list_lookup_decls r <=> r = 7) /\
   (!r. tisa_rw ty_list_lookup_decls r <=> r = 7)`,
  REWRITE_TAC[tisa_readable; tisa_rw; ty_list_lookup_decls; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONJ_TAC THEN TY_LIST_REGION_CASES_TAC);;

let TY_LIST_LOOKUP_FRAME_SEP = prove
 (`!st. ty_list_commit_geometry st ==> tisa_frame_sep ty_list_lookup_decls st`,
  GEN_TAC THEN REWRITE_TAC[ty_list_commit_geometry; tisa_frame_sep; TY_LIST_LOOKUP_REGION;
                           ty_list_frame_apart] THEN
  SUBGOAL_THEN `LENGTH ty_list_lookup_decls <= 9` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ty_list_lookup_decls; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    MESON_TAC[ARITH_RULE `7 = 7`]]);;

let TY_LIST_LOOKUP_KEEPS = prove
 (`!st. ty_list_commit_geometry st
      ==> tisa_keeps ty_list_lookup_decls st (tisa_state_of(tisa_exec ty_list_lookup_log st))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TISA_KEEPS_EXEC THEN
  ASM_SIMP_TAC[TY_LIST_LOOKUP_FRAME_SEP; ty_list_lookup_log; tisa_stmt_ok; tisa_instr_ok;
                TY_LIST_LOOKUP_REGION] THEN CONV_TAC NUM_REDUCE_CONV);;

let TY_LIST_LOOKUP_PUBLISHED_VIEW = prove
 (`!st u. ty_list_commit_geometry st /\ tisa_exec ty_list_lookup_log st = TCont u
      ==> (!r. r < 3 ==> tisa_len u r = tisa_len st r) /\
          (!r off. r < 3 /\ off + 8 <= val(tisa_len st r)
                   ==> ty_list_word u r off = ty_list_word st r off)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tisa_keeps ty_list_lookup_decls st u /\ tisa_frame_sep ty_list_lookup_decls st`
    STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `st:tisa_state` TY_LIST_LOOKUP_KEEPS) THEN
    ASM_SIMP_TAC[tisa_state_of; TY_LIST_LOOKUP_FRAME_SEP]; ALL_TAC] THEN
  SUBGOAL_THEN `!r. r < 3 ==> tisa_base u r = tisa_base st r /\ tisa_len u r = tisa_len st r`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[tisa_base; tisa_len] THEN
    MATCH_MP_TAC (SPECL [`ty_list_lookup_decls`; `st:tisa_state`; `u:tisa_state`] TISA_FWORD_KEEP) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[]] THEN
  X_GEN_TAC `r:num` THEN X_GEN_TAC `off:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ty_list_word; tisa_read] THEN AP_TERM_TAC THEN REWRITE_TAC[READ_BYTES_EQ] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o SPEC `word_add (word_add (tisa_base st r) (word off)) (word i):int64` o
    CONJUNCT2 o REWRITE_RULE[tisa_keeps] o
    check (fun th -> concl th = `tisa_keeps ty_list_lookup_decls st u`)) THEN
  REWRITE_TAC[tisa_writable; TY_LIST_LOOKUP_REGION; UNWIND_THM2; TISA_WORD_ADD_OFFSETS] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_commit_geometry] o
    check (fun th -> concl th = `ty_list_commit_geometry st`)) THEN
  SUBGOAL_THEN `val(tisa_base st r) + val(tisa_len st r) < 2 EXP 64 /\
                ty_list_frame_apart st r /\ ty_list_regions_apart st r 7` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add (tisa_base st r) (word(off + i)):int64) = val(tisa_base st r) + (off + i)`
    SUBST1_TAC THENL
   [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;
    RULE_ASSUM_TAC(REWRITE_RULE[ty_list_frame_apart; ty_list_regions_apart]) THEN ASM_ARITH_TAC]);;

let ty_list_probe_resolve = new_definition
 `ty_list_probe_resolve =
    TSeq (TInstr (TCmp CondEq TyU64 10 8 (OpImm (word 0))))
         (TIf 10 ty_list_lookup_log TSkip)`;;

let ty_list_probe_test = new_definition
 `ty_list_probe_test =
    TSeq (TInstr (TLoadFrame TyPtr 8 14))
      (TSeq (TInstr (TLoad TyU64 8 7 8 8 (&104:int)))
            (TInstr (TCmp CondEq TyU64 10 8 (OpImm (word 0)))))`;;

let TY_LIST_PROBE_TAIL_BLOCKS = prove
 (`!st. tisa_exec ty_list_probe_tail st =
        tisa_then (tisa_exec ty_list_probe_resolve st)
          (\u. tisa_then (tisa_exec ty_list_probe_test u)
             (\v. tisa_exec (TIf 10 ty_list_plan_insertion ty_list_check_occupied) v))`,
  REWRITE_TAC[ty_list_probe_tail; ty_list_probe_resolve; ty_list_probe_test;
              tisa_exec; TY_LIST_SEQ_ASSOC]);;

let ty_list_probe_resolved = new_definition
 `ty_list_probe_resolved regs old log selected u <=>
    ty_list_reservation_plan u old log /\
    (!r. r < 8 ==> tregs u r = regs r) /\ ty_list_word u 7 96 = selected /\
    val selected < val(tisa_len u 1) DIV 8 /\
    ty_list_word u 7 104 =
      word(ty_log_slot log old (\i. val(ty_list_word u 1 (8 * i))) (val selected))`;;

let TY_LIST_PROBE_SCRATCH_REGS = prove
 (`!st old log r (w:int64). 8 <= r
      ==> (ty_list_reservation_plan (tisa_setreg r w st) old log <=>
             ty_list_reservation_plan st old log) /\
          (!q off. ty_list_word (tisa_setreg r w st) q off = ty_list_word st q off) /\
          tisa_len (tisa_setreg r w st) 1 = tisa_len st 1 /\
          (!i. i < 8 ==> tregs (tisa_setreg r w st) i = tregs st i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `tisa_setreg r (w:int64) st`; `old:num`;
                `log:((int64#int64)#num)list`] TY_LIST_RESERVATION_SAME_VIEW) THEN
  ASM_SIMP_TAC[TISA_TREGS_SETREG; TISA_TMEM_SETREG;
               ARITH_RULE `8 <= r ==> ~(0 = r)`; ARITH_RULE `i < 8 /\ 8 <= r ==> ~(i = r)`] THEN MESON_TAC[]);;

let TY_LIST_PROBE_RESOLVED_SETREG = prove
 (`!regs old log selected st r (w:int64). 8 <= r
      ==> (ty_list_probe_resolved regs old log selected (tisa_setreg r w st) <=>
           ty_list_probe_resolved regs old log selected st)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `r:num`; `w:int64`]
          TY_LIST_PROBE_SCRATCH_REGS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[ty_list_probe_resolved]);;

let TY_LIST_LOOKUP_RESOLVED_WP = prove
 (`!st regs old log selected.
      ty_list_reservation_plan st old log /\
      (!r. r < 8 ==> tregs st r = regs r) /\ ty_list_word st 7 96 = selected /\
      val selected < val(tisa_len st 1) DIV 8 /\ ty_list_word st 7 104 = word 0 /\
      ty_list_word st 1 (8 * val selected) = word 0
      ==> tisa_wp ty_list_lookup_log (ty_list_probe_resolved regs old log selected) (\k u. F) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] TY_LIST_LOOKUP_OVERLAY_WP) THEN
  ASM_REWRITE_TAC[tisa_wp] THEN
  MP_TAC(ISPEC `tisa_exec ty_list_lookup_log st` TISA_RESULT_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `u:tisa_state` ASSUME_TAC)
    (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state` ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[TISA_RWP_CONT; TISA_RWP_STOP] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `u:tisa_state`] TY_LIST_LOOKUP_PUBLISHED_VIEW) THEN
  ASM_SIMP_TAC[ty_list_reservation_plan] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[ty_list_reservation_plan]; STRIP_TAC] THEN
  SUBGOAL_THEN `8 * val(selected:int64) + 8 <= val(tisa_len st 1)` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `8 * x + 8 = 8 * (x + 1)`] THEN
    ASM_SIMP_TAC[GSYM LE_RDIV_EQ; ARITH_EQ; ARITH_RULE `i < n ==> i + 1 <= n`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ty_list_probe_resolved; ty_log_slot; VAL_WORD_0; ARITH_RULE `1 < 3`]);;

let TY_LIST_PROBE_RESOLVE_WP = prove
 (`!st regs old log selected.
      ty_list_reservation_plan st old log /\
      (!r. r < 8 ==> tregs st r = regs r) /\ ty_list_word st 7 96 = selected /\
      val selected < val(tisa_len st 1) DIV 8 /\
      ty_list_word st 7 104 = ty_list_word st 1 (8 * val selected) /\
      tregs st 8 = ty_list_word st 7 104
      ==> tisa_wp ty_list_probe_resolve (ty_list_probe_resolved regs old log selected) (\k u. F) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!v:int64.
      (ty_list_reservation_plan (tisa_setreg 10 v st) old log <=> ty_list_reservation_plan st old log) /\
      (!r off. ty_list_word (tisa_setreg 10 v st) r off = ty_list_word st r off) /\
      tisa_len (tisa_setreg 10 v st) 1 = tisa_len st 1 /\
      (!r. r < 8 ==> tregs (tisa_setreg 10 v st) r = tregs st r)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC TY_LIST_PROBE_SCRATCH_REGS THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ty_list_probe_resolve] THEN TISA_VCG_TAC THENL
   [MATCH_MP_TAC TY_LIST_LOOKUP_RESOLVED_WP THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    SUBGOAL_THEN `~(val(ty_list_word st 1 (8 * val(selected:int64))) = 0)` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_EQ_0] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[TY_LIST_PROBE_RESOLVED_SETREG; ty_list_probe_resolved; ty_log_slot;
                   WORD_VAL; ARITH_RULE `8 <= 10`]]]);;

let TY_LIST_SLOT_LOOKUP_BOUND = prove
 (`!(log:(A#num)list) old slot v n.
      v < n /\ old + LENGTH log < n ==> ty_log_lookup log old slot v < n`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ty_log_lookup] THEN MESON_TAC[];
    REWRITE_TAC[ty_log_lookup; LENGTH] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let TY_LIST_PROBE_ENTRY_ZERO = prove
 (`!regs old log selected st. ty_list_probe_resolved regs old log selected st
      ==> (ty_list_word st 7 104 = word 0 <=>
           ty_log_slot log old (\i. val(ty_list_word st 1 (8 * i))) (val selected) = 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_probe_resolved] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ty_log_slot (log:((int64#int64)#num)list) old
                      (\i. val(ty_list_word st 1 (8 * i))) (val(selected:int64)) < 2 EXP 64` ASSUME_TAC THENL
   [REWRITE_TAC[ty_log_slot] THEN BETA_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[VAL_BOUND_64] THEN
    MATCH_MP_TAC TY_LIST_SLOT_LOOKUP_BOUND THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_reservation_plan] o
      check (fun th -> concl th = `ty_list_reservation_plan st old (log:((int64#int64)#num)list)`)) THEN
    MP_TAC(SPECL [`val(tisa_len st 0)`; `16`] DIV_LE) THEN
    MP_TAC(ISPEC `tisa_len st 0` VAL_BOUND_64) THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GSYM VAL_EQ; TISA_VAL_WORD_EXACT; VAL_WORD_0]]);;

let TY_LIST_PROBE_TEST_WP = prove
 (`!st regs old log selected. ty_list_probe_resolved regs old log selected st
      ==> tisa_wp ty_list_probe_test
           (\u. ty_list_probe_resolved regs old log selected u /\
                tregs u 8 = ty_list_word u 7 104 /\
                tregs u 10 = (if ty_list_word u 7 104 = word 0 then word 1 else word 0)) (\k u. F) st`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64 /\ 256 <= val(tisa_len st 7)`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_probe_resolved; ty_list_reservation_plan; ty_list_commit_geometry]; ALL_TAC] THEN
  REWRITE_TAC[ty_list_probe_test] THEN TISA_VCG_TAC THEN REWRITE_TAC[ty_list_word] THEN
  TISA_STATE_NORM_TAC THEN ASM_SIMP_TAC[TY_LIST_PROBE_RESOLVED_SETREG; ARITH_RULE `8 <= 8 /\ 8 <= 10`]);;

let TY_LIST_PROBE_CHOICE = prove
 (`!st. tregs st 10 = (if ty_list_word st 7 104 = word 0 then word 1 else word 0)
      ==> tisa_exec (TIf 10 ty_list_plan_insertion ty_list_check_occupied) st =
          if ty_list_word st 7 104 = word 0 then tisa_exec ty_list_plan_insertion st
          else tisa_exec ty_list_check_occupied st`,
  GEN_TAC THEN DISCH_THEN(fun th ->
    REWRITE_TAC[tisa_exec; th; TISA_BOOL_COND01; TISA_COND01_EQ_0]) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let TY_LIST_PROBE_INSERT_WP = prove
 (`!st regs old log selected.
      ty_list_probe_resolved regs old log selected st /\
      ty_list_word st 7 104 = word 0 /\ tregs st 10 = word 1
      ==> tisa_wp (TIf 10 ty_list_plan_insertion ty_list_check_occupied)
           (\u. ty_list_reserve_fits st old (LENGTH log) /\ tregs u 7 = word 0 /\
                ty_list_word u 7 64 = word(old + LENGTH log) /\
                ty_list_reservation_plan u old (APPEND log [ty_list_selected_entry st]) /\
                ty_list_plan_header st u)
           (\k u. k = 2 /\ ~ty_list_reserve_fits st old (LENGTH log)) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty_log_slot (log:((int64#int64)#num)list) old
                     (\i. val(ty_list_word st 1 (8 * i))) (val(selected:int64)) = 0` ASSUME_TAC THENL
   [MP_TAC(SPECL [`regs:num->int64`; `old:num`; `log:((int64#int64)#num)list`;
                   `selected:int64`; `st:tisa_state`] TY_LIST_PROBE_ENTRY_ZERO) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_probe_resolved] o
    check (fun th -> concl th = `ty_list_probe_resolved regs old log selected st`)) THEN
  REWRITE_TAC[tisa_wp] THEN
  MP_TAC(SPEC `st:tisa_state` TY_LIST_PROBE_CHOICE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM tisa_wp] THEN
  MATCH_MP_TAC TY_LIST_RESERVE_WP THEN ASM_REWRITE_TAC[ty_list_selected_entry; SND]);;

let ty_list_probe_prepare = new_definition
 `ty_list_probe_prepare =
    TSeq ty_list_probe_head (TSeq ty_list_probe_resolve ty_list_probe_test)`;;

let TY_LIST_PROBE_DECISION_BLOCKS = prove
 (`!st. tisa_exec ty_list_probe st =
        tisa_then (tisa_exec ty_list_probe_prepare st)
          (\u. tisa_exec (TIf 10 ty_list_plan_insertion ty_list_check_occupied) u)`,
  REWRITE_TAC[TY_LIST_PROBE_BLOCKS; TY_LIST_PROBE_TAIL_BLOCKS; ty_list_probe_prepare;
              tisa_exec; TY_LIST_SEQ_ASSOC]);;

let TY_LIST_PROBE_PREPARE_WP = prove
 (`!st old log. ty_list_reservation_plan st old log /\ 0 < val(tregs st 6) /\
                 val(tregs st 6) = val(tisa_len st 1) DIV 8
      ==> tisa_wp ty_list_probe_prepare
           (\u. ty_list_probe_resolved (tregs st) old log (ty_list_probe_slot st) u /\
                tregs u 8 = ty_list_word u 7 104 /\
                tregs u 10 = (if ty_list_word u 7 104 = word 0 then word 1 else word 0))
           (\k u. F) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ty_list_probe_prepare; TISA_WP_SEQ] THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. ty_list_reservation_plan u old log /\
                    (!r. r < 8 ==> tregs u r = tregs st r) /\
                    ty_list_word u 7 96 = ty_list_probe_slot st /\
                    val(ty_list_word u 7 96) < val(tisa_len u 1) DIV 8 /\
                    ty_list_word u 7 104 = ty_list_word u 1 (8 * val(ty_list_word u 7 96)) /\
                    tregs u 8 = ty_list_word u 7 104` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC TY_LIST_PROBE_HEAD_PLAN_WP THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `u:tisa_state` THEN STRIP_TAC THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `ty_list_probe_resolved (tregs st) old log (ty_list_probe_slot st)` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `v:tisa_state` THEN ACCEPT_TAC
      (SPECL [`v:tisa_state`; `tregs st`; `old:num`; `log:((int64#int64)#num)list`;
              `ty_list_probe_slot st`] TY_LIST_PROBE_TEST_WP);
    MATCH_MP_TAC TY_LIST_PROBE_RESOLVE_WP THEN ASM_MESON_TAC[]]);;

let TY_LIST_PROBE_SELECTS = prove
 (`!st old log. ty_list_reservation_plan st old log /\ 0 < val(tregs st 6) /\
                 val(tregs st 6) = val(tisa_len st 1) DIV 8
      ==> ?u. tisa_exec ty_list_probe_prepare st = TCont u /\
              ty_list_probe_resolved (tregs st) old log (ty_list_probe_slot st) u /\
              tregs u 8 = ty_list_word u 7 104 /\
              tisa_exec ty_list_probe st =
                (if ty_list_word u 7 104 = word 0 then tisa_exec ty_list_plan_insertion u
                 else tisa_exec ty_list_check_occupied u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] TY_LIST_PROBE_PREPARE_WP) THEN
  ASM_REWRITE_TAC[tisa_wp] THEN
  MP_TAC(ISPEC `tisa_exec ty_list_probe_prepare st` TISA_RESULT_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `u:tisa_state` ASSUME_TAC)
    (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state` ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[TISA_RWP_CONT; TISA_RWP_STOP; TY_LIST_PROBE_DECISION_BLOCKS; tisa_then] THEN
  STRIP_TAC THEN EXISTS_TAC `u:tisa_state` THEN ASM_SIMP_TAC[TY_LIST_PROBE_CHOICE]);;
