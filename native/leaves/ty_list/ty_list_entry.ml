(* Bridge the ABI frame and protected input regions to the two TYAPP passes. *)

needs "native/leaves/ty_list/ty_list_validate.ml";;

let ty_list_layout_fits = new_definition
 `ty_list_layout_fits st <=>
    val(tisa_fword st 22) + val(tisa_fword st 23) <= val(tisa_len st 6) DIV 8 /\
    val(ty_list_word st 4 0) <= val(tisa_len st 3) DIV 8 /\
    val(ty_list_word st 4 0) <= val(tisa_len st 5) DIV 8`;;

let TY_LIST_VALIDATE_LAYOUT_WP = prove
 (`!st. ty_list_commit_geometry st /\ 8 <= val(tisa_len st 4) /\
        val(tisa_base st 4) + val(tisa_len st 4) < 2 EXP 64 /\
        ty_list_regions_apart st 4 7
        ==> tisa_wp ty_list_validate_layout
             (\u. ty_list_layout_fits st /\ tregs u 0 = tregs st 0 /\
                  ty_list_word u 7 0 = tisa_fword st 22 /\
                  ty_list_word u 7 8 = tisa_fword st 23 /\
                  ty_list_word u 7 16 = ty_list_word st 4 0)
             (\k u. k = 2 /\ ~ty_list_layout_fits st) st`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(tregs st 0) + 192 <= 2 EXP 64 /\
                val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64 /\
                256 <= val(tisa_len st 7) /\ ty_list_frame_apart st 7` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_commit_geometry]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ty_list_frame_apart; ty_list_regions_apart]) THEN
  ASM_CASES_TAC `val(tisa_fword st 22) <= val(tisa_len st 6) DIV 8` THENL
   [SUBGOAL_THEN `val(word_sub (word_ushr (tisa_len st 6) 3) (tisa_fword st 22)) =
                    val(tisa_len st 6) DIV 8 - val(tisa_fword st 22)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`word_ushr (tisa_len st 6) 3:int64`; `tisa_fword st 22:int64`] TISA_VAL_SUB_EXACT) THEN
      REWRITE_TAC[VAL_WORD_USHR] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
      ALL_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ty_list_validate_layout] THEN LEAF_FOCUS_TAC
   (TISA_VCG_TAC THEN REWRITE_TAC[ty_list_layout_fits; ty_list_word; WORD_ADD_0] THEN
    TISA_STATE_NORM_TAC THEN LEAF_VAL_NUMERALS_TAC THEN
    RULE_ASSUM_TAC(CONV_RULE(REWRITE_CONV[VAL_WORD_USHR] THENC NUM_REDUCE_CONV)) THEN
    ASM_REWRITE_TAC[] THEN TRY ASM_ARITH_TAC));;

let TY_LIST_ENTRY_INPUT_APART = prove
 (`!st r. tisa_entry_ok ty_list st /\ r < 7
      ==> ty_list_input_apart st r /\
          (~(val(tisa_len st r) = 0) ==> ty_list_regions_apart st r 7)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `val(tisa_len st r) = 0` THENL
   [ASM_REWRITE_TAC[ty_list_input_apart; ADD_CLAUSES;
      ARITH_RULE `~(b <= a /\ a < b)`]; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(tisa_len st 7) = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[TY_LIST_COMMIT_GEOMETRY_ENTRY; ty_list_commit_geometry;
                  ARITH_RULE `256 <= n ==> ~(n = 0)`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ty_list_regions_apart st r 7 /\
    (val(tisa_base st r) + val(tisa_len st r) <= val(tregs st 0) + 144 \/
     val(tregs st 0) + 192 <= val(tisa_base st r))` (CONJUNCTS_THEN ASSUME_TAC) THENL
   [MP_TAC(ARITH_RULE `r < 7 ==> r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    UNDISCH_TAC `tisa_entry_ok ty_list st` THEN
    REWRITE_TAC[ty_list; tisa_entry_ok; tisa_decls_ok; tisa_pairs_ok; tisa_pair_ok;
                tisa_region_ok; tisa_frame; tisa_init_ok; FST; SND] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[ty_list_regions_apart] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ARITH_RULE `a <= f \/ f + 192 <= b ==> a <= f + 144 \/ f + 192 <= b`) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[ty_list_input_apart; tisa_writable; TY_LIST_PREPARE_RW; UNWIND_THM2] THEN
    MP_TAC(REWRITE_RULE[ty_list_regions_apart] (ASSUME `ty_list_regions_apart st r 7`)) THEN
    UNDISCH_TAC
     `val(tisa_base st r) + val(tisa_len st r) <= val(tregs st 0) + 144 \/
      val(tregs st 0) + 192 <= val(tisa_base st r)` THEN ARITH_TAC]);;

let TY_LIST_ENTRY_Y_COUNT = prove
 (`!st. tisa_entry_ok ty_list st
        ==> 8 <= val(tisa_len st 4) /\ val(tisa_base st 4) + val(tisa_len st 4) < 2 EXP 64`,
  GEN_TAC THEN REWRITE_TAC[ty_list; tisa_entry_ok; tisa_decls_ok; tisa_region_ok; FST; SND] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[]);;

let TY_LIST_ALL_REGIONS_READABLE = prove
 (`!r. r < 8 ==> tisa_readable ty_list_scratch_decls r`,
  REWRITE_TAC[tisa_readable; ty_list_scratch_decls; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN TY_LIST_REGION_CASES_TAC);;

let TY_LIST_ENTRY_WORD_KEEP = prove
 (`!st u r off. tisa_entry_ok ty_list st /\ tisa_keeps ty_list_scratch_decls st u /\
                r < 7 /\ off + 8 <= val(tisa_len st r)
      ==> ty_list_word u r off = ty_list_word st r off`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TY_LIST_INPUT_WORD_KEEP THEN
  ASM_SIMP_TAC[TY_LIST_PREPARE_ENTRY; TY_LIST_ALL_REGIONS_READABLE;
               ARITH_RULE `r < 7 ==> r < 8`] THEN
  ASM_MESON_TAC[TY_LIST_ENTRY_INPUT_APART]);;

let TY_LIST_VALIDATE_LAYOUT_FRAME = prove
 (`!st. tisa_entry_ok ty_list st
        ==> tisa_keeps ty_list_scratch_decls st
             (tisa_state_of(tisa_exec ty_list_validate_layout st))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TISA_KEEPS_EXEC THEN
  ASM_SIMP_TAC[TY_LIST_PREPARE_ENTRY] THEN
  MP_TAC(REWRITE_RULE[ty_list_prepare; tisa_stmt_ok] TY_LIST_PREPARE_WF) THEN MESON_TAC[]);;

let TY_LIST_LAYOUT_ENTRY_WP = prove
 (`!st. tisa_entry_ok ty_list st
        ==> tisa_wp ty_list_validate_layout
             (\u. tisa_keeps ty_list_scratch_decls st u /\
                  ty_list_commit_geometry u /\ ty_list_validation_layout u /\
                  ty_list_word u 7 0 = tisa_fword st 22 /\
                  ty_list_word u 7 8 = tisa_fword st 23 /\
                  ty_list_word u 7 16 = ty_list_word st 4 0 /\
                  8 * val(ty_list_word u 7 16) <= val(tisa_len u 3))
             (\k u. k = 2 /\ ~ty_list_layout_fits st /\
                    tisa_keeps ty_list_scratch_decls st u) st`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ty_list_commit_geometry st /\ tisa_frame_sep ty_list_scratch_decls st`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TY_LIST_COMMIT_GEOMETRY_ENTRY; TY_LIST_PREPARE_ENTRY]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TY_LIST_ENTRY_Y_COUNT) THEN
  SUBGOAL_THEN `ty_list_regions_apart st 4 7` ASSUME_TAC THENL
   [MP_TAC(SPECL [`st:tisa_state`; `4`] TY_LIST_ENTRY_INPUT_APART) THEN
    ASM_SIMP_TAC[ARITH_RULE `4 < 7 /\ (8 <= n ==> ~(n = 0))`] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `st:tisa_state` TY_LIST_VALIDATE_LAYOUT_WP) THEN
  ASM_REWRITE_TAC[tisa_wp; tisa_rwp; BETA_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `u:tisa_state` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:tisa_state` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `ty_list_layout_fits`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPEC `st:tisa_state` TY_LIST_VALIDATE_LAYOUT_FRAME) THEN
    ASM_REWRITE_TAC[tisa_state_of] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`st:tisa_state`; `u:tisa_state`] TY_LIST_SCRATCH_COMMIT_GEOMETRY) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`ty_list_scratch_decls`; `st:tisa_state`; `u:tisa_state`] TISA_KEEPS_WRITABLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `256 <= val(tisa_len u 7)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ty_list_commit_geometry]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_layout_fits; LE_RDIV_EQ; ARITH_EQ] o
      check (fun th -> concl th = `ty_list_layout_fits st`)) THEN
    ASM_SIMP_TAC[ty_list_validation_layout; ty_list_length; ARITH_RULE `3 < 8 /\ 5 < 8 /\ 6 < 8`] THEN
    ASM_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`k:num`; `u:tisa_state`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; `u:tisa_state`] o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `TStop`)) (concl th))) THEN
    MP_TAC(SPEC `st:tisa_state` TY_LIST_VALIDATE_LAYOUT_FRAME) THEN
    ASM_REWRITE_TAC[tisa_state_of] THEN MESON_TAC[]]);;
