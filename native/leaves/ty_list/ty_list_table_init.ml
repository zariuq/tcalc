(* Initialize the reservation log from the admitted table layout. *)

needs "native/leaves/ty_list/ty_list_prepare.ml";;
needs "native/leaves/ty_list/ty_list_commit_loop.ml";;

let ty_list_table_fits = new_definition
 `ty_list_table_fits st <=>
    val(ty_list_word st 2 0) <= val(tisa_len st 0) DIV 16 /\
    val(tisa_len st 1) DIV 8 <= 16777216`;;

let ty_list_capacity_words = new_definition
 `ty_list_capacity_words st <=>
    ty_list_word st 7 32 = word(val(tisa_len st 0) DIV 16) /\
    ty_list_word st 7 40 = word(val(tisa_len st 1) DIV 8) /\
    ty_list_word st 7 56 = word((val(tisa_len st 7) - 128) DIV 32) /\
    val(tisa_len st 1) DIV 8 <= 16777216`;;

let ty_list_table_seeded = new_definition
 `ty_list_table_seeded st u <=>
    ty_list_word u 2 0 = ty_list_word st 2 0 /\
    ty_list_word u 7 0 = ty_list_word st 7 0 /\
    ty_list_word u 7 8 = ty_list_word st 7 8 /\
    ty_list_word u 7 16 = ty_list_word st 7 16 /\
    ty_list_word u 7 24 = ty_list_word st 2 0 /\
    ty_list_capacity_words u /\
    ty_list_word u 7 48 = word 0 /\
    ty_list_word u 7 112 = word 0 /\
    ty_list_word u 7 72 = word 2 /\ ty_list_word u 7 80 = word 0`;;

let TY_LIST_PREPARE_TABLE_WP = prove
 (`!st. ty_list_commit_geometry st
        ==> tisa_wp ty_list_prepare_table
             (\u. ty_list_table_fits st /\ ty_list_table_seeded st u)
             (\k u. k = 2 /\ ~ty_list_table_fits st) st`,
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o
                         REWRITE_RULE[ty_list_commit_geometry]) THEN
  SUBGOAL_THEN
   `val(tisa_base st 2) + val(tisa_len st 2) < 2 EXP 64 /\
    val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64 /\
    ty_list_frame_apart st 7 /\ ty_list_regions_apart st 2 7`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ARITH_RULE `2 < 3`]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub (tisa_len st 7) (word 128)) = val(tisa_len st 7) - 128`
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`tisa_len st 7`; `word 128:int64`] TISA_VAL_SUB_EXACT) THEN
    LEAF_VAL_NUMERALS_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ty_list_frame_apart; ty_list_regions_apart]) THEN
  REWRITE_TAC[ty_list_prepare_table] THEN
  LEAF_FOCUS_TAC
   (TISA_VCG_TAC THEN
    REWRITE_TAC[ty_list_table_fits; ty_list_table_seeded; ty_list_capacity_words;
                ty_list_word; WORD_ADD_0] THEN
    TISA_STATE_NORM_TAC THEN LEAF_VAL_NUMERALS_TAC THEN
    RULE_ASSUM_TAC(CONV_RULE(REWRITE_CONV[VAL_WORD_USHR] THENC NUM_REDUCE_CONV)) THEN
    REWRITE_TAC[VAL_WORD_USHR; word_ushr] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[]));;

let TY_LIST_PREPARE_TABLE_WF = prove
 (`tisa_stmt_ok ty_list_scratch_decls ty_list_prepare_table`,
  MP_TAC(REWRITE_RULE[ty_list_prepare; tisa_stmt_ok] TY_LIST_PREPARE_WF) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let TY_LIST_SCRATCH_COMMIT_GEOMETRY = prove
 (`!st u. ty_list_commit_geometry st /\ tisa_frame_sep ty_list_scratch_decls st /\
          tisa_keeps ty_list_scratch_decls st u
          ==> ty_list_commit_geometry u /\
              (!r. r < 8 ==> tisa_base u r = tisa_base st r /\ tisa_len u r = tisa_len st r)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `!r. r < 8 ==> tisa_base u r = tisa_base st r /\ tisa_len u r = tisa_len st r`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[tisa_base; tisa_len] THEN
    MATCH_MP_TAC (SPECL [`ty_list_scratch_decls`; `st:tisa_state`; `u:tisa_state`]
                   TISA_FWORD_KEEP) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[tisa_keeps] o
    check (fun th -> concl th = `tisa_keeps ty_list_scratch_decls st u`)) THEN
  DISCH_TAC THEN UNDISCH_TAC `ty_list_commit_geometry st` THEN
  REWRITE_TAC[ty_list_commit_geometry; ty_list_frame_apart; ty_list_regions_apart] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < 8 /\ 1 < 8 /\ 2 < 8 /\ 7 < 8`;
    ARITH_RULE `r < 3 \/ r = 7 ==> r < 8`; ARITH_RULE `r < 3 ==> r < 8`]);;

let TY_LIST_PREPARE_TABLE_CONT = prove
 (`!st u. tisa_entry_ok ty_list st /\ tisa_exec ty_list_prepare_table st = TCont u
         ==> ty_list_commit_ready u (val(ty_list_word st 2 0)) 0 /\
             ty_list_table_seeded st u`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ty_list_commit_geometry st /\ tisa_frame_sep ty_list_scratch_decls st`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TY_LIST_COMMIT_GEOMETRY_ENTRY; TY_LIST_PREPARE_ENTRY]; ALL_TAC] THEN
  MP_TAC(SPEC `st:tisa_state` TY_LIST_PREPARE_TABLE_WP) THEN
  ASM_REWRITE_TAC[tisa_wp; TISA_RWP_CONT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `tisa_keeps ty_list_scratch_decls st u` ASSUME_TAC THENL
   [MP_TAC(SPECL [`ty_list_prepare_table`; `ty_list_scratch_decls`; `st:tisa_state`]
            TISA_KEEPS_EXEC) THEN ASM_REWRITE_TAC[TY_LIST_PREPARE_TABLE_WF; tisa_state_of];
    ALL_TAC] THEN
  MP_TAC(SPECL [`st:tisa_state`; `u:tisa_state`] TY_LIST_SCRATCH_COMMIT_GEOMETRY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_table_seeded] o
    check (fun th -> concl th = `ty_list_table_seeded st u`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_table_fits] o
    check (fun th -> concl th = `ty_list_table_fits st`)) THEN
  ASM_SIMP_TAC[ty_list_commit_ready; WORD_VAL; ADD_0; MULT_CLAUSES; LE_0; LT;
               ARITH_RULE `0 < 8 /\ 7 < 8`] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM LE_RDIV_EQ; ARITH_EQ];
    ASM_MESON_TAC[ty_list_commit_geometry; ARITH_RULE `256 <= n ==> 128 <= n`]]);;
