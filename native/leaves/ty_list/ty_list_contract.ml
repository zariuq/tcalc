(* Preparation preserves the layout and the old count. Publication installs
   the prepared entries and returns the tail's row ID. *)

needs "native/leaves/ty_list/ty_list_prepare.ml";;
needs "native/leaves/ty_list/ty_list_publish.ml";;
needs "native/leaves/ty_list/ty_list_entry.ml";;
needs "native/leaves/ty_list/ty_list_construct.ml";;

let TY_LIST_PREPARED_LAYOUT = prove
 (`!st. tisa_entry_ok ty_list st
      ==> let u = tisa_state_of(tisa_exec ty_list_prepare st) in
          ty_list_commit_geometry u /\ ty_list_word u 2 0 = ty_list_word st 2 0`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `u = tisa_state_of(tisa_exec ty_list_prepare st)` THEN
  SUBGOAL_THEN `ty_list_commit_geometry st /\ tisa_frame_sep ty_list_scratch_decls st /\
                tisa_keeps ty_list_scratch_decls st u` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[TY_LIST_COMMIT_GEOMETRY_ENTRY;
     TY_LIST_PREPARE_ENTRY; TY_LIST_PREPARE_FRAME]; ALL_TAC] THEN
  SUBGOAL_THEN `tregs u 0 = tregs st 0` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[tisa_keeps] o
      check (fun th -> concl th = `tisa_keeps ty_list_scratch_decls st u`));
    ALL_TAC] THEN
  SUBGOAL_THEN `!r. r < 8 ==> tisa_base u r = tisa_base st r /\ tisa_len u r = tisa_len st r`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[tisa_base; tisa_len] THEN
    MATCH_MP_TAC (SPECL [`ty_list_scratch_decls`; `st:tisa_state`; `u:tisa_state`]
                   TISA_FWORD_KEEP) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> concl th = `ty_list_commit_geometry st`)) THEN
    REWRITE_TAC[ty_list_commit_geometry; ty_list_frame_apart; ty_list_regions_apart] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < 8 /\ 1 < 8 /\ 2 < 8 /\ 7 < 8`;
      ARITH_RULE `r < 3 \/ r = 7 ==> r < 8`; ARITH_RULE `r < 3 ==> r < 8`];
    REWRITE_TAC[ty_list_word; tisa_read] THEN ASM_SIMP_TAC[ARITH_RULE `2 < 8`] THEN
    AP_TERM_TAC THEN REWRITE_TAC[READ_BYTES_EQ; TISA_WORD_ADD_OFFSETS; ADD_CLAUSES] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `val(tisa_base st 2) + val(tisa_len st 2) < 2 EXP 64 /\
                  8 <= val(tisa_len st 2)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ty_list_commit_geometry; ARITH_RULE `2 < 3`]; ALL_TAC] THEN
    EXPAND_TAC "u" THEN
    MATCH_MP_TAC (SPECL [`st:tisa_state`; `2`; `word_add (tisa_base st 2) (word j):int64`]
                   TY_LIST_PREPARE_TABLE_FRAME) THEN
    ASM_REWRITE_TAC[ARITH_RULE `2 < 3`] THEN
    SUBGOAL_THEN `val(word_add (tisa_base st 2) (word j):int64) = val(tisa_base st 2) + j`
     SUBST1_TAC THENL [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC; ASM_ARITH_TAC]]);;

let TY_LIST_PUBLISH_RUN = prove
 (`!st u old n.
      tisa_entry_ok ty_list st /\ tisa_exec ty_list_prepare st = TCont u /\
      ty_list_commit_ready u old n
      ==> ?v. tisa_run ty_list st = TStop 1 v /\ ty_list_publish_post u old n 1 v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:tisa_state`; `old:num`; `n:num`] TY_LIST_PUBLISH_WP) THEN
  ASM_REWRITE_TAC[tisa_run; TY_LIST_SPLIT_EXEC; tisa_then; tisa_wp] THEN
  MP_TAC(ISPEC `tisa_exec ty_list_publish u` TISA_RESULT_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `u':tisa_state` SUBST1_TAC)
     (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u':tisa_state` SUBST1_TAC))) THEN
  REWRITE_TAC[tisa_then; TISA_RWP_CONT; TISA_RWP_STOP; ty_list_publish_post] THEN
  MESON_TAC[]);;

let ty_list_live_map_ok = new_definition
 `ty_list_live_map_ok st old <=>
    !y. y < val(ty_list_word st 4 0) /\ ty_list_word st 5 (8 * y) = word 0
        ==> val(ty_list_word st 3 (8 * y)) < old`;;

let TY_LIST_VALIDATION_MAP = prove
 (`!st v old.
      tisa_entry_ok ty_list st /\ tisa_keeps ty_list_scratch_decls st v /\
      ty_list_live_map_ok st old /\ ty_list_validation_layout v /\
      ty_list_word v 7 16 = ty_list_word st 4 0 /\ 8 * val(ty_list_word v 7 16) <= val(tisa_len v 3)
      ==> !y. y < val(ty_list_word v 7 16) /\ ty_list_word v 5 (8 * y) = word 0
               ==> val(ty_list_word v 3 (8 * y)) < old`,
  MAP_EVERY X_GEN_TAC [`st:tisa_state`; `v:tisa_state`; `old:num`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_validation_layout] o
    check (fun th -> concl th = `ty_list_validation_layout v`)) THEN
  SUBGOAL_THEN `tisa_len v 3 = tisa_len st 3 /\ tisa_len v 5 = tisa_len st 5` STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun r -> MP_TAC (SPECL [`ty_list_scratch_decls`; `st:tisa_state`; `v:tisa_state`; r]
                  TISA_KEEPS_REGIONS)) [`3`; `5`] THEN
    ASM_SIMP_TAC[TY_LIST_PREPARE_ENTRY; TY_LIST_ALL_REGIONS_READABLE; ARITH_RULE `3 < 8 /\ 5 < 8`] THEN MESON_TAC[];
    X_GEN_TAC `y:num` THEN STRIP_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
    [ASSUME `tisa_len v 3 = tisa_len st 3`; ASSUME `tisa_len v 5 = tisa_len st 5`]) THEN
  SUBGOAL_THEN `8 * y + 8 <= val(tisa_len st 3) /\ 8 * y + 8 <= val(tisa_len st 5)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun r -> MP_TAC(SPECL [`st:tisa_state`; `v:tisa_state`; r; `8 * y:num`]
                                TY_LIST_ENTRY_WORD_KEEP)) [`3`; `5`] THEN
  ASM_REWRITE_TAC[ARITH_RULE `3 < 7 /\ 5 < 7`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ty_list_live_map_ok]) THEN ASM_MESON_TAC[]);;

let TY_LIST_ADMIT_OPERANDS_WP = prove
 (`!st old. tisa_entry_ok ty_list st /\ ty_list_live_map_ok st old
      ==> tisa_wp (TSeq ty_list_validate_layout ty_list_validate_all)
            (\u. ty_list_plan_inputs u old /\ tisa_keeps ty_list_scratch_decls st u /\
                 ty_list_word u 7 0 = tisa_fword st 22 /\
                 ty_list_word u 7 8 = tisa_fword st 23 /\
                 ty_list_word u 7 16 = ty_list_word st 4 0)
            (\k u. k = 2 /\ ~ty_list_layout_fits st \/
                   k = 0 /\ ?v j. tisa_exec ty_list_validate_layout st = TCont v /\
                                    j < ty_list_length v /\ ~ty_list_live_id v j) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [TISA_WP_SEQ] THEN GEN_REWRITE_TAC I [tisa_wp] THEN REWRITE_TAC[tisa_rwp; BETA_THM] THEN
  MP_TAC(REWRITE_RULE[tisa_wp; tisa_rwp; BETA_THM] (SPEC `st:tisa_state` TY_LIST_LAYOUT_ENTRY_WP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN CONJ_TAC THENL
   [X_GEN_TAC `v:tisa_state` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:tisa_state` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `ty_list_validation_layout`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!y. y < val(ty_list_word v 7 16) /\ ty_list_word v 5 (8 * y) = word 0
                         ==> val(ty_list_word v 3 (8 * y)) < old` ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`st:tisa_state`; `v:tisa_state`; `old:num`] TY_LIST_VALIDATION_MAP) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ty_list_input_apart v 0 /\ ty_list_input_apart v 3 /\ ty_list_input_apart v 6`
      STRIP_ASSUME_TAC THENL
     [MAP_EVERY (fun r -> MP_TAC(SPECL [`st:tisa_state`; `v:tisa_state`; r] TY_LIST_INPUT_APART_KEEP) THEN
                 MP_TAC(SPECL [`st:tisa_state`; r] TY_LIST_ENTRY_INPUT_APART)) [`0`; `3`; `6`] THEN
      ASM_SIMP_TAC[TY_LIST_PREPARE_ENTRY; TY_LIST_ALL_REGIONS_READABLE;
                   ARITH_RULE `0 < 7 /\ 3 < 7 /\ 6 < 7 /\ 0 < 8 /\ 3 < 8 /\ 6 < 8`] THEN MESON_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC I [tisa_wp] THEN REWRITE_TAC[tisa_rwp; BETA_THM] THEN
    MP_TAC(REWRITE_RULE[tisa_wp; tisa_rwp; BETA_THM] (SPEC `v:tisa_state` TY_LIST_VALIDATE_ALL_WP)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN CONJ_TAC THENL
     [X_GEN_TAC `u:tisa_state` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `u:tisa_state` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `ty_list_validated`)) (concl th))) THEN
      ASM_REWRITE_TAC[ty_list_validated] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ty_list_plan_inputs v old` ASSUME_TAC THENL
       [MATCH_MP_TAC (SPECL [`v:tisa_state`; `u:tisa_state`; `old:num`] TY_LIST_PLAN_INPUTS_OF_VALIDATION) THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_ASSUME_TAC(MATCH_MP TISA_SAME_VIEW
        (CONJ (ASSUME `tregs u 0 = tregs v 0`) (ASSUME `tmem u = tmem v`))) THEN
      SUBGOAL_THEN `!r off. ty_list_word u r off = ty_list_word v r off` ASSUME_TAC THENL
       [ASM_SIMP_TAC[ty_list_word]; ALL_TAC] THEN
      SUBGOAL_THEN `tisa_keeps ty_list_scratch_decls v u` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[tisa_keeps]; ALL_TAC] THEN
      MP_TAC(SPECL [`v:tisa_state`; `u:tisa_state`; `old:num`] TY_LIST_PLAN_INPUTS_KEEP_INTERVAL) THEN
      ASM_REWRITE_TAC[ty_list_length] THEN ASM_MESON_TAC[TY_LIST_PREPARE_ENTRY; TISA_KEEPS_TRANS];
      ASM_MESON_TAC[]];
    ASM_MESON_TAC[]]);;

let TY_LIST_SEED_CONSTRUCTION = prove
 (`!st u old. ty_list_plan_inputs st old /\ ty_list_commit_geometry st /\
               old = val(ty_list_word st 2 0) /\ tisa_exec ty_list_prepare_table st = TCont u
      ==> ty_list_reservation_plan u old [] /\ ty_list_request u = (word 2,word 0) /\
          ty_list_plan_inputs u old /\ ty_list_tail_values u = ty_list_tail_values st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tisa_frame_sep ty_list_scratch_decls st` ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_plan_inputs]; ALL_TAC] THEN
  MP_TAC(SPEC `st:tisa_state` TY_LIST_PREPARE_TABLE_WP) THEN
  ASM_REWRITE_TAC[tisa_wp; TISA_RWP_CONT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `tisa_keeps ty_list_scratch_decls st u` ASSUME_TAC THENL
   [MP_TAC(SPECL [`ty_list_prepare_table`; `ty_list_scratch_decls`; `st:tisa_state`] TISA_KEEPS_EXEC) THEN
    ASM_REWRITE_TAC[TY_LIST_PREPARE_TABLE_WF; tisa_state_of]; ALL_TAC] THEN
  MP_TAC(SPECL [`st:tisa_state`; `u:tisa_state`] TY_LIST_SCRATCH_COMMIT_GEOMETRY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ty_list_table_seeded; ty_list_table_fits]) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ty_list_reservation_plan; ty_list_log_rep; ty_log_ok; LENGTH; LT; ALL;
                 PAIRWISE; LE_0; ADD_0; WORD_VAL; ARITH_RULE `0 < 8`];
    ASM_REWRITE_TAC[ty_list_request] THEN
    MATCH_MP_TAC (SPECL [`st:tisa_state`; `u:tisa_state`; `old:num`] TY_LIST_PLAN_INPUTS_KEEP_INTERVAL) THEN
    ASM_REWRITE_TAC[ty_list_length] THEN ASM_MESON_TAC[]]);;

let TY_LIST_SEED_AND_CONSTRUCT_WP = prove
 (`!st old. ty_list_plan_inputs st old /\ ty_list_commit_geometry st /\ old = val(ty_list_word st 2 0)
      ==> tisa_wp (TSeq ty_list_prepare_table
                     (TSeq ty_list_search (TSeq ty_list_enable_append ty_list_plan_all)))
           (ty_list_reserved_list st old) (\k u. k = 2) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [TISA_WP_SEQ] THEN GEN_REWRITE_TAC I [tisa_wp] THEN REWRITE_TAC[tisa_rwp; BETA_THM] THEN
  MP_TAC(REWRITE_RULE[tisa_wp; tisa_rwp; BETA_THM] (SPEC `st:tisa_state` TY_LIST_PREPARE_TABLE_WP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN CONJ_TAC THENL
   [X_GEN_TAC `u:tisa_state` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`st:tisa_state`; `u:tisa_state`; `old:num`] TY_LIST_SEED_CONSTRUCTION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`u:tisa_state`; `old:num`] TY_LIST_CONSTRUCT_WP) THEN
    ASM_SIMP_TAC[TY_LIST_RESERVED_LIST_EQ];
    ASM_MESON_TAC[]]);;



let TY_LIST_PREPARE_PHASES = prove
 (`!st. tisa_exec ty_list_prepare st =
      tisa_then (tisa_exec (TSeq ty_list_validate_layout ty_list_validate_all) st)
        (tisa_exec (TSeq ty_list_prepare_table
                    (TSeq ty_list_search (TSeq ty_list_enable_append ty_list_plan_all))))`,
  REWRITE_TAC[ty_list_prepare; ty_list_enable_append; TY_LIST_EXEC_SEQUENCE] THEN
  REPEAT(CHANGED_TAC(BETA_TAC THEN REWRITE_TAC[TY_LIST_SEQ_ASSOC])) THEN REWRITE_TAC[ETA_AX]);;

let TY_LIST_PREPARE_RESERVATIONS_WP = prove
 (`!st. tisa_entry_ok ty_list st /\ ty_list_live_map_ok st (val(ty_list_word st 2 0))
      ==> tisa_wp ty_list_prepare
           (\u. ?v. tisa_exec (TSeq ty_list_validate_layout ty_list_validate_all) st = TCont v /\
                     ty_list_reserved_list v (val(ty_list_word st 2 0)) u)
           (\k u. k = 0 \/ k = 2) st`,
  GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC `old = val(ty_list_word st 2 0)` THEN
  SUBGOAL_THEN `ty_list_commit_geometry st /\ tisa_frame_sep ty_list_scratch_decls st`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TY_LIST_COMMIT_GEOMETRY_ENTRY; TY_LIST_PREPARE_ENTRY]; ALL_TAC] THEN
  REWRITE_TAC[tisa_wp; TY_LIST_PREPARE_PHASES; TISA_RWP_THEN] THEN
  BETA_TAC THEN REWRITE_TAC[GSYM tisa_wp] THEN
  GEN_REWRITE_TAC I [tisa_wp] THEN GEN_REWRITE_TAC I [tisa_rwp] THEN BETA_TAC THEN
  MP_TAC(REWRITE_RULE[tisa_wp; tisa_rwp; BETA_THM]
    (SPECL [`st:tisa_state`; `old:num`] TY_LIST_ADMIT_OPERANDS_WP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN CONJ_TAC THENL
   [X_GEN_TAC `v:tisa_state` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:tisa_state` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `ty_list_plan_inputs`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ty_list_commit_geometry v` ASSUME_TAC THENL
     [ASM_MESON_TAC[TY_LIST_SCRATCH_COMMIT_GEOMETRY]; ALL_TAC] THEN
    SUBGOAL_THEN `ty_list_word v 2 0 = ty_list_word st 2 0` ASSUME_TAC THENL
     [MATCH_MP_TAC TY_LIST_ENTRY_WORD_KEEP THEN ASM_REWRITE_TAC[ARITH_RULE `2 < 7 /\ 0 + 8 = 8`] THEN
      ASM_MESON_TAC[ty_list_commit_geometry]; ALL_TAC] THEN
    MATCH_MP_TAC TISA_WP_MONO THEN
    EXISTS_TAC `ty_list_reserved_list v old` THEN EXISTS_TAC `\k:num u:tisa_state. k = 2` THEN
    BETA_TAC THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `v:tisa_state` THEN ASM_REWRITE_TAC[];
      MESON_TAC[];
      MP_TAC(SPECL [`v:tisa_state`; `old:num`] TY_LIST_SEED_AND_CONSTRUCT_WP) THEN ASM_REWRITE_TAC[]];
    ASM_MESON_TAC[]]);;

let TY_LIST_RUN_RESERVATIONS = prove
 (`!st. tisa_entry_ok ty_list st /\ ty_list_live_map_ok st (val(ty_list_word st 2 0))
      ==> (?k u. (k = 0 \/ k = 2) /\ tisa_exec ty_list_prepare st = TStop k u /\
                  tisa_run ty_list st = TStop k u /\ tisa_keeps ty_list_scratch_decls st u) \/
          (?initial v u log.
               tisa_exec (TSeq ty_list_validate_layout ty_list_validate_all) st = TCont initial /\
               tisa_exec ty_list_prepare st = TCont v /\
               ty_list_reservation_plan v (val(ty_list_word st 2 0)) log /\
               ty_list_chain (ty_list_tail_values initial) (val(ty_list_word st 2 0) + LENGTH log)
                 (ty_list_row_key v (val(ty_list_word st 2 0)) log) (val(ty_list_word v 7 64)) /\
               tisa_run ty_list st = TStop 1 u /\
               ty_list_publish_post v (val(ty_list_word st 2 0)) (LENGTH log) 1 u)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `tisa_exec ty_list_prepare st` TISA_RESULT_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `v:tisa_state` ASSUME_TAC)
    (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state` ASSUME_TAC))) THENL
   [DISJ2_TAC THEN MP_TAC(SPEC `st:tisa_state` TY_LIST_PREPARE_RESERVATIONS_WP) THEN
    ASM_REWRITE_TAC[tisa_wp; TISA_RWP_CONT; ty_list_reserved_list] THEN
    DISCH_THEN(X_CHOOSE_THEN `initial:tisa_state` (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `log:((int64#int64)#num)list` STRIP_ASSUME_TAC))) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP TY_LIST_RESERVATION_PLAN_READY) THEN
    MP_TAC(SPECL [`st:tisa_state`; `v:tisa_state`; `val(ty_list_word st 2 0)`;
                  `LENGTH(log:((int64#int64)#num)list)`] TY_LIST_PUBLISH_RUN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:tisa_state` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`initial:tisa_state`; `v:tisa_state`; `u:tisa_state`;
                          `log:((int64#int64)#num)list`] THEN ASM_REWRITE_TAC[];
    DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`k:num`; `u:tisa_state`] THEN
    MP_TAC(SPEC `st:tisa_state` TY_LIST_PREPARE_RESERVATIONS_WP) THEN
    MP_TAC(SPECL [`st:tisa_state`; `k:num`; `u:tisa_state`] TY_LIST_PREPARE_STOPS) THEN
    ASM_REWRITE_TAC[tisa_wp; TISA_RWP_STOP] THEN MESON_TAC[]]);;

needs "native/leaves/ty_list/ty_list_certified_construct.ml";;


let TY_LIST_PREPARE_CERTIFIES_LOG = prove
 (`!st initial u log ok.
      tisa_entry_ok ty_list st /\ ty_list_live_map_ok st (val(ty_list_word st 2 0)) /\
      tisa_exec (TSeq ty_list_validate_layout ty_list_validate_all) st = TCont initial /\
      tisa_exec ty_list_prepare st = TCont u /\
      ty_list_reservation_plan u (val(ty_list_word st 2 0)) log /\ ALL ok (ty_list_tail_values initial)
      ==> tisa_keeps ty_list_scratch_decls st initial /\ ty_list_commit_geometry initial /\
          ty_list_certifies_log initial (val(ty_list_word st 2 0)) ok [] log`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC `old = val(ty_list_word st 2 0)` THEN
  let run = REWRITE_RULE[TY_LIST_PREPARE_PHASES; tisa_then;
    ASSUME `tisa_exec (TSeq ty_list_validate_layout ty_list_validate_all) st = TCont initial`]
        (ASSUME `tisa_exec ty_list_prepare st = TCont u`) in
  MP_TAC(REWRITE_RULE[BETA_THM; TISA_THEN_CONT_EQ] (ONCE_REWRITE_RULE[TY_LIST_EXEC_SEQUENCE] run)) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:tisa_state` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`] TY_LIST_ADMIT_OPERANDS_WP) THEN
  ASM_REWRITE_TAC[tisa_wp; TISA_RWP_CONT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty_list_commit_geometry st /\ tisa_frame_sep ty_list_scratch_decls initial`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[TY_LIST_COMMIT_GEOMETRY_ENTRY; ty_list_plan_inputs]; ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_commit_geometry initial` ASSUME_TAC THENL
   [MP_TAC(SPECL [`st:tisa_state`; `initial:tisa_state`] TY_LIST_SCRATCH_COMMIT_GEOMETRY) THEN
    ASM_SIMP_TAC[TY_LIST_PREPARE_ENTRY] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_word initial 2 0 = ty_list_word st 2 0` ASSUME_TAC THENL
   [MATCH_MP_TAC TY_LIST_ENTRY_WORD_KEEP THEN ASM_REWRITE_TAC[ARITH_RULE `2 < 7 /\ 0 + 8 = 8`] THEN
    ASM_MESON_TAC[ty_list_commit_geometry]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`initial:tisa_state`; `s:tisa_state`; `old:num`] TY_LIST_SEED_CONSTRUCTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `initial:tisa_state` TY_LIST_PREPARE_TABLE_WP) THEN
  ASM_REWRITE_TAC[tisa_wp; TISA_RWP_CONT; ty_list_table_seeded; ty_list_table_fits] THEN STRIP_TAC THEN
  SUBGOAL_THEN `tisa_keeps ty_list_scratch_decls initial s` ASSUME_TAC THENL
   [MP_TAC(SPECL [`ty_list_prepare_table`; `ty_list_scratch_decls`; `initial:tisa_state`] TISA_KEEPS_EXEC) THEN
    ASM_REWRITE_TAC[TY_LIST_PREPARE_TABLE_WF; tisa_state_of]; ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_certifies_log s old ok [] log` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`;
                         `ok:int64->bool`] TY_LIST_CONSTRUCT_CERTIFIES_LOG) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`log:((int64#int64)#num)list`; `initial:tisa_state`; `s:tisa_state`; `old:num`;
                `ok:int64->bool`; `[]:((int64#int64)#num)list`] TY_LIST_CERTIFIES_LOG_KEEP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ACCEPT_TAC(EQ_MP th (ASSUME `ty_list_certifies_log s old ok [] log`))));;

let TY_LIST_RUN_CERTIFIED_RESERVATIONS = prove
 (`!st. tisa_entry_ok ty_list st /\ ty_list_live_map_ok st (val(ty_list_word st 2 0))
      ==> (?k u. (k = 0 \/ k = 2) /\ tisa_exec ty_list_prepare st = TStop k u /\
                  tisa_run ty_list st = TStop k u /\ tisa_keeps ty_list_scratch_decls st u) \/
          (?initial v u log.
               tisa_exec (TSeq ty_list_validate_layout ty_list_validate_all) st = TCont initial /\
               tisa_exec ty_list_prepare st = TCont v /\
               ty_list_reservation_plan v (val(ty_list_word st 2 0)) log /\
               ty_list_chain (ty_list_tail_values initial) (val(ty_list_word st 2 0) + LENGTH log)
                 (ty_list_row_key v (val(ty_list_word st 2 0)) log) (val(ty_list_word v 7 64)) /\
               tisa_run ty_list st = TStop 1 u /\
               ty_list_publish_post v (val(ty_list_word st 2 0)) (LENGTH log) 1 u /\
               tisa_keeps ty_list_scratch_decls st initial /\ ty_list_commit_geometry initial /\
               ty_list_certifies_log initial (val(ty_list_word st 2 0))
                 (\a. MEM a (ty_list_tail_values initial)) [] log)`,
  GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC `st:tisa_state` TY_LIST_RUN_RESERVATIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2 (fun th -> DISJ1_TAC THEN ACCEPT_TAC th)
    (X_CHOOSE_THEN `initial:tisa_state` (X_CHOOSE_THEN `v:tisa_state`
      (X_CHOOSE_THEN `u:tisa_state` (X_CHOOSE_THEN `log:((int64#int64)#num)list` STRIP_ASSUME_TAC))))) THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`initial:tisa_state`; `v:tisa_state`; `u:tisa_state`;
             `log:((int64#int64)#num)list`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC (SPECL [`st:tisa_state`; `initial:tisa_state`; `v:tisa_state`; `log:((int64#int64)#num)list`;
                      `\a:int64. MEM a (ty_list_tail_values initial)`] TY_LIST_PREPARE_CERTIFIES_LOG) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM]);;
