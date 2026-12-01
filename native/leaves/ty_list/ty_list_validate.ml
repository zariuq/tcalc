(* The forward pass checks every external type ID before reserving rows. *)

needs "native/leaves/ty_list/ty_list_plan_loop.ml";;

let ty_list_validation_layout = new_definition
 `ty_list_validation_layout st <=>
    tisa_frame_sep ty_list_scratch_decls st /\ 256 <= val(tisa_len st 7) /\
    8 * (val(ty_list_word st 7 0) + ty_list_length st) <= val(tisa_len st 6) /\
    8 * val(ty_list_word st 7 16) <= val(tisa_len st 5)`;;

let ty_list_live_id = new_definition
 `ty_list_live_id st j <=>
    val(ty_list_operand_at st j) < val(ty_list_word st 7 16) /\
    ty_list_word st 5 (8 * val(ty_list_operand_at st j)) = word 0`;;

let TY_LIST_VALIDATION_BOUNDS = prove
 (`!st. tisa_frame_sep ty_list_scratch_decls st
        ==> val(tisa_base st 5) + val(tisa_len st 5) < 2 EXP 64 /\
            val(tisa_base st 6) + val(tisa_len st 6) < 2 EXP 64 /\
            val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64`,
  GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY (fun r -> MP_TAC(SPECL [`ty_list_scratch_decls`; `st:tisa_state`; r] TISA_SEP_BOUND))
    [`5`; `6`; `7`] THEN
  ASM_REWRITE_TAC[tisa_readable; ty_list_scratch_decls; LENGTH] THEN
  CONV_TAC(TOP_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[FST] THEN CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);;

let TY_LIST_VALIDATION_INDEX = prove
 (`!st. ty_list_validation_layout st /\ ty_list_operand_position st < ty_list_length st
        ==> val(word_add (word_add (word_shl (tregs st 1) 31) (tregs st 3)) (ty_list_word st 7 0)) =
              val(ty_list_word st 7 0) + ty_list_operand_position st`,
  GEN_TAC THEN REWRITE_TAC[ty_list_validation_layout; ty_list_operand_position] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `tisa_len st 6` VAL_BOUND_64) THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word_shl (tregs st 1) 31) = 2 EXP 31 * val(tregs st 1)` ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_VAL_SHL_EXACT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add (word_shl (tregs st 1) 31) (tregs st 3)) =
                 2 EXP 31 * val(tregs st 1) + val(tregs st 3)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_shl (tregs st 1) 31:int64`; `tregs st 3`] TISA_VAL_ADD_EXACT) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`word_add (word_shl (tregs st 1) 31) (tregs st 3):int64`; `ty_list_word st 7 0`]
               TISA_VAL_ADD_EXACT) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let TY_LIST_VALIDATE_OPERAND_WP = prove
 (`!st. ty_list_validation_layout st /\ ty_list_operand_position st < ty_list_length st
        ==> tisa_wp ty_list_validate_operand
              (\u. ty_list_live_id st (ty_list_operand_position st) /\
                   tmem u = tmem st /\ (!r. r < 8 ==> tregs u r = tregs st r))
              (\k u. k = 0 /\ ~ty_list_live_id st (ty_list_operand_position st)) st`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `st:tisa_state` TY_LIST_VALIDATION_INDEX) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_validation_layout] o
    check (fun th -> concl th = `ty_list_validation_layout st`)) THEN
  MP_TAC(SPEC `st:tisa_state` TY_LIST_VALIDATION_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `8 * (val(ty_list_word st 7 0) + ty_list_operand_position st) + 8 <= val(tisa_len st 6)`
    ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`st:tisa_state`; `6`; `val(ty_list_word st 7 0) + ty_list_operand_position st`]
               TY_LIST_INDEXED_LOAD_IN_RANGE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `val(ty_list_operand_at st (ty_list_operand_position st)) < val(ty_list_word st 7 16)` THENL
   [SUBGOAL_THEN `8 * val(ty_list_operand_at st (ty_list_operand_position st)) + 8 <= val(tisa_len st 5)`
      ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`st:tisa_state`; `5`; `val(ty_list_operand_at st (ty_list_operand_position st))`]
                 TY_LIST_INDEXED_LOAD_IN_RANGE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ty_list_operand_at; ty_list_word; WORD_ADD_0]) THEN
  REWRITE_TAC[ty_list_validate_operand] THEN LEAF_FOCUS_TAC
   (TISA_VCG_TAC THEN REWRITE_TAC[ty_list_live_id; ty_list_operand_at; ty_list_word; WORD_ADD_0] THEN
    TISA_STATE_NORM_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
      `val(word_add (word_add (word_shl (tregs st 1) 31) (tregs st 3))
                    (tisa_read st (tisa_base st 7) 8)) =
       val(tisa_read st (tisa_base st 7) 8) + ty_list_operand_position st`]) THEN
    ASM_SIMP_TAC[ARITH_RULE `r < 8 ==> ~(r = 8) /\ ~(r = 9) /\ ~(r = 10) /\ ~(r = 11) /\
                                     ~(8 = r) /\ ~(9 = r) /\ ~(10 = r) /\ ~(11 = r)`]));;

let TY_LIST_VALIDATION_VIEW = prove
 (`!st u. tregs u 0 = tregs st 0 /\ tmem u = tmem st
      ==> (ty_list_validation_layout u <=> ty_list_validation_layout st) /\
          ty_list_length u = ty_list_length st /\ (!j. ty_list_live_id u j <=> ty_list_live_id st j)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP TISA_SAME_VIEW th)) THEN
  ASM_REWRITE_TAC[ty_list_validation_layout; tisa_frame_sep; ty_list_length; ty_list_live_id;
                  ty_list_operand_at; ty_list_word]);;

let ty_list_validated = new_definition
 `ty_list_validated initial done st <=>
    tregs st 0 = tregs initial 0 /\ tmem st = tmem initial /\
    (!j. j < done ==> ty_list_live_id initial j)`;;

let TY_LIST_VALIDATED_SETREG = prove
 (`!initial done st r v. ~(r = 0)
      ==> (ty_list_validated initial done (tisa_setreg r v st) <=> ty_list_validated initial done st)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ty_list_validated; TISA_TREGS_SETREG; TISA_TMEM_SETREG; EQ_SYM_EQ]);;

let TY_LIST_VALIDATE_ADVANCE_WP = prove
 (`!initial done st.
      ty_list_validation_layout initial /\ ty_list_validated initial done st /\
      ty_list_operand_position st = done /\ done < ty_list_length initial
      ==> tisa_wp ty_list_validate_operand
           (\u. ty_list_validated initial (SUC done) u /\ tregs u 1 = tregs st 1)
           (\k u. k = 0 /\ ?j. j < ty_list_length initial /\ ~ty_list_live_id initial j) st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_validated] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`initial:tisa_state`; `st:tisa_state`] TY_LIST_VALIDATION_VIEW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. ty_list_live_id st (ty_list_operand_position st) /\ tmem u = tmem st /\
                   (!r. r < 8 ==> tregs u r = tregs st r)` THEN
  EXISTS_TAC `\k:num u:tisa_state. k = 0 /\ ~ty_list_live_id st (ty_list_operand_position st)` THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `u:tisa_state` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ty_list_live_id initial done` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < 8 /\ 1 < 8`] THEN
    ASM_MESON_TAC[ARITH_RULE `j < SUC i ==> j < i \/ j = i`];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `done:num` THEN ASM_MESON_TAC[];
    MP_TAC(SPEC `st:tisa_state` TY_LIST_VALIDATE_OPERAND_WP) THEN ASM_REWRITE_TAC[]]);;

let ty_list_validate_chunk =
  let block = rand(funpow 4 rand (rand(concl ty_list_validate_all))) in
  new_definition(mk_eq(mk_var("ty_list_validate_chunk",type_of block),block));;

let TY_LIST_VALIDATE_CHUNK_BLOCKS = prove
 (`!st. tisa_exec ty_list_validate_chunk st =
      tisa_then (tisa_exec ty_list_plan_chunk_setup st)
        (tisa_exec (TCountLoop 3 4 2147483648 ty_list_validate_operand))`,
  REWRITE_TAC[ty_list_validate_chunk; ty_list_plan_chunk_setup; TY_LIST_EXEC_SEQUENCE] THEN
  REPEAT(CHANGED_TAC(BETA_TAC THEN REWRITE_TAC[TY_LIST_SEQ_ASSOC])) THEN REWRITE_TAC[ETA_AX]);;

let TY_LIST_VALIDATE_ALL_BLOCKS = prove
 (`!st. tisa_exec ty_list_validate_all st =
      tisa_then (tisa_exec ty_list_plan_chunks st)
        (tisa_exec (TCountLoop 1 2 2147483648 ty_list_validate_chunk))`,
  REWRITE_TAC[ty_list_validate_all; ty_list_plan_chunks; ty_list_validate_chunk; TY_LIST_EXEC_SEQUENCE] THEN
  REPEAT(CHANGED_TAC(BETA_TAC THEN REWRITE_TAC[TY_LIST_SEQ_ASSOC])) THEN REWRITE_TAC[ETA_AX]);;


let TY_LIST_VALIDATED_GEOMETRY = prove
 (`!initial done st. ty_list_commit_geometry initial /\ ty_list_validated initial done st
      ==> ty_list_commit_geometry st /\ ty_list_length st = ty_list_length initial`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_validated] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP TISA_SAME_VIEW
    (CONJ (ASSUME `tregs st 0 = tregs initial 0`) (ASSUME `tmem st = tmem initial`))) THEN
  UNDISCH_TAC `ty_list_commit_geometry initial` THEN
  REWRITE_TAC[ty_list_commit_geometry; ty_list_frame_apart; ty_list_regions_apart;
             ty_list_length; ty_list_word] THEN ASM_REWRITE_TAC[]);;

let TY_LIST_VALIDATE_ITEMS_WP = prove
 (`!initial st start count.
      ty_list_validation_layout initial /\ ty_list_validated initial start st /\
      start = 2147483648 * val(tregs st 1) /\ count = val(tregs st 4) /\
      count <= 2147483648 /\ start + count <= ty_list_length initial
      ==> tisa_wp (TCountLoop 3 4 2147483648 ty_list_validate_operand)
           (ty_list_validated initial (start + count))
           (\k u. k = 0 /\ ?j. j < ty_list_length initial /\ ~ty_list_live_id initial j) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL [`ty_list_validate_operand`; `ty_list_validated initial`;
     `\k:num u:tisa_state. k = 0 /\ ?j. j < ty_list_length initial /\ ~ty_list_live_id initial j`;
     `ty_list_length initial`; `st:tisa_state`; `start:num`; `count:num`] TY_LIST_OPERAND_LOOP_WP) THEN
  ASM_SIMP_TAC[TY_LIST_VALIDATED_SETREG; ARITH_RULE `~(3 = 0)`] THEN
  ASM_MESON_TAC[TY_LIST_VALIDATE_ADVANCE_WP]);;

let TY_LIST_VALIDATE_CHUNK_WP = prove
 (`!initial st j.
      ty_list_validation_layout initial /\ ty_list_commit_geometry initial /\
      tregs st 1 = word j /\ 2147483648 * j <= ty_list_length initial /\
      ty_list_validated initial (2147483648 * j) st
      ==> tisa_wp ty_list_validate_chunk
           (ty_list_validated initial (MIN (ty_list_length initial) (2147483648 * (j + 1))))
           (\k u. k = 0 /\ ?j. j < ty_list_length initial /\ ~ty_list_live_id initial j) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `start = 2147483648 * j` THEN
  ABBREV_TAC `n = ty_list_length initial` THEN
  ABBREV_TAC `count = MIN 2147483648 (n - start)` THEN
  SUBGOAL_THEN `n < 2 EXP 64` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[ty_list_length; VAL_BOUND_64]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word j:int64) = j /\ val(word count:int64) = count /\ count <= 2147483648 /\
                start + count <= n` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "start" THEN EXPAND_TAC "count" THEN REWRITE_TAC[MIN] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[TISA_VAL_WORD_EXACT; ARITH_RULE `2147483648 < 2 EXP 64`] THEN
    REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC TISA_VAL_WORD_EXACT) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_commit_geometry st /\ ty_list_length st = n` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[TY_LIST_VALIDATED_GEOMETRY]; ALL_TAC] THEN
  SUBGOAL_THEN `start + count = MIN n (2147483648 * (j + 1))` (fun th -> REWRITE_TAC[GSYM th]) THENL
   [MP_TAC (SPECL [`n:num`; `j:num`] TY_LIST_PLAN_CHUNK_END) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[tisa_wp; TY_LIST_VALIDATE_CHUNK_BLOCKS; TISA_RWP_THEN] THEN BETA_TAC THEN REWRITE_TAC[GSYM tisa_wp] THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. (!r. r < 4 ==> tregs u r = tregs st r) /\ tmem u = tmem st /\ tregs u 4 = word count` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:tisa_state` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ty_list_validated initial start u` ASSUME_TAC THENL
     [STRIP_ASSUME_TAC(REWRITE_RULE[ty_list_validated]
        (ASSUME `ty_list_validated initial start st`)) THEN
      ASM_SIMP_TAC[ty_list_validated; ARITH_RULE `0 < 4`]; ALL_TAC] THEN
    MP_TAC (SPECL [`initial:tisa_state`; `u:tisa_state`; `start:num`; `count:num`]
             TY_LIST_VALIDATE_ITEMS_WP) THEN ASM_SIMP_TAC[ARITH_RULE `1 < 4`; ETA_AX];
    MP_TAC(SPEC `st:tisa_state` TY_LIST_PLAN_CHUNK_SETUP_WP) THEN
    ASM_REWRITE_TAC[GSYM ty_list_length]]);;

let TY_LIST_VALIDATE_ALL_WP = prove
 (`!st. ty_list_validation_layout st /\ ty_list_commit_geometry st
      ==> tisa_wp ty_list_validate_all
           (ty_list_validated st (ty_list_length st))
           (\k u. k = 0 /\ ?j. j < ty_list_length st /\ ~ty_list_live_id st j) st`,
  GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `n = ty_list_length st` THEN
  ABBREV_TAC `q = n DIV 2147483648 + 1` THEN
  SUBGOAL_THEN `8 * n < 2 EXP 64` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_validation_layout] o
                  check (fun th -> concl th = `ty_list_validation_layout st`)) THEN
    MP_TAC(ISPEC `tisa_len st 6:int64` VAL_BOUND_64) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` TY_LIST_PLAN_CHUNK_COUNT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word q:int64) = q` ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[tisa_wp; TY_LIST_VALIDATE_ALL_BLOCKS; TISA_RWP_THEN] THEN BETA_TAC THEN REWRITE_TAC[GSYM tisa_wp] THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. tregs u 0 = tregs st 0 /\ tmem u = tmem st /\ tregs u 2 = word q` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `u:tisa_state` THEN STRIP_TAC THEN
    MATCH_MP_TAC TISA_WP_COUNT_LOOP THEN
    EXISTS_TAC `\N j v. N = (q:num) /\ ty_list_validated st (MIN n (2147483648 * j)) v` THEN
    BETA_TAC THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `~(2147483648 < q)` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[ARITH_RULE `MIN n (2147483648 * 0) = 0`; ty_list_validated; LT];
      MAP_EVERY X_GEN_TAC [`N:num`; `j:num`; `v:tisa_state`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `2147483648 * j <= n` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `N:num = q` THEN DISCH_THEN SUBST_ALL_TAC THEN
      SUBGOAL_THEN `MIN n (2147483648 * j) = 2147483648 * j` SUBST_ALL_TAC THENL
       [REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC (SPECL [`st:tisa_state`; `tisa_setreg 1 (word j) v`; `j:num`] TY_LIST_VALIDATE_CHUNK_WP) THEN
      ASM_SIMP_TAC[TISA_TREGS_SETREG; TY_LIST_VALIDATED_SETREG; ARITH_RULE `~(1 = 0)`; ETA_AX];
      MAP_EVERY X_GEN_TAC [`N:num`; `v:tisa_state`] THEN STRIP_TAC THEN
      UNDISCH_TAC `N:num = q` THEN DISCH_THEN SUBST_ALL_TAC THEN
      SUBGOAL_THEN `MIN n (2147483648 * q) = n` SUBST_ALL_TAC THENL
       [ASM_REWRITE_TAC[MIN]; ALL_TAC] THEN
      ASM_SIMP_TAC[TY_LIST_VALIDATED_SETREG; ARITH_RULE `~(1 = 0)`]];
    MESON_TAC[];
    MP_TAC(SPEC `st:tisa_state` TY_LIST_PLAN_CHUNKS_WP) THEN ASM_REWRITE_TAC[GSYM ty_list_length]]);;

let TY_LIST_VALIDATE_ALL_OUTCOMES = prove
 (`!st. ty_list_validation_layout st /\ ty_list_commit_geometry st
      ==> if (!j. j < ty_list_length st ==> ty_list_live_id st j)
          then ?u. tisa_exec ty_list_validate_all st = TCont u /\
                   tregs u 0 = tregs st 0 /\ tmem u = tmem st
          else ?u. tisa_exec ty_list_validate_all st = TStop 0 u`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `st:tisa_state` TY_LIST_VALIDATE_ALL_WP) THEN ASM_REWRITE_TAC[tisa_wp] THEN
  MP_TAC(ISPEC `tisa_exec ty_list_validate_all st` TISA_RESULT_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `u:tisa_state` ASSUME_TAC)
    (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state` ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[TISA_RWP_CONT; TISA_RWP_STOP; ty_list_validated; TISA_RESULT_INJ; TISA_RESULT_DISTINCT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let TY_LIST_PLAN_INPUTS_OF_VALIDATION = prove
 (`!st u old.
      ty_list_validation_layout st /\ ty_list_commit_geometry st /\
      tisa_exec ty_list_validate_all st = TCont u /\
      ty_list_input_apart st 0 /\ ty_list_input_apart st 3 /\ ty_list_input_apart st 6 /\
      8 * val(ty_list_word st 7 16) <= val(tisa_len st 3) /\
      (!y. y < val(ty_list_word st 7 16) /\ ty_list_word st 5 (8 * y) = word 0
           ==> val(ty_list_word st 3 (8 * y)) < old)
      ==> ty_list_plan_inputs st old`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `st:tisa_state` TY_LIST_VALIDATE_ALL_WP) THEN ASM_REWRITE_TAC[tisa_wp; TISA_RWP_CONT] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_validated]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_validation_layout] o
    check (fun th -> concl th = `ty_list_validation_layout st`)) THEN
  ASM_REWRITE_TAC[ty_list_plan_inputs] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ty_list_live_id st j` (STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_live_id]) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ty_list_type_at] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[]]);;
