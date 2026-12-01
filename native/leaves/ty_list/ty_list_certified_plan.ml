(* Each operand extends a certified reservation log over the original
   table. Preserve its certificates through both counted loops. *)

needs "native/leaves/ty_list/ty_list_plan_loop.ml";;
needs "native/leaves/ty_list/ty_list_operand_reservation.ml";;

let TY_LIST_CERTIFIES_LOG_KEEP = prove
 (`!extra st u old ok log.
      ty_list_commit_geometry st /\ tisa_keeps ty_list_scratch_decls st u /\
      old <= val(tisa_len st 0) DIV 16
      ==> (ty_list_certifies_log u old ok log extra <=> ty_list_certifies_log st old ok log extra)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ty_list_certifies_log] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[TY_LIST_TYPED_INSERT_KEEP]);;

let TY_LIST_PROCESSED_ALLOWED = prove
 (`!st ok done.
      done <= ty_list_length st /\ (!j. j < ty_list_length st ==> ok(ty_list_type_at st j))
      ==> ALL ok (ty_list_processed st done)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_EL; ty_list_processed; LENGTH_LIST_OF_SEQ] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let ty_list_plan_certified = new_definition
 `ty_list_plan_certified initial old log ok xs done st <=>
    ty_list_plan_progress initial old log xs done st /\
    !added. ty_list_reservation_plan st old (APPEND log added)
            ==> ty_list_certifies_log initial old ok log added`;;

let TY_LIST_PLAN_CERTIFIED_VIEW = prove
 (`!initial old log ok xs done v u. tregs u 0 = tregs v 0 /\ tmem u = tmem v
      ==> (ty_list_plan_certified initial old log ok xs done u <=>
           ty_list_plan_certified initial old log ok xs done v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`initial:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `xs:int64 list`;
                `done:num`; `v:tisa_state`; `u:tisa_state`] TY_LIST_PLAN_PROGRESS_VIEW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!l:((int64#int64)#num)list.
        ty_list_reservation_plan u old l <=> ty_list_reservation_plan v old l` ASSUME_TAC THENL
   [X_GEN_TAC `l:((int64#int64)#num)list` THEN
    ACCEPT_TAC(CONJUNCT1(MP
      (SPECL [`v:tisa_state`; `u:tisa_state`; `old:num`; `l:((int64#int64)#num)list`]
        TY_LIST_RESERVATION_SAME_VIEW) (ASSUME `tregs u 0 = tregs v 0 /\ tmem u = tmem v`)));
    ASM_REWRITE_TAC[ty_list_plan_certified]]);;

let TY_LIST_PLAN_CERTIFIED_SETREG = prove
 (`!initial old log ok xs done st r w. ~(r = 0)
      ==> (ty_list_plan_certified initial old log ok xs done (tisa_setreg r w st) <=>
           ty_list_plan_certified initial old log ok xs done st)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC TY_LIST_PLAN_CERTIFIED_VIEW THEN
  ASM_SIMP_TAC[TISA_TREGS_SETREG; TISA_TMEM_SETREG; EQ_SYM_EQ]);;

let TY_LIST_PLAN_CERTIFIED_START = prove
 (`!st old log ok xs.
      ty_list_reservation_plan st old log /\
      ty_list_chain xs (old + LENGTH log) (ty_list_row_key st old log) (val(ty_list_word st 7 64))
      ==> ty_list_plan_certified st old log ok xs 0 st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ty_list_plan_certified] THEN
  ASM_SIMP_TAC[TY_LIST_PLAN_PROGRESS_START] THEN
  X_GEN_TAC `added:((int64#int64)#num)list` THEN DISCH_TAC THEN
  SUBGOAL_THEN `APPEND (log:((int64#int64)#num)list) added = log` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`st:tisa_state`; `old:num`; `APPEND (log:((int64#int64)#num)list) added`;
                         `log:((int64#int64)#num)list`] TY_LIST_RESERVATION_UNIQUE) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`log:((int64#int64)#num)list`; `added:((int64#int64)#num)list`;
                   `[]:((int64#int64)#num)list`] APPEND_LCANCEL) THEN ASM_REWRITE_TAC[APPEND_NIL] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ty_list_certifies_log]]);;

let TY_LIST_PLAN_CERTIFIED_ADVANCE_WP = prove
 (`!initial old log ok xs done st.
      ty_list_plan_inputs initial old /\ ty_list_reservation_plan initial old log /\
      ty_list_plan_certified initial old log ok xs done st /\ ALL ok xs /\
      (!i. i < ty_list_length initial ==> ok(ty_list_type_at initial i)) /\
      ty_list_operand_position st = done /\ done < ty_list_length initial
      ==> tisa_wp ty_list_plan_operand
           (\u. ty_list_plan_certified initial old log ok xs (SUC done) u /\ tregs u 1 = tregs st 1)
           (\k u. k = 2 /\ tisa_keeps ty_list_scratch_decls initial u) st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_plan_certified] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`initial:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `xs:int64 list`;
                `done:num`; `st:tisa_state`] TY_LIST_PLAN_ADVANCE_WP) THEN
  ASM_REWRITE_TAC[tisa_wp; tisa_rwp] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `u:tisa_state` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    let q = MP (SPEC `u:tisa_state` th) (ASSUME `tisa_exec ty_list_plan_operand st = TCont u`) in
    CONJUNCTS_THEN ASSUME_TAC q) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[ty_list_plan_progress] o check (fun th ->
    fst(strip_comb(concl th)) = `ty_list_plan_progress` && rand(concl th) = `st:tisa_state`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `added:((int64#int64)#num)list` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`initial:tisa_state`; `st:tisa_state`; `old:num`] TY_LIST_PLAN_INPUTS_KEEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`initial:tisa_state`; `st:tisa_state`] TY_LIST_PLAN_HEADER_INTERVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty_list_operand_readable st /\
                ty_list_operand_type st = ty_list_type_at initial (ty_list_length initial - 1 - done)`
    STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`st:tisa_state`; `old:num`] TY_LIST_PLAN_OPERAND_AT) THEN
    ASM_SIMP_TAC[ARITH_RULE `j < n ==> n - 1 - j < n`]; ALL_TAC] THEN
  SUBGOAL_THEN `ALL ok (APPEND (ty_list_processed initial done) (xs:int64 list)) /\ ok (ty_list_operand_type st)`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ALL_APPEND] THEN ASM_SIMP_TAC[TY_LIST_PROCESSED_ALLOWED;
       ARITH_RULE `d < n ==> d <= n /\ n - 1 - d < n`] THEN ASM_MESON_TAC[LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `tisa_frame_sep ty_list_scratch_decls st /\ ty_list_input_apart st 0 /\
                ty_list_commit_geometry initial /\ old <= val(tisa_len initial 0) DIV 16` STRIP_ASSUME_TAC THENL
   [STRIP_ASSUME_TAC(REWRITE_RULE[ty_list_plan_inputs] (ASSUME `ty_list_plan_inputs st old`)) THEN
    MP_TAC(REWRITE_RULE[ty_list_reservation_plan]
      (ASSUME `ty_list_reservation_plan initial old (log:((int64#int64)#num)list)`)) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `APPEND (log:((int64#int64)#num)list) added`;
                `APPEND (ty_list_processed initial done) (xs:int64 list)`; `ok:int64->bool`]
                TY_LIST_PLAN_OPERAND_CERTIFIED_WP) THEN
  ASM_REWRITE_TAC[tisa_wp; TISA_RWP_CONT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `extra:((int64#int64)#num)list` STRIP_ASSUME_TAC))) THEN
  X_GEN_TAC `final:((int64#int64)#num)list` THEN DISCH_TAC THEN
  SUBGOAL_THEN `final:((int64#int64)#num)list = APPEND added extra` SUBST1_TAC THENL
   [MATCH_MP_TAC (fst(EQ_IMP_RULE(ISPECL [`log:((int64#int64)#num)list`; `final:((int64#int64)#num)list`;
                                         `APPEND (added:((int64#int64)#num)list) extra`] APPEND_LCANCEL))) THEN
    MATCH_MP_TAC (SPECL [`u:tisa_state`; `old:num`; `APPEND (log:((int64#int64)#num)list) final`;
                         `APPEND (log:((int64#int64)#num)list) (APPEND added extra)`] TY_LIST_RESERVATION_UNIQUE) THEN
    ASM_REWRITE_TAC[APPEND_ASSOC];
    REWRITE_TAC[TY_LIST_CERTIFIES_LOG_APPEND] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[];
      MP_TAC(SPECL [`extra:((int64#int64)#num)list`; `initial:tisa_state`; `st:tisa_state`; `old:num`;
                    `ok:int64->bool`; `APPEND (log:((int64#int64)#num)list) added`] TY_LIST_CERTIFIES_LOG_KEEP) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]]]);;

let TY_LIST_PLAN_CERTIFIED_ITEMS_WP = prove
 (`!initial old log ok xs st start count.
      ty_list_plan_inputs initial old /\ ty_list_reservation_plan initial old log /\
      ty_list_plan_certified initial old log ok xs start st /\ ALL ok xs /\
      (!i. i < ty_list_length initial ==> ok(ty_list_type_at initial i)) /\
      start = 2147483648 * val(tregs st 1) /\ count = val(tregs st 4) /\
      count <= 2147483648 /\ start + count <= ty_list_length initial
      ==> tisa_wp (TCountLoop 3 4 2147483648 ty_list_plan_operand)
           (ty_list_plan_certified initial old log ok xs (start + count))
           (\k u. k = 2 /\ tisa_keeps ty_list_scratch_decls initial u) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL [`ty_list_plan_operand`; `ty_list_plan_certified initial old log ok xs`;
     `\k u. k = 2 /\ tisa_keeps ty_list_scratch_decls initial u`;
     `ty_list_length initial`; `st:tisa_state`; `start:num`; `count:num`] TY_LIST_OPERAND_LOOP_WP) THEN
  ASM_SIMP_TAC[TY_LIST_PLAN_CERTIFIED_SETREG; ARITH_RULE `~(3 = 0)`] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TY_LIST_PLAN_CERTIFIED_ADVANCE_WP THEN ASM_REWRITE_TAC[]);;

let TY_LIST_PLAN_CERTIFIED_CHUNK_WP = prove
 (`!initial old log ok xs st j.
      ty_list_plan_inputs initial old /\ ty_list_reservation_plan initial old log /\ ALL ok xs /\
      (!i. i < ty_list_length initial ==> ok(ty_list_type_at initial i)) /\
      tregs st 1 = word j /\ 2147483648 * j <= ty_list_length initial /\
      ty_list_plan_certified initial old log ok xs (2147483648 * j) st
      ==> tisa_wp ty_list_plan_chunk
           (ty_list_plan_certified initial old log ok xs (MIN (ty_list_length initial) (2147483648 * (j + 1))))
           (\k u. k = 2 /\ tisa_keeps ty_list_scratch_decls initial u) st`,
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
   [ASM_MESON_TAC[ty_list_plan_certified; ty_list_plan_progress; ty_list_reservation_plan; TY_LIST_PLAN_HEADER_INTERVAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `start + count = MIN n (2147483648 * (j + 1))` (fun th -> REWRITE_TAC[GSYM th]) THENL
   [MP_TAC (SPECL [`n:num`; `j:num`] TY_LIST_PLAN_CHUNK_END) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[tisa_wp; TY_LIST_PLAN_CHUNK_BLOCKS; TISA_RWP_THEN] THEN BETA_TAC THEN REWRITE_TAC[GSYM tisa_wp] THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. (!r. r < 4 ==> tregs u r = tregs st r) /\ tmem u = tmem st /\ tregs u 4 = word count` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:tisa_state` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ty_list_plan_certified initial old log ok xs start u` ASSUME_TAC THENL
     [MP_TAC(SPECL [`initial:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `ok:int64->bool`; `xs:int64 list`;
                    `start:num`; `st:tisa_state`; `u:tisa_state`] TY_LIST_PLAN_CERTIFIED_VIEW) THEN
      ASM_SIMP_TAC[ARITH_RULE `0 < 4`]; ALL_TAC] THEN
    MATCH_MP_TAC (SPECL [`initial:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `ok:int64->bool`; `xs:int64 list`;
                         `u:tisa_state`; `start:num`; `count:num`] TY_LIST_PLAN_CERTIFIED_ITEMS_WP) THEN
    ASM_SIMP_TAC[ARITH_RULE `1 < 4`];
    MP_TAC(SPEC `st:tisa_state` TY_LIST_PLAN_CHUNK_SETUP_WP) THEN
    ASM_REWRITE_TAC[GSYM ty_list_length]]);;

let TY_LIST_PLAN_CERTIFIED_ALL_WP = prove
 (`!st old log ok xs.
      ty_list_plan_inputs st old /\ ty_list_reservation_plan st old log /\ ALL ok xs /\
      (!i. i < ty_list_length st ==> ok(ty_list_type_at st i)) /\
      ty_list_chain xs (old + LENGTH log) (ty_list_row_key st old log) (val(ty_list_word st 7 64))
      ==> tisa_wp ty_list_plan_all
           (ty_list_plan_certified st old log ok xs (ty_list_length st))
           (\k u. k = 2 /\ tisa_keeps ty_list_scratch_decls st u) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `n = ty_list_length st` THEN
  ABBREV_TAC `q = n DIV 2147483648 + 1` THEN
  SUBGOAL_THEN `8 * n < 2 EXP 64` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_plan_inputs] o
                  check (fun th -> concl th = `ty_list_plan_inputs st old`)) THEN
    MP_TAC(ISPEC `tisa_len st 6:int64` VAL_BOUND_64) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` TY_LIST_PLAN_CHUNK_COUNT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word q:int64) = q /\ ty_list_commit_geometry st` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN ASM_ARITH_TAC;
     ASM_MESON_TAC[ty_list_reservation_plan]]; ALL_TAC] THEN
  REWRITE_TAC[tisa_wp; TY_LIST_PLAN_ALL_BLOCKS; TISA_RWP_THEN] THEN BETA_TAC THEN REWRITE_TAC[GSYM tisa_wp] THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. tregs u 0 = tregs st 0 /\ tmem u = tmem st /\ tregs u 2 = word q` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `u:tisa_state` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ty_list_plan_certified st old log ok xs 0 u` ASSUME_TAC THENL
     [MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `ok:int64->bool`; `xs:int64 list`;
                    `0`; `st:tisa_state`; `u:tisa_state`] TY_LIST_PLAN_CERTIFIED_VIEW) THEN
      ASM_SIMP_TAC[TY_LIST_PLAN_CERTIFIED_START]; ALL_TAC] THEN
    MATCH_MP_TAC TISA_WP_COUNT_LOOP THEN
    EXISTS_TAC `\N j v. N = (q:num) /\
                ty_list_plan_certified st old log ok xs (MIN n (2147483648 * j)) v` THEN
    BETA_TAC THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `~(2147483648 < q)` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[ARITH_RULE `MIN n (2147483648 * 0) = 0`];
      MAP_EVERY X_GEN_TAC [`N:num`; `j:num`; `v:tisa_state`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `2147483648 * j <= n` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `N:num = q` THEN DISCH_THEN SUBST_ALL_TAC THEN
      SUBGOAL_THEN `MIN n (2147483648 * j) = 2147483648 * j` SUBST_ALL_TAC THENL
       [REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC (SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `ok:int64->bool`; `xs:int64 list`;
                     `tisa_setreg 1 (word j) v`; `j:num`] TY_LIST_PLAN_CERTIFIED_CHUNK_WP) THEN
      ASM_SIMP_TAC[TISA_TREGS_SETREG; TY_LIST_PLAN_CERTIFIED_SETREG; ARITH_RULE `~(1 = 0)`; ETA_AX];
      MAP_EVERY X_GEN_TAC [`N:num`; `v:tisa_state`] THEN STRIP_TAC THEN
      UNDISCH_TAC `N:num = q` THEN DISCH_THEN SUBST_ALL_TAC THEN
      SUBGOAL_THEN `MIN n (2147483648 * q) = n` SUBST_ALL_TAC THENL
       [ASM_REWRITE_TAC[MIN]; ALL_TAC] THEN
      ASM_SIMP_TAC[TY_LIST_PLAN_CERTIFIED_SETREG; ARITH_RULE `~(1 = 0)`]];
    MESON_TAC[];
    MP_TAC(SPEC `st:tisa_state` TY_LIST_PLAN_CHUNKS_WP) THEN ASM_REWRITE_TAC[GSYM ty_list_length]]);;
