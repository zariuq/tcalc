(* Each completed iteration extends the suffix represented by the tail row. *)

needs "native/leaves/ty_list/ty_list_plan_all.ml";;

let ty_list_length = new_definition
 `ty_list_length st = val(ty_list_word st 7 8)`;;

let ty_list_operand_at = new_definition
 `ty_list_operand_at st j = ty_list_word st 6 (8 * (val(ty_list_word st 7 0) + j))`;;

let ty_list_type_at = new_definition
 `ty_list_type_at st j = ty_list_word st 3 (8 * val(ty_list_operand_at st j))`;;

let ty_list_plan_inputs = new_definition
 `ty_list_plan_inputs st old <=>
    tisa_frame_sep ty_list_scratch_decls st /\
    ty_list_input_apart st 0 /\ ty_list_input_apart st 3 /\ ty_list_input_apart st 6 /\
    8 * (val(ty_list_word st 7 0) + ty_list_length st) <= val(tisa_len st 6) /\
    (!j. j < ty_list_length st
         ==> 8 * val(ty_list_operand_at st j) + 8 <= val(tisa_len st 3) /\
             val(ty_list_type_at st j) < old)`;;

let TY_LIST_PLAN_READABLE_REGIONS = prove
 (`tisa_readable ty_list_scratch_decls 0 /\
   tisa_readable ty_list_scratch_decls 3 /\
   tisa_readable ty_list_scratch_decls 6`,
  REWRITE_TAC[tisa_readable; ty_list_scratch_decls; LENGTH] THEN
  CONV_TAC(TOP_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[FST] THEN CONV_TAC NUM_REDUCE_CONV);;

let TY_LIST_PLAN_HEADER_INTERVAL = prove
 (`!st u. ty_list_plan_header st u
      ==> ty_list_word u 7 0 = ty_list_word st 7 0 /\ ty_list_length u = ty_list_length st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_plan_header; ty_list_length] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let TY_LIST_INPUT_APART_KEEP = prove
 (`!st u r. tisa_frame_sep ty_list_scratch_decls st /\
               tisa_keeps ty_list_scratch_decls st u /\ tisa_readable ty_list_scratch_decls r
      ==> (ty_list_input_apart u r <=> ty_list_input_apart st r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ty_list_scratch_decls`; `st:tisa_state`; `u:tisa_state`; `r:num`]
              TISA_KEEPS_REGIONS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ty_list_scratch_decls`; `st:tisa_state`; `u:tisa_state`]
              TISA_KEEPS_WRITABLE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ty_list_input_apart]);;

let TY_LIST_PLAN_INPUTS_KEEP = prove
 (`!st u old. ty_list_plan_inputs st old /\ tisa_keeps ty_list_scratch_decls st u /\
                 ty_list_plan_header st u
      ==> ty_list_plan_inputs u old /\
          (!j. j < ty_list_length st ==> ty_list_type_at u j = ty_list_type_at st j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_plan_inputs] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `u:tisa_state`] TY_LIST_PLAN_HEADER_INTERVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC TY_LIST_PLAN_READABLE_REGIONS THEN
  MP_TAC(SPECL [`ty_list_scratch_decls`; `st:tisa_state`; `u:tisa_state`] TISA_KEEPS_WRITABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun r ->
    MP_TAC(SPECL [`ty_list_scratch_decls`; `st:tisa_state`; `u:tisa_state`; r] TISA_KEEPS_REGIONS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(SPECL [`st:tisa_state`; `u:tisa_state`; r] TY_LIST_INPUT_APART_KEEP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC) [`0`; `3`; `6`] THEN
  SUBGOAL_THEN `!j. j < ty_list_length st
      ==> ty_list_operand_at u j = ty_list_operand_at st j /\ ty_list_type_at u j = ty_list_type_at st j` ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ty_list_operand_at u j = ty_list_operand_at st j` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ty_list_operand_at] THEN MATCH_MP_TAC TY_LIST_INPUT_WORD_KEEP THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[ty_list_type_at] THEN MATCH_MP_TAC TY_LIST_INPUT_WORD_KEEP THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]];
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]]);;

let TY_LIST_PLAN_OPERAND_AT = prove
 (`!st old. ty_list_plan_inputs st old /\ ty_list_operand_position st < ty_list_length st
      ==> ty_list_operand_readable st /\
          ty_list_operand_type st =
            ty_list_type_at st (ty_list_length st - 1 - ty_list_operand_position st)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_plan_inputs] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ty_list_operand_id st = ty_list_operand_at st (ty_list_length st - 1 - ty_list_operand_position st)`
   ASSUME_TAC THENL
   [REWRITE_TAC[ty_list_operand_id; ty_list_operand_index; ty_list_operand_at; ty_list_length]; ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_length st - 1 - ty_list_operand_position st < ty_list_length st` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_ASSUME_TAC TY_LIST_PLAN_READABLE_REGIONS THEN
  SUBGOAL_THEN `val(tisa_base st 3) + val(tisa_len st 3) < 2 EXP 64 /\
                val(tisa_base st 6) + val(tisa_len st 6) < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[TISA_SEP_BOUND]; ALL_TAC] THEN
  ASM_SIMP_TAC[ty_list_operand_readable; ty_list_operand_type; ty_list_type_at; GSYM ty_list_length] THEN
  ASM_MESON_TAC[]);;

let ty_list_processed = new_definition
 `ty_list_processed st done =
    list_of_seq (\i. ty_list_type_at st (ty_list_length st - done + i)) done`;;

let TY_LIST_PROCESSED_ZERO = prove
 (`!st. ty_list_processed st 0 = []`,
  REWRITE_TAC[ty_list_processed; LIST_OF_SEQ]);;

let TY_LIST_PROCESSED_STEP = prove
 (`!st done. done < ty_list_length st
      ==> ty_list_processed st (SUC done) =
          CONS (ty_list_type_at st (ty_list_length st - 1 - done)) (ty_list_processed st done)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ty_list_processed; LIST_OF_SEQ; o_DEF; ADD_CLAUSES] THEN BETA_TAC THEN
  REWRITE_TAC[CONS_11] THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN ASM_ARITH_TAC;
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    GEN_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC]);;

let ty_list_plan_progress = new_definition
 `ty_list_plan_progress initial old log xs done st <=>
    ty_list_plan_header initial st /\ tisa_keeps ty_list_scratch_decls initial st /\
    ?added. LENGTH added <= done /\ ty_list_reservation_plan st old (APPEND log added) /\
      ty_list_chain (APPEND (ty_list_processed initial done) xs)
        (old + LENGTH(APPEND log added)) (ty_list_row_key st old (APPEND log added))
        (val(ty_list_word st 7 64))`;;

let TY_LIST_PLAN_PROGRESS_VIEW = prove
 (`!initial old log xs done v u. tregs u 0 = tregs v 0 /\ tmem u = tmem v
      ==> (ty_list_plan_progress initial old log xs done u <=>
           ty_list_plan_progress initial old log xs done v)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  let same = CONJ (ASSUME `tregs u 0 = tregs v 0`) (ASSUME `tmem u = tmem v`) in
  STRIP_ASSUME_TAC(MATCH_MP TISA_SAME_VIEW same) THEN
  ASSUME_TAC(MP (SPECL [`initial:tisa_state`; `v:tisa_state`; `u:tisa_state`]
                      TY_LIST_PLAN_HEADER_VIEW) same) THEN
  SUBGOAL_THEN `!r i. ty_list_word u r i = ty_list_word v r i` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ty_list_word]; ALL_TAC] THEN
  SUBGOAL_THEN `!l:((int64#int64)#num)list. ty_list_row_key u old l = ty_list_row_key v old l`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; ty_list_row_key]; ALL_TAC] THEN
  SUBGOAL_THEN `!l:((int64#int64)#num)list.
                   ty_list_reservation_plan u old l <=> ty_list_reservation_plan v old l` ASSUME_TAC THENL
   [X_GEN_TAC `l:((int64#int64)#num)list` THEN
    ACCEPT_TAC(CONJUNCT1(MP
      (SPECL [`v:tisa_state`; `u:tisa_state`; `old:num`; `l:((int64#int64)#num)list`]
        TY_LIST_RESERVATION_SAME_VIEW) same)); ALL_TAC] THEN
  ASM_REWRITE_TAC[ty_list_plan_progress; tisa_keeps]);;

let TY_LIST_PLAN_PROGRESS_SETREG = prove
 (`!initial old log xs done st r v. ~(r = 0)
      ==> (ty_list_plan_progress initial old log xs done (tisa_setreg r v st) <=>
           ty_list_plan_progress initial old log xs done st)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC TY_LIST_PLAN_PROGRESS_VIEW THEN
  ASM_SIMP_TAC[TISA_TREGS_SETREG; TISA_TMEM_SETREG; EQ_SYM_EQ]);;

let TY_LIST_PLAN_PROGRESS_START = prove
 (`!st old log xs. ty_list_reservation_plan st old log /\
      ty_list_chain xs (old + LENGTH log) (ty_list_row_key st old log) (val(ty_list_word st 7 64))
      ==> ty_list_plan_progress st old log xs 0 st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ty_list_plan_progress; ty_list_plan_header; TISA_KEEPS_REFL; TY_LIST_PROCESSED_ZERO; APPEND] THEN
  EXISTS_TAC `[]:((int64#int64)#num)list` THEN ASM_REWRITE_TAC[APPEND_NIL; LENGTH; LE_REFL]);;

let TY_LIST_PLAN_ADVANCE_WP = prove
 (`!initial old log xs done st.
      ty_list_plan_inputs initial old /\ ty_list_plan_progress initial old log xs done st /\
      ty_list_operand_position st = done /\ done < ty_list_length initial
      ==> tisa_wp ty_list_plan_operand
           (\u. ty_list_plan_progress initial old log xs (SUC done) u /\ tregs u 1 = tregs st 1)
           (\k u. k = 2 /\ tisa_keeps ty_list_scratch_decls initial u) st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_plan_progress] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`initial:tisa_state`; `st:tisa_state`; `old:num`] TY_LIST_PLAN_INPUTS_KEEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`initial:tisa_state`; `st:tisa_state`] TY_LIST_PLAN_HEADER_INTERVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty_list_operand_readable st /\
                ty_list_operand_type st = ty_list_type_at initial (ty_list_length initial - 1 - done)`
    STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`st:tisa_state`; `old:num`] TY_LIST_PLAN_OPERAND_AT) THEN
    ASM_SIMP_TAC[ARITH_RULE `j < n ==> n - 1 - j < n`]; ALL_TAC] THEN
  SUBGOAL_THEN `tisa_frame_sep ty_list_scratch_decls initial /\ tisa_frame_sep ty_list_scratch_decls st /\
                ty_list_input_apart st 0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_plan_inputs]; ALL_TAC] THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`;
                `APPEND (log:((int64#int64)#num)list) added`;
                `APPEND (ty_list_processed initial done) (xs:int64 list)`]
              TY_LIST_PLAN_OPERAND_CHAIN_WP) THEN
  ASM_REWRITE_TAC[tisa_wp; tisa_rwp] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN CONJ_TAC THENL
   [X_GEN_TAC `u:tisa_state` THEN DISCH_TAC THEN
    SUBGOAL_THEN `tregs u 1 = tregs st 1` ASSUME_TAC THENL
     [MP_TAC(SPECL [`1`; `st:tisa_state`] TY_LIST_PLAN_OPERAND_REGISTER_FRAME) THEN
      ASM_REWRITE_TAC[tisa_state_of; ARITH_RULE `1 < 5`]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:tisa_state` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ty_list_chain`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `more:((int64#int64)#num)list` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `ty_list_plan_header initial u /\ tisa_keeps ty_list_scratch_decls initial u` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[TY_LIST_PLAN_HEADER_TRANS; TISA_KEEPS_TRANS]; ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH(APPEND (added:((int64#int64)#num)list) more) <= SUC done` ASSUME_TAC THENL
     [REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[TY_LIST_PROCESSED_STEP; APPEND] THEN
    EXISTS_TAC `APPEND (added:((int64#int64)#num)list) more` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
      `ty_list_operand_type st = ty_list_type_at initial (ty_list_length initial - 1 - done)`]) THEN
    ASM_REWRITE_TAC[APPEND_ASSOC];
    X_GEN_TAC `k:num` THEN X_GEN_TAC `u:tisa_state` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; `u:tisa_state`] o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `TStop`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[TISA_KEEPS_TRANS]]);;

(* Retain the absolute position at the loop boundary. A client supplies the
   one-operand transition and its failure postcondition. *)
let TY_LIST_OPERAND_LOOP_WP = prove
 (`!body prefix_ok (R:num->tisa_state->bool) n st start count.
      prefix_ok start st /\
      start = 2147483648 * val(tregs st 1) /\ count = val(tregs st 4) /\
      count <= 2147483648 /\ start + count <= n /\
      (!d u w. prefix_ok d (tisa_setreg 3 w u) <=> prefix_ok d u) /\
      (!d u. prefix_ok d u /\ ty_list_operand_position u = d /\ d < n
             ==> tisa_wp body (\v. prefix_ok (SUC d) v /\ tregs v 1 = tregs u 1) R u)
      ==> tisa_wp (TCountLoop 3 4 2147483648 body) (prefix_ok (start + count)) R st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(2147483648 < val(tregs st 4))` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC TISA_WP_COUNT_LOOP THEN
  EXISTS_TAC `\N j u. N = (count:num) /\ tregs u 1 = tregs st 1 /\
                    (prefix_ok:num->tisa_state->bool) (start + j) u` THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_TAC THEN CONJ_TAC THENL
     [ACCEPT_TAC(SYM(ASSUME `count = val(tregs st 4)`));
      REWRITE_TAC[ADD_CLAUSES] THEN ACCEPT_TAC(ASSUME `(prefix_ok:num->tisa_state->bool) start st`)];
    MAP_EVERY X_GEN_TAC [`N:num`; `j:num`; `s0:tisa_state`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `val(word j:int64) = j` ASSUME_TAC THENL
     [MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ty_list_operand_position (tisa_setreg 3 (word j) s0) = start + j` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ty_list_operand_position; TISA_TREGS_SETREG;
                      ARITH_RULE `~(1 = 3) /\ 2 EXP 31 = 2147483648`]; ALL_TAC] THEN
    MATCH_MP_TAC TISA_WP_MONO THEN
    EXISTS_TAC `\u. (prefix_ok:num->tisa_state->bool) (SUC(start + j)) u /\
                     tregs u 1 = tregs (tisa_setreg 3 (word j) s0) 1` THEN
    EXISTS_TAC `R:num->tisa_state->bool` THEN
    BETA_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[TISA_TREGS_SETREG; ARITH_RULE `~(1 = 3) /\ SUC(a + b) = a + (b + 1)`];
      MESON_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o SPECL [`start + j:num`; `tisa_setreg 3 (word j) s0`] o
        check (fun th -> can (find_term ((=) `tisa_wp`)) (concl th))) THEN
      ASM_SIMP_TAC[] THEN ASM_ARITH_TAC];
    MAP_EVERY X_GEN_TAC [`N:num`; `s:tisa_state`] THEN STRIP_TAC THEN
    UNDISCH_TAC `N:num = count` THEN DISCH_THEN SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ASSUME `(prefix_ok:num->tisa_state->bool) (start + count) s`) THEN ASM_REWRITE_TAC[]]);;

let TY_LIST_PLAN_ITEMS_WP = prove
 (`!initial old log xs st start count.
      ty_list_plan_inputs initial old /\ ty_list_plan_progress initial old log xs start st /\
      start = 2147483648 * val(tregs st 1) /\ count = val(tregs st 4) /\
      count <= 2147483648 /\ start + count <= ty_list_length initial
      ==> tisa_wp (TCountLoop 3 4 2147483648 ty_list_plan_operand)
           (ty_list_plan_progress initial old log xs (start + count))
           (\k u. k = 2 /\ tisa_keeps ty_list_scratch_decls initial u) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL [`ty_list_plan_operand`; `ty_list_plan_progress initial old log xs`;
     `\k u. k = 2 /\ tisa_keeps ty_list_scratch_decls initial u`;
     `ty_list_length initial`; `st:tisa_state`; `start:num`; `count:num`] TY_LIST_OPERAND_LOOP_WP) THEN
  ASM_SIMP_TAC[TY_LIST_PLAN_PROGRESS_SETREG; ARITH_RULE `~(3 = 0)`] THEN
  ASM_MESON_TAC[TY_LIST_PLAN_ADVANCE_WP]);;

let TY_LIST_PLAN_CHUNK_END = prove
 (`!n j. 2147483648 * j <= n
      ==> 2147483648 * j + MIN 2147483648 (n - 2147483648 * j) =
          MIN n (2147483648 * (j + 1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MIN] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

let TY_LIST_PLAN_CHUNK_WP = prove
 (`!initial old log xs st j.
      ty_list_plan_inputs initial old /\ tregs st 1 = word j /\ 2147483648 * j <= ty_list_length initial /\
      ty_list_plan_progress initial old log xs (2147483648 * j) st
      ==> tisa_wp ty_list_plan_chunk
           (ty_list_plan_progress initial old log xs (MIN (ty_list_length initial) (2147483648 * (j + 1))))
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
   [ASM_MESON_TAC[ty_list_plan_progress; ty_list_reservation_plan; TY_LIST_PLAN_HEADER_INTERVAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `start + count = MIN n (2147483648 * (j + 1))` (fun th -> REWRITE_TAC[GSYM th]) THENL
   [MP_TAC (SPECL [`n:num`; `j:num`] TY_LIST_PLAN_CHUNK_END) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[tisa_wp; TY_LIST_PLAN_CHUNK_BLOCKS; TISA_RWP_THEN] THEN BETA_TAC THEN REWRITE_TAC[GSYM tisa_wp] THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. (!r. r < 4 ==> tregs u r = tregs st r) /\ tmem u = tmem st /\ tregs u 4 = word count` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:tisa_state` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ty_list_plan_progress initial old log xs start u` ASSUME_TAC THENL
     [MP_TAC(SPECL [`initial:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `xs:int64 list`;
                    `start:num`; `st:tisa_state`; `u:tisa_state`] TY_LIST_PLAN_PROGRESS_VIEW) THEN
      ASM_SIMP_TAC[ARITH_RULE `0 < 4`]; ALL_TAC] THEN
    MATCH_MP_TAC (SPECL [`initial:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `xs:int64 list`;
                         `u:tisa_state`; `start:num`; `count:num`] TY_LIST_PLAN_ITEMS_WP) THEN
    ASM_SIMP_TAC[ARITH_RULE `1 < 4`];
    MP_TAC(SPEC `st:tisa_state` TY_LIST_PLAN_CHUNK_SETUP_WP) THEN
    ASM_REWRITE_TAC[GSYM ty_list_length]]);;

let TY_LIST_PLAN_CHUNK_COUNT = prove
 (`!n. 8 * n < 2 EXP 64
       ==> n DIV 2147483648 + 1 <= 2147483648 /\
           n <= 2147483648 * (n DIV 2147483648 + 1) /\
           (!j. j < n DIV 2147483648 + 1 ==> 2147483648 * j <= n)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `2147483648`] DIVISION) THEN
  REWRITE_TAC[ARITH_RULE `~(2147483648 = 0)`] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_ARITH_TAC);;

let TY_LIST_PLAN_ALL_WP = prove
 (`!st old log xs.
      ty_list_plan_inputs st old /\ ty_list_reservation_plan st old log /\
      ty_list_chain xs (old + LENGTH log) (ty_list_row_key st old log) (val(ty_list_word st 7 64))
      ==> tisa_wp ty_list_plan_all
           (ty_list_plan_progress st old log xs (ty_list_length st))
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
    SUBGOAL_THEN `ty_list_plan_progress st old log xs 0 u` ASSUME_TAC THENL
     [MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `xs:int64 list`;
                    `0`; `st:tisa_state`; `u:tisa_state`] TY_LIST_PLAN_PROGRESS_VIEW) THEN
      ASM_SIMP_TAC[TY_LIST_PLAN_PROGRESS_START]; ALL_TAC] THEN
    MATCH_MP_TAC TISA_WP_COUNT_LOOP THEN
    EXISTS_TAC `\N j v. N = (q:num) /\
                ty_list_plan_progress st old log xs (MIN n (2147483648 * j)) v` THEN
    BETA_TAC THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `~(2147483648 < q)` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[ARITH_RULE `MIN n (2147483648 * 0) = 0`];
      MAP_EVERY X_GEN_TAC [`N:num`; `j:num`; `v:tisa_state`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `2147483648 * j <= n` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `N:num = q` THEN DISCH_THEN SUBST_ALL_TAC THEN
      SUBGOAL_THEN `MIN n (2147483648 * j) = 2147483648 * j` SUBST_ALL_TAC THENL
       [REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC (SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `xs:int64 list`;
                     `tisa_setreg 1 (word j) v`; `j:num`] TY_LIST_PLAN_CHUNK_WP) THEN
      ASM_SIMP_TAC[TISA_TREGS_SETREG; TY_LIST_PLAN_PROGRESS_SETREG; ARITH_RULE `~(1 = 0)`; ETA_AX];
      MAP_EVERY X_GEN_TAC [`N:num`; `v:tisa_state`] THEN STRIP_TAC THEN
      UNDISCH_TAC `N:num = q` THEN DISCH_THEN SUBST_ALL_TAC THEN
      SUBGOAL_THEN `MIN n (2147483648 * q) = n` SUBST_ALL_TAC THENL
       [ASM_REWRITE_TAC[MIN]; ALL_TAC] THEN
      ASM_SIMP_TAC[TY_LIST_PLAN_PROGRESS_SETREG; ARITH_RULE `~(1 = 0)`]];
    MESON_TAC[];
    MP_TAC(SPEC `st:tisa_state` TY_LIST_PLAN_CHUNKS_WP) THEN ASM_REWRITE_TAC[GSYM ty_list_length]]);;

let TY_LIST_PLAN_PROCESSED_ALL = prove
 (`!st. ty_list_processed st (ty_list_length st) =
        list_of_seq (ty_list_type_at st) (ty_list_length st)`,
  REWRITE_TAC[ty_list_processed; SUB_REFL; ADD_CLAUSES; ETA_AX]);;
