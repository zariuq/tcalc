(* From the empty-list search to a reservation log for the complete list. *)

needs "native/leaves/ty_list/ty_list_plan_loop.ml";;

let ty_list_tail_values = new_definition
 `ty_list_tail_values st = list_of_seq (ty_list_type_at st) (ty_list_length st)`;;

let ty_list_reserved_list = new_definition
 `ty_list_reserved_list st old u <=>
    ?log. ty_list_reservation_plan u old log /\
          ty_list_chain (ty_list_tail_values st) (old + LENGTH log)
            (ty_list_row_key u old log) (val(ty_list_word u 7 64))`;;

let TY_LIST_RESERVED_LIST_EQ = prove
 (`!st u old. ty_list_tail_values u = ty_list_tail_values st
        ==> ty_list_reserved_list u old = ty_list_reserved_list st old`,
  SIMP_TAC[FUN_EQ_THM; ty_list_reserved_list]);;

let TY_LIST_PLAN_FROM_EMPTY_WP = prove
 (`!st old log.
      ty_list_plan_inputs st old /\ ty_list_reservation_plan st old log /\
      ty_list_chain [] (old + LENGTH log) (ty_list_row_key st old log) (val(ty_list_word st 7 64))
      ==> tisa_wp ty_list_plan_all (ty_list_reserved_list st old) (\k u. k = 2) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `ty_list_plan_progress st old log [] (ty_list_length st)` THEN
  EXISTS_TAC `\k:num u:tisa_state. k = 2 /\ tisa_keeps ty_list_scratch_decls st u` THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ty_list_plan_progress; ty_list_reserved_list; ty_list_tail_values;
                             TY_LIST_PLAN_PROCESSED_ALL; APPEND_NIL] THEN MESON_TAC[];
    MESON_TAC[];
    MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `[]:int64 list`]
                 TY_LIST_PLAN_ALL_WP) THEN ASM_REWRITE_TAC[]]);;

let ty_list_enable_append = new_definition
 `ty_list_enable_append = TSeq (TInstr (TImm TyU64 8 (word 1)))
    (TSeq (TInstr (TLoadFrame TyPtr 9 14)) (TInstr (TStore 8 7 9 (&112:int) 8)))`;;

let TY_LIST_ENABLE_APPEND_WP = prove
 (`!st. ty_list_commit_geometry st
      ==> tisa_wp ty_list_enable_append
           (\u. tregs u 0 = tregs st 0 /\ tmem u = tmem(ty_list_scratch_put st 14 (word 1)))
           (\k u. F) st`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(tregs st 0) + 192 <= 2 EXP 64 /\
                val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64 /\
                256 <= val(tisa_len st 7) /\ ty_list_frame_apart st 7`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ty_list_commit_geometry]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ty_list_frame_apart]) THEN
  REWRITE_TAC[ty_list_enable_append] THEN LEAF_FOCUS_TAC
   (TISA_VCG_TAC THEN REWRITE_TAC[ty_list_scratch_put; TISA_TMEM_STORE] THEN
    TISA_STATE_NORM_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]));;

let TY_LIST_ENABLE_APPEND_KEEPS = prove
 (`!st. tisa_frame_sep ty_list_scratch_decls st
      ==> tisa_keeps ty_list_scratch_decls st (tisa_state_of(tisa_exec ty_list_enable_append st))`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC TISA_KEEPS_EXEC THEN
  ASM_REWRITE_TAC[ty_list_enable_append; tisa_stmt_ok; tisa_instr_ok; TY_LIST_PREPARE_RW] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let TY_LIST_ENABLE_APPEND_CONT = prove
 (`!st u old log.
      tisa_frame_sep ty_list_scratch_decls st /\ ty_list_reservation_plan st old log /\
      tisa_exec ty_list_enable_append st = TCont u
      ==> tisa_keeps ty_list_scratch_decls st u /\ ty_list_reservation_plan u old log /\
          ty_list_word u 7 0 = ty_list_word st 7 0 /\ ty_list_length u = ty_list_length st /\
          ty_list_word u 7 64 = ty_list_word st 7 64 /\ ty_list_word u 7 112 = word 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty_list_commit_geometry st /\ 256 <= val(tisa_len st 7)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ty_list_reservation_plan; ty_list_commit_geometry]; ALL_TAC] THEN
  MP_TAC(SPEC `st:tisa_state` TY_LIST_ENABLE_APPEND_WP) THEN
  ASM_REWRITE_TAC[tisa_wp; TISA_RWP_CONT] THEN STRIP_TAC THEN
  MP_TAC(SPEC `st:tisa_state` TY_LIST_ENABLE_APPEND_KEEPS) THEN
  ASM_REWRITE_TAC[tisa_state_of] THEN DISCH_TAC THEN
  ABBREV_TAC `s = ty_list_scratch_put st 14 (word 1)` THEN
  MP_TAC(SPECL [`st:tisa_state`; `14`; `word 1:int64`] TY_LIST_SCRATCH_PUT_VIEW) THEN
  ASM_SIMP_TAC[LET_DEF; LET_END_DEF; ARITH_RULE `256 <= l ==> 8 * 14 + 8 <= l`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `tregs u 0 = tregs s 0 /\ tmem u = tmem s` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`s:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
               TY_LIST_RESERVATION_SAME_VIEW) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty_list_reservation_plan s old log` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC TY_LIST_SCRATCH_PUT_PLAN THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  STRIP_ASSUME_TAC(MATCH_MP TISA_SAME_VIEW
    (CONJ (ASSUME `tregs u 0 = tregs s 0`) (ASSUME `tmem u = tmem s`))) THEN
  SUBGOAL_THEN `!r off. ty_list_word u r off = ty_list_word s r off` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ty_list_word]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ty_list_length] THEN
  MAP_EVERY (fun n -> MP_TAC(SPEC n (ASSUME
     `!k. 8 * k + 8 <= val(tisa_len st 7)
          ==> ty_list_word s 7 (8 * k) = (if k = 14 then word 1 else ty_list_word st 7 (8 * k))`)))
    [`0`; `1`; `8`; `14`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[ARITH_RULE `256 <= l ==> 8 <= l /\ 16 <= l /\ 72 <= l /\ 120 <= l`]);;

let TY_LIST_TAIL_VALUES_EQ = prove
 (`!st u. ty_list_length u = ty_list_length st /\
          (!j. j < ty_list_length st ==> ty_list_type_at u j = ty_list_type_at st j)
      ==> ty_list_tail_values u = ty_list_tail_values st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ty_list_tail_values; LIST_EQ; LENGTH_LIST_OF_SEQ] THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ]);;

let TY_LIST_PLAN_INPUTS_KEEP_INTERVAL = prove
 (`!st u old. ty_list_plan_inputs st old /\ tisa_keeps ty_list_scratch_decls st u /\
               ty_list_word u 7 0 = ty_list_word st 7 0 /\ ty_list_length u = ty_list_length st
      ==> ty_list_plan_inputs u old /\ ty_list_tail_values u = ty_list_tail_values st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_plan_inputs] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC TY_LIST_PLAN_READABLE_REGIONS THEN
  MP_TAC(SPECL [`ty_list_scratch_decls`; `st:tisa_state`; `u:tisa_state`] TISA_KEEPS_WRITABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun r ->
    MP_TAC(SPECL [`ty_list_scratch_decls`; `st:tisa_state`; `u:tisa_state`; r] TISA_KEEPS_REGIONS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`st:tisa_state`; `u:tisa_state`; r] TY_LIST_INPUT_APART_KEEP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC) [`0`; `3`; `6`] THEN
  SUBGOAL_THEN `!j. j < ty_list_length st
      ==> ty_list_operand_at u j = ty_list_operand_at st j /\ ty_list_type_at u j = ty_list_type_at st j`
    ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ty_list_operand_at u j = ty_list_operand_at st j` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ty_list_operand_at] THEN MATCH_MP_TAC TY_LIST_INPUT_WORD_KEEP THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[ty_list_type_at] THEN MATCH_MP_TAC TY_LIST_INPUT_WORD_KEEP THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]];
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; MATCH_MP_TAC TY_LIST_TAIL_VALUES_EQ THEN ASM_MESON_TAC[]]]);;

let TY_LIST_ENABLE_AND_PLAN_WP = prove
 (`!st old log. ty_list_plan_inputs st old /\ ty_list_reservation_plan st old log /\
       ty_list_chain [] (old + LENGTH log) (ty_list_row_key st old log) (val(ty_list_word st 7 64))
      ==> tisa_wp (TSeq ty_list_enable_append ty_list_plan_all)
           (ty_list_reserved_list st old) (\k u. k = 2) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tisa_frame_sep ty_list_scratch_decls st /\ ty_list_input_apart st 0 /\
                ty_list_commit_geometry st /\ old + LENGTH(log:((int64#int64)#num)list) <= val(tisa_len st 0) DIV 16`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_plan_inputs; ty_list_reservation_plan]; ALL_TAC] THEN
  REWRITE_TAC[TISA_WP_SEQ] THEN GEN_REWRITE_TAC I [tisa_wp] THEN REWRITE_TAC[tisa_rwp; BETA_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:tisa_state` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`st:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
                 TY_LIST_ENABLE_APPEND_CONT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`st:tisa_state`; `u:tisa_state`; `old:num`] TY_LIST_PLAN_INPUTS_KEEP_INTERVAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ty_list_chain [] (old + LENGTH log) (ty_list_row_key u old log) (val(ty_list_word u 7 64))`
      ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (SPECL
       [`[]:int64 list`; `old + LENGTH(log:((int64#int64)#num)list)`;
        `old + LENGTH(log:((int64#int64)#num)list)`; `ty_list_row_key st old log`;
        `ty_list_row_key u old log`; `val(ty_list_word st 7 64)`] TY_LIST_CHAIN_EXTENDS) THEN
      ASM_REWRITE_TAC[LE_REFL] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`st:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`;
                    `[]:((int64#int64)#num)list`; `j:num`] TY_LIST_ROW_KEYS_EXTEND) THEN
      ASM_REWRITE_TAC[APPEND_NIL];
      MP_TAC(SPECL [`u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] TY_LIST_PLAN_FROM_EMPTY_WP) THEN
      ASM_SIMP_TAC[TY_LIST_RESERVED_LIST_EQ]];
    MAP_EVERY X_GEN_TAC [`k:num`; `u:tisa_state`] THEN DISCH_TAC THEN
    MP_TAC(SPEC `st:tisa_state` TY_LIST_ENABLE_APPEND_WP) THEN
    ASM_REWRITE_TAC[tisa_wp; TISA_RWP_STOP]]);;

let TY_LIST_CONSTRUCT_WP = prove
 (`!st old. ty_list_plan_inputs st old /\ ty_list_reservation_plan st old [] /\
             ty_list_request st = (word 2,word 0)
      ==> tisa_wp (TSeq ty_list_search (TSeq ty_list_enable_append ty_list_plan_all))
           (ty_list_reserved_list st old) (\k u. k = 2) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tisa_frame_sep ty_list_scratch_decls st` ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_plan_inputs]; ALL_TAC] THEN
  SUBGOAL_THEN `tisa_keeps ty_list_scratch_decls st (tisa_state_of(tisa_exec ty_list_search st))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_KEEPS_EXEC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(REWRITE_RULE[ty_list_prepare; tisa_stmt_ok] TY_LIST_PREPARE_WF) THEN MESON_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [TISA_WP_SEQ] THEN GEN_REWRITE_TAC I [tisa_wp] THEN REWRITE_TAC[tisa_rwp; BETA_THM] THEN
  MP_TAC(REWRITE_RULE[tisa_wp; tisa_rwp; BETA_THM]
     (SPECL [`st:tisa_state`; `old:num`; `[]:((int64#int64)#num)list`] TY_LIST_SEARCH_WP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:tisa_state` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:tisa_state` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `ty_list_search_pick`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `tisa_keeps ty_list_scratch_decls st u` ASSUME_TAC THENL
     [ASM_MESON_TAC[tisa_state_of]; ALL_TAC] THEN
    MP_TAC(SPECL [`st:tisa_state`; `u:tisa_state`] TY_LIST_PLAN_HEADER_INTERVAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`st:tisa_state`; `u:tisa_state`; `old:num`] TY_LIST_PLAN_INPUTS_KEEP_INTERVAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o REWRITE_RULE[ty_list_search_pick] o
      check (fun th -> can (find_term ((=) `ty_list_search_pick`)) (concl th) && not(is_forall(concl th)))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `log:((int64#int64)#num)list` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] TY_LIST_ENABLE_AND_PLAN_WP) THEN
    ASM_SIMP_TAC[ty_list_chain; TY_LIST_RESERVED_LIST_EQ];
    ASM_MESON_TAC[]]);;
