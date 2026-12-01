(* Match the certified search result with the uniquely represented log and
   retain the validated type and its earlier tail at each reservation. *)

needs "native/leaves/ty_list/ty_list_plan_all.ml";;
needs "native/leaves/ty_list/ty_list_search_first_empty.ml";;

let TY_LIST_RESERVATION_UNIQUE = prove
 (`!st old (a:((int64#int64)#num)list) b.
      ty_list_reservation_plan st old a /\ ty_list_reservation_plan st old b ==> a = b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let pa = ASSUME `ty_list_reservation_plan st old (a:((int64#int64)#num)list)` in
  let pb = ASSUME `ty_list_reservation_plan st old (b:((int64#int64)#num)list)` in
  ASSUME_TAC(MATCH_MP TY_LIST_PLAN_COUNT_BOUND pa) THEN
  ASSUME_TAC(MATCH_MP TY_LIST_PLAN_COUNT_BOUND pb) THEN
  (* The log length and each triple of key words and slot are stored explicitly. *)
  let qa = CONJUNCTS(REWRITE_RULE[ty_list_reservation_plan; ty_list_log_rep] pa) in
  let qb = CONJUNCTS(REWRITE_RULE[ty_list_reservation_plan; ty_list_log_rep] pb) in
  let length_words = TRANS (SYM(el 4 qa)) (el 4 qb) in
  SUBGOAL_THEN `LENGTH(a:((int64#int64)#num)list) = LENGTH(b:((int64#int64)#num)list)` ASSUME_TAC THENL
   [SUBGOAL_THEN `LENGTH(a:((int64#int64)#num)list) < 2 EXP 64 /\
                  LENGTH(b:((int64#int64)#num)list) < 2 EXP 64` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC;
      MP_TAC(AP_TERM `val:int64->num` length_words) THEN ASM_SIMP_TAC[TISA_VAL_WORD_EXACT]];
    REWRITE_TAC[LIST_EQ] THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC] THEN
  let a_row = SPEC `i:num` (el 5 qa) and b_row = SPEC `i:num` (el 5 qb) in
  MP_TAC a_row THEN MP_TAC b_row THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun t -> SUBST1_TAC(SYM(ISPEC t PAIR)))
    [`EL i (a:((int64#int64)#num)list)`; `EL i (b:((int64#int64)#num)list)`] THEN
  REWRITE_TAC[PAIR_EQ] THEN
  MAP_EVERY (fun t -> SUBST1_TAC(SYM(ISPEC t PAIR)))
    [`FST(EL i (a:((int64#int64)#num)list))`; `FST(EL i (b:((int64#int64)#num)list))`] THEN
  REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]);;

let TY_LIST_PROBE_KEEPS_SCRATCH = prove
 (`!st u. tisa_keeps ty_list_probe_decls st u <=> tisa_keeps ty_list_scratch_decls st u`,
  REWRITE_TAC[tisa_keeps; tisa_writable; TY_LIST_PREPARE_RW; TY_LIST_PROBE_REGIONS]);;

let TY_LIST_PROBE_INDEX_LT = prove
 (`!(h:int64) n d. 0 < n /\ n < 2 EXP 64 ==> ty_list_probe_index h n d < n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ty_list_probe_index] THEN
  SUBGOAL_THEN `val(word_sub (word n:int64) (word 1)) = n - 1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`word n:int64`; `word 1:int64`] TISA_VAL_SUB_EXACT) THEN
    ASM_SIMP_TAC[TISA_VAL_WORD_EXACT; VAL_WORD_1; ARITH_RULE `0 < n ==> 1 <= n`]; ALL_TAC] THEN
  MP_TAC(ISPECL [`word_add (h:int64) (word d)`; `word_sub (word n:int64) (word 1)`]
                (CONJUNCT2 VAL_WORD_AND_LE)) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let ty_list_insert_slot = new_definition
 `ty_list_insert_slot st old log key slot <=>
    let h = ty_list_hash (FST key) (SND key) in
    let n = val(tisa_len st 1) DIV 8 in
    ?d. ty_list_first_empty st old log key h n d /\ slot = ty_list_probe_index h n d`;;

let TY_LIST_INSERT_SLOT_KEEP = prove
 (`!st u old log key p.
      ty_list_commit_geometry st /\ tisa_keeps ty_list_probe_decls st u /\
      old <= val(tisa_len st 0) DIV 16
      ==> (ty_list_insert_slot u old log key p <=> ty_list_insert_slot st old log key p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tisa_len u 1 = tisa_len st 1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`ty_list_probe_decls`; `st:tisa_state`; `u:tisa_state`; `1`] TISA_KEEPS_REGIONS) THEN
    ASM_REWRITE_TAC[TY_LIST_PROBE_REGIONS; ARITH_RULE `1 < 2`] THEN
    MP_TAC(SPEC `st:tisa_state` TY_LIST_PROBE_FRAME) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `n = val(tisa_len st 1) DIV 8` THEN
  ABBREV_TAC `h = ty_list_hash (FST(key:int64#int64)) (SND key)` THEN
  SUBGOAL_THEN `n < 2 EXP 64` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN MP_TAC(SPECL [`val(tisa_len st 1)`; `8`] DIV_LE) THEN
    MP_TAC(ISPEC `tisa_len st 1` VAL_BOUND_64) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!i. ty_list_row_key u old (log:((int64#int64)#num)list) i = ty_list_row_key st old log i`
    ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC TY_LIST_PROBE_ROW_KEEP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!d. d < n ==> (ty_list_first_empty u old log key h n d <=>
                              ty_list_first_empty st old log key h n d)` ASSUME_TAC THENL
   [X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!j. ty_log_slot (log:((int64#int64)#num)list) old (\i. val(ty_list_word u 1 (8 * i)))
                                  (ty_list_probe_index h n j) =
                      ty_log_slot log old (\i. val(ty_list_word st 1 (8 * i))) (ty_list_probe_index h n j)`
      ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC TY_LIST_PROBE_SLOT_KEEP THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC TY_LIST_PROBE_INDEX_LT THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[ty_list_first_empty; ty_list_probe_miss; LET_DEF; LET_END_DEF]];
    ASM_REWRITE_TAC[ty_list_insert_slot; LET_DEF; LET_END_DEF] THEN
    AP_TERM_TAC THEN ABS_TAC THEN ASM_CASES_TAC `d:num < n` THEN ASM_SIMP_TAC[] THEN
    ASM_REWRITE_TAC[ty_list_first_empty]]);;

let TY_LIST_SEARCH_RESERVATION_RUN = prove
 (`!st u old log next.
      ty_list_reservation_plan st old log /\ tisa_exec ty_list_search st = TCont u /\
      ty_list_reservation_plan u old next
      ==> next = log \/ ?p. next = APPEND log [(ty_list_request st,p)] /\
                             ty_list_insert_slot st old log (ty_list_request st) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
               TY_LIST_SEARCH_FIRST_EMPTY_RUN) THEN
  ASM_REWRITE_TAC[ty_list_search_done] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:tisa_state` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  FIRST_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [DISJ1_TAC THEN MATCH_MP_TAC (SPECL [`u:tisa_state`; `old:num`; `next:((int64#int64)#num)list`;
                                        `log:((int64#int64)#num)list`] TY_LIST_RESERVATION_UNIQUE) THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC o check (is_exists o concl)) THEN
    ABBREV_TAC `p = ty_list_probe_index (ty_list_word s 7 88) (val(tisa_len s 1) DIV 8) d` THEN
    DISJ2_TAC THEN EXISTS_TAC `p:num` THEN CONJ_TAC THENL
     [MATCH_MP_TAC (SPECL [`u:tisa_state`; `old:num`; `next:((int64#int64)#num)list`;
                           `APPEND (log:((int64#int64)#num)list) [(ty_list_request st,p)]`] TY_LIST_RESERVATION_UNIQUE) THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `ty_list_commit_geometry st /\ old <= val(tisa_len st 0) DIV 16` STRIP_ASSUME_TAC THENL
       [MP_TAC(REWRITE_RULE[ty_list_reservation_plan]
                (ASSUME `ty_list_reservation_plan st old (log:((int64#int64)#num)list)`)) THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        MP_TAC(SPECL [`st:tisa_state`; `s:tisa_state`; `old:num`; `log:((int64#int64)#num)list`;
                      `ty_list_request st`; `p:num`] TY_LIST_INSERT_SLOT_KEEP) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
        REWRITE_TAC[ty_list_insert_slot; LET_DEF; LET_END_DEF] THEN EXISTS_TAC `d:num` THEN
        RULE_ASSUM_TAC(REWRITE_RULE[ty_list_request;
          ASSUME `ty_list_word s 7 88 = ty_list_hash (ty_list_word st 7 72) (ty_list_word st 7 80)`]) THEN
        ASM_REWRITE_TAC[ty_list_request; FST; SND]]]]);;

let TISA_THEN_CONT_EQ = prove
 (`!r f u. tisa_then r f = TCont u <=> ?v. r = TCont v /\ f v = TCont u`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC `r:tisa_result` TISA_RESULT_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `v:tisa_state` SUBST1_TAC)
    (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `v:tisa_state` SUBST1_TAC))) THEN
  REWRITE_TAC[tisa_then; TISA_RESULT_INJ; TISA_RESULT_DISTINCT; UNWIND_THM1]);;

let TY_LIST_PLAN_OPERAND_RESERVATION = prove
 (`!st u old log next.
      ty_list_reservation_plan st old log /\ ty_list_operand_readable st /\
      tisa_exec ty_list_plan_operand st = TCont u /\ ty_list_reservation_plan u old next
      ==> val(ty_list_operand_type st) < old /\
          let key = (ty_list_cons_tag(ty_list_operand_type st),ty_list_word st 7 64) in
          next = log \/ ?p. next = APPEND log [(key,p)] /\ ty_list_insert_slot st old log key p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let args = [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] in
  MP_TAC(SPECL args TY_LIST_PLAN_OPERAND_WP) THEN
  ASM_REWRITE_TAC[tisa_wp; TISA_RWP_CONT] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  MP_TAC(REWRITE_RULE[TY_LIST_PLAN_OPERAND_BLOCKS; TISA_THEN_CONT_EQ; BETA_THM]
     (ASSUME `tisa_exec ty_list_plan_operand st = TCont u`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:tisa_state` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `v:tisa_state` (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `w:tisa_state` (CONJUNCTS_THEN ASSUME_TAC)))))) THEN
  MP_TAC(SPECL args TY_LIST_READ_OPERAND_ID_WP) THEN
  ASM_REWRITE_TAC[tisa_wp; TISA_RWP_CONT] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `v:tisa_state = r` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `tisa_exec (TIf 10 TSkip (TSeq (TInstr (TImm TyU64 11 (word 0))) (TReturn 2 11))) r = TCont v` THEN
    ASM_REWRITE_TAC[tisa_exec; tisa_bool; VAL_WORD_1; LE_REFL;
                    WORD_REDUCE_CONV `(word 1:int64) = word 0`; TISA_RESULT_INJ] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `tregs r 0 = tregs st 0` ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `0 < 8`]; ALL_TAC] THEN
  let same = CONJ (ASSUME `tregs r 0 = tregs st 0`) (ASSUME `tmem r = tmem st`) in
  let view = CONJUNCTS(MP (SPECL [`st:tisa_state`; `r:tisa_state`; `old:num`;
                                 `log:((int64#int64)#num)list`] TY_LIST_RESERVATION_SAME_VIEW) same) in
  let plan_rep = hd view in
  ASSUME_TAC(EQ_MP (SYM plan_rep) (ASSUME `ty_list_reservation_plan st old (log:((int64#int64)#num)list)`)) THEN
  ASSUME_TAC(SPECL [`7`; `64`] (el 3 view)) THEN
  MP_TAC(SPECL [`r:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] TY_LIST_WRITE_OPERAND_KEY_WP) THEN
  ASM_REWRITE_TAC[tisa_wp; TISA_RWP_CONT] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ty_list_commit_geometry st /\ ty_list_commit_geometry r /\ old <= val(tisa_len st 0) DIV 16` STRIP_ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[ty_list_reservation_plan]
           (ASSUME `ty_list_reservation_plan st old (log:((int64#int64)#num)list)`)) THEN
    MP_TAC(REWRITE_RULE[ty_list_reservation_plan]
           (ASSUME `ty_list_reservation_plan r old (log:((int64#int64)#num)list)`)) THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `tisa_frame_sep ty_list_probe_decls st /\ tisa_frame_sep ty_list_probe_decls r` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[TY_LIST_PROBE_FRAME]; ALL_TAC] THEN
  SUBGOAL_THEN `tisa_keeps ty_list_probe_decls st w` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL [`ty_list_probe_decls`; `st:tisa_state`; `r:tisa_state`; `w:tisa_state`] TISA_KEEPS_TRANS) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[tisa_keeps];
      MP_TAC(SPECL [`ty_list_write_operand_key`; `ty_list_probe_decls`; `r:tisa_state`] TISA_KEEPS_EXEC) THEN
      ASM_REWRITE_TAC[tisa_state_of] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[ty_list_write_operand_key; ty_list_write_operand_tag; ty_list_write_operand_tail;
                  tisa_stmt_ok; tisa_instr_ok; TY_LIST_PROBE_REGIONS] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. ty_list_insert_slot w old log (ty_list_cons_tag(ty_list_operand_type st),ty_list_word st 7 64) p <=>
                    ty_list_insert_slot st old log (ty_list_cons_tag(ty_list_operand_type st),ty_list_word st 7 64) p`
    ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC TY_LIST_INSERT_SLOT_KEEP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`w:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`;
                `next:((int64#int64)#num)list`] TY_LIST_SEARCH_RESERVATION_RUN) THEN
  ASM_REWRITE_TAC[]);;

let ty_list_typed_insert = new_definition
 `ty_list_typed_insert st old log ok (e:(int64#int64)#num) <=>
    ty_list_insert_slot st old log (FST e) (SND e) /\
    ?a b xs. FST e = (ty_list_cons_tag a,word b) /\ val a < old /\ ok a /\
             ty_list_chain xs (old + LENGTH log) (ty_list_row_key st old log) b /\ ALL ok xs`;;

let TY_LIST_TYPED_INSERT_KEEP = prove
 (`!st u old log ok e.
      ty_list_commit_geometry st /\ tisa_keeps ty_list_scratch_decls st u /\
      old <= val(tisa_len st 0) DIV 16
      ==> (ty_list_typed_insert u old log ok e <=> ty_list_typed_insert st old log ok e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tisa_keeps ty_list_probe_decls st u` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[TY_LIST_PROBE_KEEPS_SCRATCH]; ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_row_key u old (log:((int64#int64)#num)list) = ty_list_row_key st old log` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN MATCH_MP_TAC TY_LIST_PROBE_ROW_KEEP THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`st:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`;
                  `FST(e:(int64#int64)#num)`; `SND(e:(int64#int64)#num)`] TY_LIST_INSERT_SLOT_KEEP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[ty_list_typed_insert]]);;

(* Each key is justified against the table with all previous reservations. *)
let ty_list_certifies_log = new_recursive_definition list_RECURSION
 `(ty_list_certifies_log st old ok log [] <=> T) /\
  (ty_list_certifies_log st old ok log (CONS e more) <=>
     ty_list_typed_insert st old log ok e /\ ty_list_certifies_log st old ok (APPEND log [e]) more)`;;

let TY_LIST_CERTIFIES_LOG_APPEND = prove
 (`!more st old ok log extra.
      ty_list_certifies_log st old ok log (APPEND more extra) <=>
      ty_list_certifies_log st old ok log more /\
      ty_list_certifies_log st old ok (APPEND log more) extra`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ty_list_certifies_log; APPEND; APPEND_NIL;
       GSYM APPEND_ASSOC; CONJ_ASSOC]);;

let TY_LIST_PLAN_OPERAND_CERTIFIED_WP = prove
 (`!st old log xs ok.
      ty_list_reservation_plan st old log /\ ty_list_operand_readable st /\
      tisa_frame_sep ty_list_scratch_decls st /\ ty_list_input_apart st 0 /\
      ty_list_chain xs (old + LENGTH log) (ty_list_row_key st old log) (val(ty_list_word st 7 64)) /\
      ALL ok xs /\ ok (ty_list_operand_type st)
      ==> tisa_wp ty_list_plan_operand
           (\u. ty_list_plan_header st u /\ tisa_keeps ty_list_scratch_decls st u /\
                ?added. LENGTH added <= 1 /\ ty_list_reservation_plan u old (APPEND log added) /\
                  ty_list_chain (CONS (ty_list_operand_type st) xs)
                    (old + LENGTH(APPEND log added)) (ty_list_row_key u old (APPEND log added))
                    (val(ty_list_word u 7 64)) /\ ty_list_certifies_log st old ok log added)
           (\k u. k = 2 /\ tisa_keeps ty_list_scratch_decls st u) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `xs:int64 list`]
               TY_LIST_PLAN_OPERAND_CHAIN_WP) THEN
  ASM_REWRITE_TAC[tisa_wp; tisa_rwp; BETA_THM] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `u:tisa_state` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun rule ->
    let post = MP (SPEC `u:tisa_state` rule) (ASSUME `tisa_exec ty_list_plan_operand st = TCont u`) in
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `added:((int64#int64)#num)list` STRIP_ASSUME_TAC))) post) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `added:((int64#int64)#num)list` THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `key = (ty_list_cons_tag(ty_list_operand_type st),ty_list_word st 7 64)` THEN
  MP_TAC(SPECL [`st:tisa_state`; `u:tisa_state`; `old:num`; `log:((int64#int64)#num)list`;
                `APPEND (log:((int64#int64)#num)list) added`] TY_LIST_PLAN_OPERAND_RESERVATION) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC))) THENL
   [SUBGOAL_THEN `added:((int64#int64)#num)list = []` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`log:((int64#int64)#num)list`; `added:((int64#int64)#num)list`;
                     `[]:((int64#int64)#num)list`] APPEND_LCANCEL) THEN ASM_REWRITE_TAC[APPEND_NIL];
      REWRITE_TAC[ty_list_certifies_log]];
    SUBGOAL_THEN `added:((int64#int64)#num)list = [(key,p)]` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`log:((int64#int64)#num)list`; `added:((int64#int64)#num)list`;
                     `[(key,p)]:((int64#int64)#num)list`] APPEND_LCANCEL) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ty_list_certifies_log; ty_list_typed_insert; FST; SND] THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`ty_list_operand_type st`; `val(ty_list_word st 7 64)`; `xs:int64 list`] THEN
      ASM_REWRITE_TAC[WORD_VAL] THEN EXPAND_TAC "key" THEN REWRITE_TAC[]]]);;
