needs "native/hol/intern16_explicit_count.ml";;
needs "native/leaves/ty_list/ty_list_publish_projection.ml";;
needs "native/leaves/ty_list/ty_list_operand_reservation.ml";;

let TY_LIST_CERTIFIES_LOG_ENTRY = prove
 (`!more st old ok log i.
      ty_list_certifies_log st old ok log more /\ i < LENGTH more
      ==> ty_list_typed_insert st old (APPEND log (list_of_seq (\j. EL j more) i)) ok (EL i more)`,
  let append_cons = prove
   (`!l (e:A) xs. APPEND l (CONS e xs) = APPEND (APPEND l [e]) xs`,
    REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]) in
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL [REWRITE_TAC[LENGTH; LT]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`e:(int64#int64)#num`; `rest:((int64#int64)#num)list`] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_certifies_log; LENGTH] THEN STRIP_TAC THEN
  STRUCT_CASES_THEN SUBST_ALL_TAC (SPEC `i:num` num_CASES) THENL
   [ASM_REWRITE_TAC[LIST_OF_SEQ; APPEND_NIL; EL; HD];
    RULE_ASSUM_TAC(REWRITE_RULE[LT_SUC]) THEN
    REWRITE_TAC[LIST_OF_SEQ; o_DEF; EL; HD; TL; BETA_THM] THEN ONCE_REWRITE_TAC[append_cons] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let TY_LIST_PREFIX_INTERN_VIEW = prove
 (`!st old log i.
      ty_list_reservation_plan st old log /\ i <= LENGTH log
      ==> let v = ty_list_prefix_state st old i in
          let left = list_of_seq (\j. EL j log) i in
          intern_slots v = intern_slots st /\ tisa_len v 0 = tisa_len st 0 /\
          (!j. j < old + i
               ==> (intern_word v (2*j),intern_word v (2*j+1)) = ty_list_row_key st old left j) /\
          (!p. val p < val(intern_slots st)
               ==> intern_slot v p = word(ty_log_slot left old (\j. val(ty_list_word st 1 (8*j))) (val p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  let ready = MATCH_MP TY_LIST_RESERVATION_PLAN_READY
    (ASSUME `ty_list_reservation_plan st old (log:((int64#int64)#num)list)`) in
  ASSUME_TAC(CONJUNCT1(REWRITE_RULE[ty_list_commit_ready] ready)) THEN
  let view = MP (SPECL [`i:num`; `st:tisa_state`; `old:num`; `LENGTH(log:((int64#int64)#num)list)`]
                         TY_LIST_COMMIT_PREFIX_VIEW)
               (CONJ ready (ASSUME `i <= LENGTH(log:((int64#int64)#num)list)`)) in
  ABBREV_TAC `v = ty_list_prefix_state st old i` THEN
  let vview = REWRITE_RULE[ASSUME `ty_list_prefix_state st old i = v`] view in
  MAP_EVERY (fun (r,small) -> STRIP_ASSUME_TAC
     (MP (SPECL [`st:tisa_state`; `v:tisa_state`; r] TY_LIST_COMMIT_VIEW_REGIONS)
         (CONJ (ASSUME `ty_list_commit_geometry st`) (CONJ vview (ARITH_RULE small)))))
    [`0`,`0 < 12`; `1`,`1 < 12`] THEN
  SUBGOAL_THEN `intern_slots v = intern_slots st` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[intern_slots]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`i:num`; `st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `j:num`]
                  TY_LIST_COMMIT_PREFIX_ROW) THEN
    ASM_REWRITE_TAC[intern_word; GSYM ty_list_word; ty_list_row_key;
      ARITH_RULE `8 * (2 * j) = 16 * j /\ 8 * (2 * j + 1) = 16 * j + 8`] THEN
    DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `j - old < i` ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[EL_LIST_OF_SEQ]];
    X_GEN_TAC `p:int64` THEN REWRITE_TAC[INTERN_SLOTS_VAL] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`i:num`; `st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `val(p:int64)`]
                  TY_LIST_COMMIT_PREFIX_SLOT) THEN
    ASM_REWRITE_TAC[intern_slot; GSYM ty_list_word]]);;

let TY_LIST_PROBE_POSITION_VAL = prove
 (`!st v key j. intern_slots v = intern_slots st
      ==> val(intern_pos v (intern_hash (FST key) (SND key)) j) =
          ty_list_probe_index (ty_list_hash (FST key) (SND key)) (val(tisa_len st 1) DIV 8) j`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  let sizes = TRANS (AP_TERM `val:int64->num` (ASSUME `intern_slots v = intern_slots st`))
                    (SPEC `st:tisa_state` INTERN_SLOTS_VAL) in
  let sizes_word = REWRITE_RULE[WORD_VAL] (AP_TERM `word:num->int64` sizes) in
  REWRITE_TAC[sizes_word; intern_pos; ty_list_probe_index; intern_hash;
              ty_list_hash; LET_DEF; LET_END_DEF]);;

let TY_LIST_PROBE_OVERLAY_BOUND = prove
 (`!st old (log:(A#num)list) p. old + LENGTH log < 2 EXP 64
      ==> ty_log_slot log old (\i. val(ty_list_word st 1 (8*i))) p < 2 EXP 64`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ty_log_slot] THEN
  BETA_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[VAL_BOUND_64] THEN
  MATCH_MP_TAC TY_LIST_SLOT_LOOKUP_BOUND THEN ASM_REWRITE_TAC[ARITH_RULE `0 < 2 EXP 64`]);;

let TY_LIST_PROBE_MISS_PROBED = prove
 (`!st v old log key j.
      let p = intern_pos v (intern_hash (FST key) (SND key)) j in
      let row = ty_log_slot log old (\i. val(ty_list_word st 1 (8*i))) (val p) in
      ty_list_probe_miss st old log key (val p) /\ intern_slot v p = word row /\ row < 2 EXP 64 /\
      (!i. i < old + LENGTH log
           ==> (intern_word v (2*i),intern_word v (2*i+1)) = ty_list_row_key st old log i)
      ==> bw_probed v (old + LENGTH log) (FST key) (SND key) j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  REWRITE_TAC[bw_probed] THEN
  ABBREV_TAC `p = intern_pos v (intern_hash (FST key) (SND key)) j` THEN
  ABBREV_TAC `row = ty_log_slot (log:((int64#int64)#num)list) old (\i. val(ty_list_word st 1 (8*i))) (val(p:int64))` THEN
  MP_TAC(REWRITE_RULE[ty_list_probe_miss; LET_DEF; LET_END_DEF]
    (ASSUME `ty_list_probe_miss st old log key (val(p:int64))`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_sub (word row:int64) (word 1)) = row - 1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`word row:int64`; `word 1:int64`] TISA_VAL_SUB_EXACT) THEN
    ASM_SIMP_TAC[TISA_VAL_WORD_EXACT; VAL_WORD_1; ARITH_RULE `~(r = 0) ==> 1 <= r`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM VAL_EQ_0; TISA_VAL_WORD_EXACT; VAL_WORD_0] THEN
  DISCH_TAC THEN REWRITE_TAC[intern_has; GSYM PAIR_EQ; PAIR] THEN ASM_SIMP_TAC[]);;

let TY_LIST_PREFIX_INSERT_PROBES = prove
 (`!st old log i key slot.
      ty_list_reservation_plan st old log /\ i <= LENGTH log /\
      ty_list_insert_slot st old (list_of_seq (\j. EL j log) i) key slot
      ==> let v = ty_list_prefix_state st old i in
          ?d. d < val(intern_slots v) /\
              slot = val(intern_pos v (intern_hash (FST key) (SND key)) d) /\
              intern_slot v (intern_pos v (intern_hash (FST key) (SND key)) d) = word 0 /\
              (!e. e < d ==> bw_probed v (old + i) (FST key) (SND key) e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `v = ty_list_prefix_state st old i` THEN
  ABBREV_TAC `left = list_of_seq (\j. EL j (log:((int64#int64)#num)list)) i` THEN
  ABBREV_TAC `h = ty_list_hash (FST(key:int64#int64)) (SND key)` THEN
  ABBREV_TAC `n = val(tisa_len st 1) DIV 8` THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `i:num`] TY_LIST_PREFIX_INTERN_VIEW) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(left:((int64#int64)#num)list) = i /\ old + i < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "left" THEN REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN
    MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] TY_LIST_PLAN_COUNT_BOUND) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!j. val(intern_pos v (intern_hash (FST key) (SND key)) j) = ty_list_probe_index h n j`
    ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(SPECL [`st:tisa_state`; `v:tisa_state`; `key:int64#int64`; `j:num`]
                            TY_LIST_PROBE_POSITION_VAL) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[ty_list_insert_slot; LET_DEF; LET_END_DEF]
    (ASSUME `ty_list_insert_slot st old left (key:int64#int64) slot`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_first_empty] o check (fun th ->
    fst(strip_comb(concl th)) = `ty_list_first_empty`)) THEN
  SUBGOAL_THEN `0 < val(intern_slots v)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ASSUME `intern_slots v = intern_slots st`] THEN
    REWRITE_TAC[INTERN_SLOTS_VAL; ASSUME `val(tisa_len st 1) DIV 8 = n`] THEN
    ACCEPT_TAC(MATCH_MP (ARITH_RULE `d < n ==> 0 < n`) (ASSUME `d:num < n`));
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. val(intern_pos v (intern_hash (FST key) (SND key)) j) < val(intern_slots st)`
    ASSUME_TAC THENL
   [GEN_TAC THEN ACCEPT_TAC(REWRITE_RULE[ASSUME `intern_slots v = intern_slots st`]
     (MATCH_MP (SPECL [`v:tisa_state`; `intern_hash (FST(key:int64#int64)) (SND key)`; `j:num`]
                      INTERN_POS_LT)
               (ASSUME `0 < val(intern_slots v)`)));
    ALL_TAC] THEN
  let mapped = ASSUME `!j. val(intern_pos v (intern_hash (FST key) (SND key)) j) = ty_list_probe_index h n j` in
  let bounded = ASSUME `!j. val(intern_pos v (intern_hash (FST key) (SND key)) j) < val(intern_slots st)` in
  let slots = ASSUME `!p:int64. val p < val(intern_slots st) ==> intern_slot v p =
      word(ty_log_slot (left:((int64#int64)#num)list) old (\j. val(ty_list_word st 1 (8*j))) (val p))` in
  let slot_at j =
    let p = vsubst [j,`q:num`] `intern_pos v (intern_hash (FST key) (SND key)) q` in
    REWRITE_RULE[SPEC j mapped] (MP (SPEC p slots) (SPEC j bounded)) in
  EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[SPEC `st:tisa_state` INTERN_SLOTS_VAL] THEN CONJ_TAC THENL
   [ACCEPT_TAC(REWRITE_RULE[ASSUME `ty_log_slot (left:((int64#int64)#num)list) old (\i. val(ty_list_word st 1 (8*i)))
                                      (ty_list_probe_index h n d) = 0`] (slot_at `d:num`));
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`st:tisa_state`; `v:tisa_state`; `old:num`; `left:((int64#int64)#num)list`;
                  `key:int64#int64`; `j:num`] TY_LIST_PROBE_MISS_PROBED) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ACCEPT_TAC(slot_at `j:num`);
        MATCH_MP_TAC TY_LIST_PROBE_OVERLAY_BOUND THEN ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC]]);;

let TY_LIST_PREFIX_STEP_INTERN = prove
 (`!st old log i.
      ty_list_reservation_plan st old log /\ i < LENGTH log
      ==> let s = ty_list_prefix_state st old i in
          let t = ty_list_prefix_state st old (SUC i) in
          let c = old + i in
          let e = EL i log in
          (!j. j < 2 * (c + 1)
               ==> intern_word t j =
                   if 2*c+1 = j then SND(FST e) else if 2*c = j then FST(FST e) else intern_word s j) /\
          (!p. val p < val(intern_slots st)
               ==> intern_slot t p =
                   if SND e = val p then word(c+1) else intern_slot s p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `8*j+8 <= val(tisa_len st 0)` ASSUME_TAC THENL
     [(let ready = MATCH_MP TY_LIST_RESERVATION_PLAN_READY
        (ASSUME `ty_list_reservation_plan st old (log:((int64#int64)#num)list)`) in
       ASSUME_TAC(el 5(CONJUNCTS(REWRITE_RULE[ty_list_commit_ready] ready))) THEN ASM_ARITH_TAC);
      ALL_TAC] THEN
    MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `i:num`; `0`; `j:num`]
      TY_LIST_COMMIT_STEP_WORD) THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; intern_word; GSYM ty_list_word;
        ARITH_RULE `~(1 = 0) /\ 0 < 2`; ADD1];
    X_GEN_TAC `p:int64` THEN REWRITE_TAC[INTERN_SLOTS_VAL] THEN DISCH_TAC THEN
    SUBGOAL_THEN `8*val(p:int64)+8 <= val(tisa_len st 1)` ASSUME_TAC THENL
     [UNDISCH_TAC `val(p:int64) < val(tisa_len st 1) DIV 8` THEN
      REWRITE_TAC[ARITH_RULE `m < n <=> m + 1 <= n`; LE_RDIV_EQ; ARITH_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `i:num`; `1`; `val(p:int64)`]
      TY_LIST_COMMIT_STEP_WORD) THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; intern_slot; GSYM ty_list_word;
        ARITH_RULE `~(0 = 1) /\ 1 < 2`; ADD1]]);;

let TY_LIST_PREFIX_IOK_ADVANCE = prove
 (`!st old log i.
      ty_list_reservation_plan st old log /\ i < LENGTH log /\
      bw_iok (ty_list_prefix_state st old i) (old+i) /\
      ty_list_insert_slot st old (list_of_seq (\j. EL j log) i) (FST(EL i log)) (SND(EL i log))
      ==> bw_iok (ty_list_prefix_state st old (SUC i)) (old + SUC i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `s = ty_list_prefix_state st old i` THEN
  ABBREV_TAC `t = ty_list_prefix_state st old (SUC i)` THEN
  ABBREV_TAC `c = old + i` THEN
  ABBREV_TAC `e = EL i (log:((int64#int64)#num)list)` THEN
  SUBGOAL_THEN `SUC i <= LENGTH(log:((int64#int64)#num)list) /\ i <= LENGTH log` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun prefix -> MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; prefix]
                                 TY_LIST_PREFIX_INTERN_VIEW)) [`i:num`; `SUC i`] THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `c < val(tisa_len s 0) DIV 16` ASSUME_TAC THENL
   [(let ready = MATCH_MP TY_LIST_RESERVATION_PLAN_READY
      (ASSUME `ty_list_reservation_plan st old (log:((int64#int64)#num)list)`) in
     ASSUME_TAC(el 5(CONJUNCTS(REWRITE_RULE[ty_list_commit_ready] ready))) THEN
     ASM_REWRITE_TAC[ARITH_RULE `a < b <=> a + 1 <= b`; LE_RDIV_EQ; ARITH_EQ] THEN ASM_ARITH_TAC);
    ALL_TAC] THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `i:num`;
                `FST(e:(int64#int64)#num)`; `SND(e:(int64#int64)#num)`] TY_LIST_PREFIX_INSERT_PROBES) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  let writes = MP (SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `i:num`]
                         TY_LIST_PREFIX_STEP_INTERN)
    (CONJ (ASSUME `ty_list_reservation_plan st old (log:((int64#int64)#num)list)`)
          (ASSUME `i < LENGTH(log:((int64#int64)#num)list)`)) in
  let writes = REWRITE_RULE[LET_DEF; LET_END_DEF; ASSUME `ty_list_prefix_state st old i = s`;
       ASSUME `ty_list_prefix_state st old (SUC i) = t`; ASSUME `old + i = c`;
       ASSUME `EL i (log:((int64#int64)#num)list) = e`] writes in
  ASSUME_TAC(CONJUNCT1 writes) THEN
  SUBGOAL_THEN `!p:int64. (SND e = val p) <=> p = intern_pos s (intern_hash (FST(FST e)) (SND(FST e))) d`
    ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ;
      ASSUME `SND e = val(intern_pos s (intern_hash (FST(FST e)) (SND(FST e))) d)`] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`s:tisa_state`; `t:tisa_state`; `c:num`; `d:num`;
                `FST(FST(e:(int64#int64)#num))`; `SND(FST(e:(int64#int64)#num))`] BW_IOK_APPEND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[ARITH_RULE
        `j < 2*c ==> j < 2*(c+1) /\ ~(2*c = j) /\ ~(2*c+1 = j)`];
      ASM_SIMP_TAC[ARITH_RULE `2*c < 2*(c+1) /\ ~(2*c+1 = 2*c)`];
      ASM_SIMP_TAC[ARITH_RULE `2*c+1 < 2*(c+1)`];
      X_GEN_TAC `p:int64` THEN DISCH_TAC THEN
      ACCEPT_TAC(REWRITE_RULE[
        SPEC `p:int64` (ASSUME `!p:int64. (SND e = val p) <=>
          p = intern_pos s (intern_hash (FST(FST e)) (SND(FST e))) d`)]
        (MP (SPEC `p:int64` (CONJUNCT2 writes)) (ASSUME `val(p:int64) < val(intern_slots st)`)))];
    REWRITE_TAC[ADD_SUC] THEN ASM_REWRITE_TAC[ADD1] THEN MESON_TAC[]]);;

let TY_LIST_CERTIFIED_PREFIX_IOK = prove
 (`!i st old log ok.
      ty_list_reservation_plan st old log /\ bw_iok st old /\ ty_list_certifies_log st old ok [] log /\
      i <= LENGTH log
      ==> bw_iok (ty_list_prefix_state st old i) (old+i)`,
  INDUCT_TAC THENL
   [SIMP_TAC[TY_LIST_PREFIX_STATE_0; ADD_CLAUSES]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i < LENGTH(log:((int64#int64)#num)list) /\ i <= LENGTH log` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `i:num`]
                    TY_LIST_PREFIX_IOK_ADVANCE) THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`;
                                      `ok:int64->bool`]) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`log:((int64#int64)#num)list`; `st:tisa_state`; `old:num`; `ok:int64->bool`;
                  `[]:((int64#int64)#num)list`; `i:num`] TY_LIST_CERTIFIES_LOG_ENTRY) THEN
    ASM_REWRITE_TAC[APPEND; ty_list_typed_insert] THEN MESON_TAC[]]);;

let TY_LIST_INTERN_COUNT_WORD = prove
 (`!s. intern_count s = ty_list_word s 2 0`,
  REWRITE_TAC[intern_count; ty_list_word; WORD_ADD_0]);;

let TY_LIST_PUBLISH_PREFIX_INTERN_VIEW = prove
 (`!st old log u. ty_list_reservation_plan st old log /\ ty_list_publish_post st old (LENGTH log) 1 u
      ==> let v = ty_list_prefix_state st old (LENGTH log) in
          intern_count u = word(old + LENGTH log) /\
          intern_slots u = intern_slots v /\ tisa_len u 0 = tisa_len v 0 /\
          (!j. j < 2*(old + LENGTH log) ==> intern_word u j = intern_word v j) /\
          (!p. val p < val(intern_slots v) ==> intern_slot u p = intern_slot v p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `v = ty_list_prefix_state st old (LENGTH(log:((int64#int64)#num)list))` THEN
  let log = `log:((int64#int64)#num)list` in
  let size = `LENGTH(log:((int64#int64)#num)list)` in
  let plan = ASSUME `ty_list_reservation_plan st old (log:((int64#int64)#num)list)` in
  let published = CONJUNCTS (MP
    (SPECL [`st:tisa_state`; `old:num`; log; `u:tisa_state`] TY_LIST_PUBLISH_TABLES)
    (CONJ plan (ASSUME `ty_list_publish_post st old (LENGTH(log:((int64#int64)#num)list)) 1 u`))) in
  let prefix = CONJUNCTS (REWRITE_RULE[LET_DEF; LET_END_DEF; LIST_OF_SEQ_EQ_SELF;
    ASSUME `ty_list_prefix_state st old (LENGTH(log:((int64#int64)#num)list)) = v`]
    (MP (SPECL [`st:tisa_state`; `old:num`; log; size] TY_LIST_PREFIX_INTERN_VIEW)
        (CONJ plan (SPEC size LE_REFL)))) in
  let len r bound = CONJUNCT2 (MP (SPEC r (el 2 published)) (ARITH_RULE bound)) in
  CONJ_TAC THENL [REWRITE_TAC[TY_LIST_INTERN_COUNT_WORD; el 0 published]; ALL_TAC] THEN
  CONJ_TAC THENL [ONCE_REWRITE_TAC[el 0 prefix] THEN REWRITE_TAC[intern_slots; len `1` `1 < 3`]; ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[el 1 prefix; len `0` `0 < 3`]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN ABBREV_TAC `i = j DIV 2` THEN
    MP_TAC(SPECL [`j:num`; `2`] DIVISION) THEN ASM_REWRITE_TAC[ARITH_RULE `~(2 = 0)`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `i < old + LENGTH(log:((int64#int64)#num)list)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(intern_word u (2*i),intern_word u (2*i+1)) =
                  (intern_word v (2*i),intern_word v (2*i+1))` MP_TAC THENL
     [(let words = [intern_word; GSYM ty_list_word;
                   ARITH_RULE `8*(2*i) = 16*i /\ 8*(2*i+1) = 16*i+8`] in
      let bound = ASSUME `i < old + LENGTH(log:((int64#int64)#num)list)` in
      let v_words = REWRITE_RULE(ty_list_row_key::words) (MP (SPEC `i:num` (el 2 prefix)) bound) in
      let u_words = MP (SPEC `i:num` (el 3 published)) bound in
      REWRITE_TAC words THEN ACCEPT_TAC(TRANS u_words (SYM v_words)));
      REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
      SUBGOAL_THEN `j = 2*i \/ j = 2*i+1` (DISJ_CASES_THEN SUBST1_TAC) THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]];
    X_GEN_TAC `p:int64` THEN DISCH_TAC THEN
    let bounds = REWRITE_RULE[el 0 prefix] (ASSUME `val(p:int64) < val(intern_slots v)`) in
    let v_word = REWRITE_RULE[intern_slot; GSYM ty_list_word] (MP (SPEC `p:int64` (el 3 prefix)) bounds) in
    let u_word = MP (SPEC `val(p:int64)` (el 4 published))
       (REWRITE_RULE[INTERN_SLOTS_VAL] bounds) in
    REWRITE_TAC[intern_slot; GSYM ty_list_word] THEN ACCEPT_TAC(TRANS u_word (SYM v_word))]);;

let TY_LIST_PUBLISH_CERTIFIED_INTERN_OK = prove
 (`!st old log ok u.
      ty_list_reservation_plan st old log /\ intern_ok st /\ ty_list_certifies_log st old ok [] log /\
      ty_list_publish_post st old (LENGTH log) 1 u ==> intern_ok u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let plan = ASSUME `ty_list_reservation_plan st old (log:((int64#int64)#num)list)` in
  let size = `LENGTH(log:((int64#int64)#num)list)` in
  let log = `log:((int64#int64)#num)list` in
  let count = `old + LENGTH(log:((int64#int64)#num)list)` in
  let bounded = MATCH_MP TY_LIST_PLAN_COUNT_BOUND plan in
  let old_word = el 1 (CONJUNCTS(REWRITE_RULE[ty_list_reservation_plan] plan)) in
  let initial_count = TRANS (SPEC `st:tisa_state` TY_LIST_INTERN_COUNT_WORD) old_word in
  let count_value n th bound =
    TRANS (AP_TERM `val:int64->num` th) (MP (SPEC n TISA_VAL_WORD_EXACT) bound) in
  let old_value = count_value `old:num` initial_count
    (MATCH_MP (ARITH_RULE `a+b < n ==> a < n`) bounded) in
  let initial_ok = REWRITE_RULE[INTERN_OK_BW; old_value] (ASSUME `intern_ok st`) in
  let view = REWRITE_RULE[LET_DEF; LET_END_DEF] (MP
    (SPECL [`st:tisa_state`; `old:num`; log; `u:tisa_state`] TY_LIST_PUBLISH_PREFIX_INTERN_VIEW)
    (CONJ plan (ASSUME `ty_list_publish_post st old (LENGTH(log:((int64#int64)#num)list)) 1 u`))) in
  let prefix_ok = MP
    (SPECL [size; `st:tisa_state`; `old:num`; log; `ok:int64->bool`] TY_LIST_CERTIFIED_PREFIX_IOK)
    (CONJ plan (CONJ initial_ok
      (CONJ (ASSUME `ty_list_certifies_log st old ok [] (log:((int64#int64)#num)list)`)
            (SPEC size LE_REFL)))) in
  let final_ok = MP (SPECL [`ty_list_prefix_state st old (LENGTH(log:((int64#int64)#num)list))`;
                           `u:tisa_state`; count] BW_IOK_TRANSFER) (CONJ prefix_ok (CONJUNCT2 view)) in
  REWRITE_TAC[INTERN_OK_BW; count_value count (CONJUNCT1 view) bounded] THEN ACCEPT_TAC final_ok);;
