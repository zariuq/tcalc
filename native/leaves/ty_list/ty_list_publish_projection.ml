(* Recover the exact row, slot, count and return words of publication. *)

needs "native/leaves/ty_list/ty_list_log.ml";;

let TY_LOG_SLOT_LOOKUP = prove
 (`!(log:(A#num)list) bound slots old p.
      ty_log_ok log bound slots
      ==> ty_log_slot log old slots p = ty_log_lookup log old p (slots p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_log_ok; ty_log_slot] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC TY_LOG_LOOKUP_UNTOUCHED THEN REWRITE_TAC[MEM_MAP] THEN
  UNDISCH_TAC `ALL (\e:A#num. SND e < bound /\ slots(SND e) = 0) log` THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let TY_LOG_LIST_OF_SEQ_SPLIT = prove
 (`!(f:num->A) i n. list_of_seq f (i + n) =
      APPEND (list_of_seq f i) (list_of_seq (\j. f(i+j)) n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_of_seq; ADD_CLAUSES; APPEND_NIL; GSYM APPEND_ASSOC]);;

let TY_LOG_OK_PREFIX = prove
 (`!(log:(A#num)list) i bound slots.
      ty_log_ok log bound slots /\ i <= LENGTH log
      ==> ty_log_ok (list_of_seq (\j. EL j log) i) bound slots`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty_log_ok (APPEND (list_of_seq (\j. EL j (log:(A#num)list)) i)
                                  (list_of_seq (\j. EL (i+j) log) (LENGTH log - i))) bound slots` MP_TAC THENL
   [REWRITE_TAC[GSYM TY_LOG_LIST_OF_SEQ_SPLIT] THEN
    SUBGOAL_THEN `i + (LENGTH(log:(A#num)list) - i) = LENGTH log` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[LIST_OF_SEQ_EQ_SELF]];
    REWRITE_TAC[ty_log_ok; ALL_APPEND; PAIRWISE_APPEND] THEN MESON_TAC[]]);;

let TY_LOG_LOOKUP_APPEND = prove
 (`!(first:(A#num)list) rest old p v.
      ty_log_lookup (APPEND first rest) old p v =
        ty_log_lookup rest (old + LENGTH first) p (ty_log_lookup first old p v)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; ty_log_lookup; LENGTH; ADD_CLAUSES;
                  ARITH_RULE `old + SUC n = SUC old + n`]);;

needs "native/leaves/ty_list/ty_list_reservations.ml";;

let ty_list_prefix_state = new_definition
 `ty_list_prefix_state st old i = TState (tregs st) (ty_list_commit_prefix st old i)`;;

(* The publisher's intermediate table writes preserve the frame and log. *)
let TY_LIST_COMMIT_PREFIX_VIEW = prove
 (`!i st old n. ty_list_commit_ready st old n /\ i <= n
      ==> ty_list_commit_view st (ty_list_prefix_state st old i)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[ty_list_prefix_state; ty_list_commit_prefix; ty_list_commit_view; tregs; tmem]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `v = ty_list_prefix_state st old i` THEN
  SUBGOAL_THEN `ty_list_commit_view st v /\ i < n` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `i < n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "v" THEN
    FIRST_ASSUM(MP_TAC o SPECL [`st:tisa_state`; `old:num`; `n:num`] o check (is_forall o concl)) THEN
    ASM_SIMP_TAC[LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_commit_ready v old n /\ ty_list_commit_geometry st` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC (SPECL [`st:tisa_state`; `v:tisa_state`; `old:num`; `n:num`] TY_LIST_READY_AFTER_VIEW) THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[ty_list_commit_ready]];
    ALL_TAC] THEN
  let vi = CONJ (ASSUME `ty_list_commit_ready v old n`) (ASSUME `i < n`) in
  STRIP_ASSUME_TAC(MP (SPECL [`v:tisa_state`; `old:num`; `n:num`; `i:num`] TY_LIST_READY_ITER_BOUNDS) vi) THEN
  MP_TAC(SPECL [`st:tisa_state`; `v:tisa_state`; `old:num`; `n:num`; `i:num`] TY_LIST_READY_RESERVED_SLOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  MATCH_MP_TAC (SPECL [`st:tisa_state`; `v:tisa_state`;
    `ty_list_prefix_state st old (SUC i)`] TY_LIST_COMMIT_VIEW_TRANS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `tregs v 0 = tregs st 0` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[ty_list_prefix_state; tregs]; ALL_TAC] THEN
  REWRITE_TAC[ty_list_commit_view; ty_list_prefix_state; ty_list_commit_prefix; tregs; tmem] THEN
  REWRITE_TAC[GSYM ty_list_prefix_state] THEN ASM_REWRITE_TAC[ty_list_outside] THEN
  X_GEN_TAC `a:int64` THEN STRIP_TAC THEN
  MATCH_MP_TAC (SPECL [`v:tisa_state`; `old:num`; `i:num`; `ty_list_reserved_slot st i`; `a:int64`]
                      TY_LIST_COMMIT_ROW_FRAME) THEN
  let vp = CONJUNCT1(REWRITE_RULE[ty_list_commit_ready] (ASSUME `ty_list_commit_ready v old n`)) in
  let region = el 1 (CONJUNCTS (REWRITE_RULE[ty_list_commit_geometry] vp)) in
  MP_TAC(SPEC `0` region) THEN MP_TAC(SPEC `1` region) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < 3 /\ 1 < 3`] THEN MESON_TAC[]);;

(* Compare aligned slots in one table, or in physically disjoint tables. *)
let TY_LIST_TABLE_STORE_READ = prove
 (`!st u r q j i x.
      ty_list_commit_geometry st /\ r < 3 /\ q < 3 /\
      (r = q \/ ty_list_regions_apart st r q) /\
      8 * j + 8 <= val(tisa_len st r) /\ 8 * i + 8 <= val(tisa_len st q)
      ==> tisa_read (tisa_store (word_add (tisa_base st r) (word(8 * j))) 8 x u)
                   (word_add (tisa_base st q) (word(8 * i))) 8 =
          if r = q /\ j = i then x else tisa_read u (word_add (tisa_base st q) (word(8 * i))) 8`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let geo = el 1 (CONJUNCTS(REWRITE_RULE[ty_list_commit_geometry] (ASSUME `ty_list_commit_geometry st`))) in
  MP_TAC(SPEC `r:num` geo) THEN MP_TAC(SPEC `q:num` geo) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `val(word_add (tisa_base st r) (word(8 * j)):int64) = val(tisa_base st r) + 8 * j /\
                val(word_add (tisa_base st q) (word(8 * i)):int64) = val(tisa_base st q) + 8 * i` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `r:num = q` THEN ASM_REWRITE_TAC[] THENL
   [SUBST_ALL_TAC(ASSUME `r:num = q`) THEN ASM_CASES_TAC `j:num = i` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC TISA_READ_STORE_SAME THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC TISA_READ_STORE_APART THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    MATCH_MP_TAC TISA_READ_STORE_APART THEN
    MP_TAC(REWRITE_RULE[ty_list_regions_apart] (ASSUME `r:num = q \/ ty_list_regions_apart st r q`)) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let TY_LIST_COMMIT_STEP_WORD = prove
 (`!st old log i q j.
      ty_list_reservation_plan st old log /\ i < LENGTH log /\
      q < 2 /\ 8 * j + 8 <= val(tisa_len st q)
      ==> let e = EL i log in
          ty_list_word (ty_list_prefix_state st old (SUC i)) q (8 * j) =
            if 1 = q /\ SND e = j then word(SUC(old + i))
            else if 0 = q /\ 2 * (old + i) + 1 = j then SND(FST e)
            else if 0 = q /\ 2 * (old + i) = j then FST(FST e)
            else ty_list_word (ty_list_prefix_state st old i) q (8 * j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  let plan = ASSUME `ty_list_reservation_plan st old (log:((int64#int64)#num)list)` in
  let ready = MATCH_MP TY_LIST_RESERVATION_PLAN_READY plan in
  ASSUME_TAC ready THEN ASSUME_TAC(CONJUNCT1(REWRITE_RULE[ty_list_commit_ready] ready)) THEN
  STRIP_ASSUME_TAC(MP (SPECL [`st:tisa_state`; `old:num`; `LENGTH(log:((int64#int64)#num)list)`; `i:num`]
                              TY_LIST_READY_ITER_BOUNDS)
                      (CONJ ready (ASSUME `i < LENGTH(log:((int64#int64)#num)list)`))) THEN
  ABBREV_TAC `e = EL i (log:((int64#int64)#num)list)` THEN
  ABBREV_TAC `v = ty_list_prefix_state st old i` THEN
  ABBREV_TAC `u = ty_list_prefix_state st old (SUC i)` THEN
  SUBGOAL_THEN `ty_list_commit_view st v /\ ty_list_commit_view st u` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN EXPAND_TAC "u" THEN CONJ_TAC THEN
    MATCH_MP_TAC TY_LIST_COMMIT_PREFIX_VIEW THEN
    EXISTS_TAC `LENGTH(log:((int64#int64)#num)list)` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_reserved_slot st i = SND(e:(int64#int64)#num) /\
                ty_list_word st 7 (128 + 32 * i) = FST(FST e) /\
                ty_list_word st 7 (128 + 32 * i + 8) = SND(FST e)` STRIP_ASSUME_TAC THENL
   [(let pieces = CONJUNCTS(REWRITE_RULE[ty_list_reservation_plan; ty_list_log_rep] plan) in
     MP_TAC(SPEC `i:num` (el 5 pieces)) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN `8 * SND(e:(int64#int64)#num) + 8 <= val(tisa_len st 1)` ASSUME_TAC THENL
   [ACCEPT_TAC(REWRITE_RULE[ASSUME `ty_list_reserved_slot st i = SND(e:(int64#int64)#num)`]
               (ASSUME `8 * ty_list_reserved_slot st i + 8 <= val(tisa_len st 1)`));
    ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_word v 7 (128 + 32 * i) = FST(FST(e:(int64#int64)#num)) /\
                ty_list_word v 7 (128 + 32 * i + 8) = SND(FST e)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun off -> MP_TAC(SPECL [`st:tisa_state`; `v:tisa_state`; `7`; off]
                                         TY_LIST_COMMIT_VIEW_WORD)) [`128 + 32 * i`; `128 + 32 * i + 8`] THEN
    ASM_SIMP_TAC[ARITH_RULE `7 = 2 \/ 7 = 7`;
       ARITH_RULE `128 + 32 * i + 24 <= w ==> (128 + 32 * i) + 8 <= w /\ (128 + 32 * i + 8) + 8 <= w`] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!r. r < 12 ==> tisa_base v r = tisa_base st r /\ tisa_base u r = tisa_base st r`
    ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MAP_EVERY (fun t -> MP_TAC(SPECL [`st:tisa_state`; t; `r:num`] TY_LIST_COMMIT_VIEW_REGIONS))
      [`v:tisa_state`; `u:tisa_state`] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `w = tisa_store (word_add (tisa_base st 1) (word(8 * SND(e:(int64#int64)#num)))) 8
                 (word(SUC(old + i)))
                 (tisa_store (word_add (tisa_base st 0) (word(8 * (2 * (old + i) + 1)))) 8
                    (SND(FST e))
                    (tisa_store (word_add (tisa_base st 0) (word(8 * (2 * (old + i))))) 8
                      (FST(FST e)) v))` THEN
  SUBGOAL_THEN `tmem u = tmem w` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN EXPAND_TAC "w" THEN
    REWRITE_TAC[ty_list_prefix_state; tmem; ty_list_commit_prefix] THEN
    REWRITE_TAC[GSYM ty_list_prefix_state] THEN
    ASM_SIMP_TAC[ty_list_commit_row_memory; ARITH_RULE `0 < 12 /\ 1 < 12`;
      ARITH_RULE `16 * r = 8 * (2 * r) /\ 16 * r + 8 = 8 * (2 * r + 1)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a:int64. tisa_read u a 8 = tisa_read w a 8` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tisa_read]; ALL_TAC] THEN
  SUBGOAL_THEN `(0 = q \/ ty_list_regions_apart st 0 q) /\ (1 = q \/ ty_list_regions_apart st 1 q)`
    (CONJUNCTS_THEN ASSUME_TAC) THENL
   [(let of_geometry = CONJUNCTS(REWRITE_RULE[ty_list_commit_geometry]
      (ASSUME `ty_list_commit_geometry st`)) in
    MP_TAC(ARITH_RULE `q < 2 ==> q = 0 \/ q = 1`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[ty_list_regions_apart] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(REWRITE_RULE[ty_list_regions_apart] (el 3 of_geometry)) THEN MESON_TAC[]);
    ALL_TAC] THEN
  ASM_SIMP_TAC[ty_list_word; ARITH_RULE `q < 2 ==> q < 12`] THEN EXPAND_TAC "w" THEN
  ASM_SIMP_TAC[TY_LIST_TABLE_STORE_READ; ARITH_RULE `0 < 3 /\ 1 < 3 /\ (q < 2 ==> q < 3)`;
     ARITH_RULE `16 * r + 16 <= n ==> 8 * (2 * r) + 8 <= n /\ 8 * (2 * r + 1) + 8 <= n`]);;

let TY_LIST_PREFIX_STATE_0 = prove
 (`!st old. ty_list_prefix_state st old 0 = st`,
  MATCH_MP_TAC tisa_state_INDUCT THEN REWRITE_TAC[ty_list_prefix_state; ty_list_commit_prefix; tregs; tmem]);;

let TY_LIST_COMMIT_PREFIX_LOOKUP = prove
 (`!i st old log p.
      ty_list_reservation_plan st old log /\ i <= LENGTH log /\ 8 * p + 8 <= val(tisa_len st 1)
      ==> ty_list_word (ty_list_prefix_state st old i) 1 (8 * p) =
          word(ty_log_lookup (list_of_seq (\j. EL j log) i) old p (val(ty_list_word st 1 (8 * p))))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[TY_LIST_PREFIX_STATE_0; list_of_seq; ty_log_lookup; WORD_VAL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i < LENGTH(log:((int64#int64)#num)list) /\ i <= LENGTH log` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `i:num`; `1`; `p:num`]
                 TY_LIST_COMMIT_STEP_WORD) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; ARITH_RULE `1 < 2 /\ ~(0 = 1)`] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[list_of_seq; TY_LOG_LOOKUP_APPEND; LENGTH_LIST_OF_SEQ; ty_log_lookup; BETA_THM] THEN
  ASM_CASES_TAC `SND(EL i (log:((int64#int64)#num)list)) = p` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let TY_LIST_COMMIT_PREFIX_ROW = prove
 (`!i st old log j.
      ty_list_reservation_plan st old log /\ i <= LENGTH log /\ j < old + i
      ==> (ty_list_word (ty_list_prefix_state st old i) 0 (16 * j),
           ty_list_word (ty_list_prefix_state st old i) 0 (16 * j + 8)) =
          if j < old then (ty_list_word st 0 (16 * j),ty_list_word st 0 (16 * j + 8))
          else FST(EL (j - old) log)`,
  INDUCT_TAC THENL
   [SIMP_TAC[TY_LIST_PREFIX_STATE_0; ADD_CLAUSES]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i < LENGTH(log:((int64#int64)#num)list) /\ i <= LENGTH log` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `16 * (old + LENGTH(log:((int64#int64)#num)list)) <= val(tisa_len st 0)` ASSUME_TAC THENL
   [(let p = ASSUME `ty_list_reservation_plan st old (log:((int64#int64)#num)list)` in
     MP_TAC(el 5(CONJUNCTS(REWRITE_RULE[ty_list_reservation_plan] p))) THEN
     REWRITE_TAC[LE_RDIV_EQ; ARITH_EQ] THEN ARITH_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `8 * (2 * j) + 8 <= val(tisa_len st 0) /\ 8 * (2 * j + 1) + 8 <= val(tisa_len st 0)`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `16 * j = 8 * (2 * j) /\ 16 * j + 8 = 8 * (2 * j + 1)`] THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `i:num`;
                                    `0`; t] TY_LIST_COMMIT_STEP_WORD)) [`2 * j`; `2 * j + 1`] THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; ARITH_RULE `0 < 2 /\ ~(1 = 0)`] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `j = old + i` THENL
   [ASM_REWRITE_TAC[ADD_SUB2; ARITH_RULE `~(old + i < old) /\ ~(x + 1 = x)`; PAIR];
    SUBGOAL_THEN `j < old + i` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[ARITH_RULE `j < r ==> ~(2 * r = 2 * j) /\ ~(2 * r + 1 = 2 * j) /\
                                     ~(2 * r = 2 * j + 1) /\ ~(2 * r + 1 = 2 * j + 1)`] THEN
    REWRITE_TAC[GSYM(ARITH_RULE `16 * j = 8 * (2 * j) /\ 16 * j + 8 = 8 * (2 * j + 1)`)] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let TY_LIST_COMMIT_PREFIX_SLOT = prove
 (`!i st old log p.
      ty_list_reservation_plan st old log /\ i <= LENGTH log /\ p < val(tisa_len st 1) DIV 8
      ==> ty_list_word (ty_list_prefix_state st old i) 1 (8 * p) =
          word(ty_log_slot (list_of_seq (\j. EL j log) i) old (\j. val(ty_list_word st 1 (8 * j))) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `8 * p + 8 <= val(tisa_len st 1)` ASSUME_TAC THENL
   [UNDISCH_TAC `p < val(tisa_len st 1) DIV 8` THEN
    REWRITE_TAC[ARITH_RULE `p < n <=> p + 1 <= n`; LE_RDIV_EQ; ARITH_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  let plan = ASSUME `ty_list_reservation_plan st old (log:((int64#int64)#num)list)` in
  let capacity = `val(tisa_len st 1) DIV 8` in
  let slots = `\j. val(ty_list_word st 1 (8 * j))` in
  let log = `log:((int64#int64)#num)list` in
  SUBGOAL_THEN `ty_log_ok (list_of_seq (\j. EL j (log:((int64#int64)#num)list)) i)
                  (val(tisa_len st 1) DIV 8) (\j. val(ty_list_word st 1 (8 * j)))` ASSUME_TAC THENL
   [MATCH_MP_TAC (ISPECL [log; `i:num`; capacity; slots] TY_LOG_OK_PREFIX) THEN
    ASM_REWRITE_TAC[] THEN ACCEPT_TAC(el 4 (CONJUNCTS(REWRITE_RULE[ty_list_reservation_plan] plan)));
    ALL_TAC] THEN
  MP_TAC(SPECL [`i:num`; `st:tisa_state`; `old:num`; log; `p:num`] TY_LIST_COMMIT_PREFIX_LOOKUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`list_of_seq (\j. EL j (log:((int64#int64)#num)list)) i`;
                 capacity; slots; `old:num`; `p:num`] TY_LOG_SLOT_LOOKUP) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
needs "native/leaves/ty_list/ty_list_publish.ml";;

let ty_list_set_count = new_definition
 `ty_list_set_count st n = tisa_store (tisa_base st 2) 8 (word n) st`;;

let TY_LIST_COUNT_STORE_FRAME = prove
 (`!st n. ty_list_commit_geometry st
      ==> tregs (ty_list_set_count st n) = tregs st /\
          (!q. q < 12 ==> tisa_base (ty_list_set_count st n) q = tisa_base st q /\
                           tisa_len (ty_list_set_count st n) q = tisa_len st q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ty_list_set_count; TISA_TREGS_STORE] THEN
  let geo = CONJUNCTS(REWRITE_RULE[ty_list_commit_geometry] (ASSUME `ty_list_commit_geometry st`)) in
  ASSUME_TAC(hd geo) THEN ASSUME_TAC(el 6 geo) THEN
  STRIP_ASSUME_TAC(MP (SPEC `2` (el 1 geo)) (ARITH_RULE `2 < 3 \/ 2 = 7`)) THEN
  MP_TAC(SPECL [`tisa_base st 2`; `8`; `word n:int64`; `st:tisa_state`] TISA_STORE_KEEPS_FRAME) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ty_list_frame_apart]) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; MESON_TAC[]]);;

let TY_LIST_COUNT_STORE_READ = prove
 (`!st n q i. ty_list_commit_geometry st /\ q < 3 /\ 8 * i + 8 <= val(tisa_len st q)
      ==> ty_list_word (ty_list_set_count st n) q (8 * i) =
          if 2 = q /\ 0 = i then word n else ty_list_word st q (8 * i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 = q \/ ty_list_regions_apart st 2 q` ASSUME_TAC THENL
   [(let geo = CONJUNCTS(REWRITE_RULE[ty_list_commit_geometry] (ASSUME `ty_list_commit_geometry st`)) in
    MP_TAC(ARITH_RULE `q < 3 ==> q = 0 \/ q = 1 \/ q = 2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[ty_list_regions_apart] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MAP_EVERY (MP_TAC o REWRITE_RULE[ty_list_regions_apart]) [el 4 geo; el 5 geo] THEN MESON_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN `tisa_base (ty_list_set_count st n) q = tisa_base st q` ASSUME_TAC THENL
   [MP_TAC(SPECL [`st:tisa_state`; `n:num`] TY_LIST_COUNT_STORE_FRAME) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ARITH_RULE `q < 3 ==> q < 12`]; ALL_TAC] THEN
  let write = SPECL [`st:tisa_state`; `st:tisa_state`; `2`; `q:num`; `0`; `i:num`; `word n:int64`]
                     TY_LIST_TABLE_STORE_READ in
  MP_TAC(REWRITE_RULE[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0] write) THEN
  ASSUME_TAC(el 6(CONJUNCTS(REWRITE_RULE[ty_list_commit_geometry] (ASSUME `ty_list_commit_geometry st`)))) THEN
  ASM_REWRITE_TAC[ty_list_word; ty_list_set_count; ARITH_RULE `2 < 3`]);;

let TY_LIST_FINISH_TABLE_VIEW = prove
 (`!st old n. ty_list_commit_geometry st /\ ty_list_word st 2 0 = word old
      ==> (!r. r < 3 ==> tisa_base (ty_list_finish_state st old n) r = tisa_base st r /\
                          tisa_len (ty_list_finish_state st old n) r = tisa_len st r) /\
          tisa_fword (ty_list_finish_state st old n) 19 = ty_list_word st 7 64 /\
          (!q i. q < 3 /\ 8 * i + 8 <= val(tisa_len st q)
                 ==> ty_list_word (ty_list_finish_state st old n) q (8 * i) =
                         if 2 = q /\ 0 = i then word(old + n) else ty_list_word st q (8 * i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ty_list_finish_state; GSYM ty_list_set_count] THEN
  ABBREV_TAC `v = if n = 0 then st else ty_list_set_count st (old + n)` THEN
  let context = ASSUME `(if n = 0 then st else ty_list_set_count st (old + n)) = v` in
  SUBGOAL_THEN `tregs v 0 = tregs st 0 /\
                (!r. r < 12 ==> tisa_base v r = tisa_base st r /\ tisa_len v r = tisa_len st r)`
    STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `n = 0` THENL
     [REWRITE_TAC[GSYM(REWRITE_RULE[ASSUME `n = 0`] context)];
      (let store = MP (SPECL [`st:tisa_state`; `old + n:num`] TY_LIST_COUNT_STORE_FRAME)
                     (ASSUME `ty_list_commit_geometry st`) in
       REWRITE_TAC[GSYM(REWRITE_RULE[ASSUME `~(n = 0)`] context);
         AP_THM (CONJUNCT1 store) `0`; CONJUNCT2 store])];
    ALL_TAC] THEN
  let geo = CONJUNCTS(REWRITE_RULE[ty_list_commit_geometry] (ASSUME `ty_list_commit_geometry st`)) in
  let space = REWRITE_RULE[GSYM(ASSUME `tregs v 0 = tregs st 0`)] (hd geo) in
  let frame = CONJUNCTS(MP (SPECL [`1`; `ty_list_word st 7 64`; `v:tisa_state`] TISA_FINST_VIEW) space) in
  MAP_EVERY ASSUME_TAC frame THEN
  ASM_SIMP_TAC[ARITH_RULE `19 < 24 /\ (r < 3 ==> r < 9 /\ r < 12)`] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `i:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ty_list_word (tisa_finst 1 (ty_list_word st 7 64) v) q (8 * i) = ty_list_word v q (8 * i)`
    (fun th -> REWRITE_TAC[th]) THENL
   [(let reads = map (REWRITE_RULE[ty_list_word]) frame in
     MAP_EVERY ASSUME_TAC reads THEN REWRITE_TAC[ty_list_word] THEN
     ASM_SIMP_TAC[ARITH_RULE `q < 3 ==> q < 9 /\ q < 12`] THEN
     MATCH_MP_TAC (SPEC `word_add (tisa_base st q) (word(8 * i)):int64` (el 3 reads))) THEN
    STRIP_ASSUME_TAC(MP (SPEC `q:num` (el 1 geo))
      (DISJ1 (ASSUME `q < 3`) `q = 7`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ty_list_frame_apart]) THEN
    SUBGOAL_THEN `val(word_add (tisa_base st q) (word(8 * i)):int64) = val(tisa_base st q) + 8 * i`
      ASSUME_TAC THENL [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC; ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ASM_CASES_TAC `n = 0` THENL
     [REWRITE_TAC[GSYM(REWRITE_RULE[ASSUME `n = 0`] context)] THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
      COND_CASES_TAC THENL
       [MAP_EVERY (SUBST1_TAC o SYM) (CONJUNCTS(ASSUME `2 = q /\ 0 = i`)) THEN
        REWRITE_TAC[MULT_CLAUSES] THEN ACCEPT_TAC(ASSUME `ty_list_word st 2 0 = word old`);
        REFL_TAC];
      REWRITE_TAC[GSYM(REWRITE_RULE[ASSUME `~(n = 0)`] context)] THEN
      MATCH_MP_TAC TY_LIST_COUNT_STORE_READ THEN ASM_REWRITE_TAC[]]]);;

let TY_LIST_PUBLISH_TABLES = prove
 (`!st old log u.
      ty_list_reservation_plan st old log /\ ty_list_publish_post st old (LENGTH log) 1 u
      ==> ty_list_word u 2 0 = word(old + LENGTH log) /\
          tisa_fword u 19 = ty_list_word st 7 64 /\
          (!r. r < 3 ==> tisa_base u r = tisa_base st r /\ tisa_len u r = tisa_len st r) /\
          (!j. j < old + LENGTH log
               ==> (ty_list_word u 0 (16 * j),ty_list_word u 0 (16 * j + 8)) =
                   if j < old then (ty_list_word st 0 (16 * j),ty_list_word st 0 (16 * j + 8))
                   else FST(EL (j - old) log)) /\
          (!p. p < val(tisa_len st 1) DIV 8
               ==> ty_list_word u 1 (8 * p) = word(ty_log_slot log old (\j. val(ty_list_word st 1 (8 * j))) p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC `n = LENGTH(log:((int64#int64)#num)list)` THEN
  ABBREV_TAC `v = ty_list_prefix_state st old n` THEN
  ABBREV_TAC `f = ty_list_finish_state v old n` THEN
  let ready = REWRITE_RULE[ASSUME `LENGTH(log:((int64#int64)#num)list) = n`]
     (MATCH_MP TY_LIST_RESERVATION_PLAN_READY
       (ASSUME `ty_list_reservation_plan st old (log:((int64#int64)#num)list)`)) in
  let geometry = CONJUNCT1(REWRITE_RULE[ty_list_commit_ready] ready) in
  ASSUME_TAC ready THEN ASSUME_TAC geometry THEN
  let geo = CONJUNCTS(REWRITE_RULE[ty_list_commit_geometry] geometry) in
  ASSUME_TAC(el 6 geo) THEN ASSUME_TAC(el 7 geo) THEN
  SUBGOAL_THEN `ty_list_commit_view st v` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN MATCH_MP_TAC(SPECL [`n:num`; `st:tisa_state`; `old:num`; `n:num`]
                                     TY_LIST_COMMIT_PREFIX_VIEW) THEN ASM_REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_commit_geometry v` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL [`st:tisa_state`; `v:tisa_state`] TY_LIST_COMMIT_VIEW_GEOMETRY) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_word v 2 0 = word old /\ ty_list_word v 7 64 = ty_list_word st 7 64`
    STRIP_ASSUME_TAC THENL
   [ASSUME_TAC(el 1 (CONJUNCTS(REWRITE_RULE[ty_list_commit_ready] ready))) THEN
    MP_TAC(SPECL [`st:tisa_state`; `v:tisa_state`; `2`; `0`] TY_LIST_COMMIT_VIEW_WORD) THEN
    MP_TAC(SPECL [`st:tisa_state`; `v:tisa_state`; `7`; `64`] TY_LIST_COMMIT_VIEW_WORD) THEN
    ASM_SIMP_TAC[ARITH_RULE `2 = 2 \/ 2 = 7`; ARITH_RULE `7 = 2 \/ 7 = 7`;
      ARITH_RULE `0 + 8 = 8`; ARITH_RULE `256 <= k ==> 64 + 8 <= k`] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `tregs u 0 = tregs f 0 /\ tmem u = tmem f` STRIP_ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[ty_list_publish_post; GSYM ty_list_prefix_state]
      (ASSUME `ty_list_publish_post st old n 1 u`)) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "f" THEN EXPAND_TAC "v" THEN
    REWRITE_TAC[ty_list_finish_state; TISA_TREGS_FINST] THEN COND_CASES_TAC THEN
    REWRITE_TAC[TISA_TREGS_STORE; ty_list_prefix_state; tregs];
    ALL_TAC] THEN
  STRIP_ASSUME_TAC(MATCH_MP TISA_SAME_VIEW
    (CONJ(ASSUME `tregs u 0 = tregs f 0`) (ASSUME `tmem u = tmem f`))) THEN
  SUBGOAL_THEN `!r i. ty_list_word u r i = ty_list_word f r i` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ty_list_word]; ALL_TAC] THEN
  MP_TAC(SPECL [`v:tisa_state`; `old:num`; `n:num`] TY_LIST_FINISH_TABLE_VIEW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!r. r < 3 ==> tisa_base v r = tisa_base st r /\ tisa_len v r = tisa_len st r`
    ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(SPECL [`st:tisa_state`; `v:tisa_state`; `r:num`]
      TY_LIST_COMMIT_VIEW_REGIONS) THEN ASM_SIMP_TAC[ARITH_RULE `r < 3 ==> r < 12`]; ALL_TAC] THEN
  SUBGOAL_THEN `!q i. q < 2 /\ 8 * i + 8 <= val(tisa_len st q)
                    ==> ty_list_word f q (8 * i) = ty_list_word v q (8 * i)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ARITH_RULE `q < 2 ==> q < 3 /\ ~(2 = q)`]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[ARITH_RULE `0 = 8 * 0`] THEN ASM_SIMP_TAC[ARITH_RULE `2 < 3 /\ 8 * 0 + 8 = 8`];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `8 * (2 * j) + 8 <= val(tisa_len st 0) /\ 8 * (2 * j + 1) + 8 <= val(tisa_len st 0)`
      STRIP_ASSUME_TAC THENL
     [ASSUME_TAC(el 5(CONJUNCTS(REWRITE_RULE[ty_list_commit_ready] ready))) THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `j:num`]
                  TY_LIST_COMMIT_PREFIX_ROW) THEN
    REWRITE_TAC[ARITH_RULE `16 * j = 8 * (2 * j) /\ 16 * j + 8 = 8 * (2 * j + 1)`] THEN
    ASM_SIMP_TAC[LE_REFL; ARITH_RULE `0 < 2`];
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `8 * p + 8 <= val(tisa_len st 1)` ASSUME_TAC THENL
     [UNDISCH_TAC `p < val(tisa_len st 1) DIV 8` THEN
      REWRITE_TAC[ARITH_RULE `p < k <=> p + 1 <= k`; LE_RDIV_EQ; ARITH_EQ] THEN ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `p:num`]
                  TY_LIST_COMMIT_PREFIX_SLOT) THEN
    ASM_SIMP_TAC[LE_REFL; ARITH_RULE `1 < 2`] THEN EXPAND_TAC "n" THEN REWRITE_TAC[LIST_OF_SEQ_EQ_SELF]]);;
