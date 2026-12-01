(* The two physical words of a list cell decode to the row used by the
   driver's type-list contract. *)

needs "native/hol/plan_row_keys.ml";;
needs "native/hol/plan_table_words.ml";;
needs "native/leaves/ty_list/ty_list_publish_interner.ml";;

let TY_LIST_PACKED_CELL = prove
 (`!a:int64 b:num.
      val a < 2 EXP 60 /\ b < 2 EXP 64
      ==> pl_key (val(ty_list_cons_tag a)) (val(word b:int64)) = (3,val a,b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(ty_list_cons_tag a) = 3 + 8 * val(a:int64)` SUBST1_TAC THENL
   [SUBGOAL_THEN `val(word_shl (a:int64) 3) = 8 * val a` ASSUME_TAC THENL
     [MP_TAC(SPECL [`a:int64`; `3`] TISA_VAL_SHL_EXACT) THEN
      REWRITE_TAC[ARITH_RULE `2 EXP 3 = 8`] THEN ASM_ARITH_TAC;
      REWRITE_TAC[ty_list_cons_tag] THEN
      MP_TAC(SPECL [`word_shl (a:int64) 3`; `word 3:int64`] TISA_VAL_ADD_EXACT) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC (DEPTH_CONV WORD_RED_CONV) THEN ASM_ARITH_TAC];
    ASM_SIMP_TAC[PL_KEY_PACK; TISA_VAL_WORD_EXACT; ARITH_RULE `3 < 8`]]);;

let TY_LIST_CHAIN_INDEX = prove
 (`!xs n rows i. ty_list_chain xs n rows i ==> i < n`,
  LIST_INDUCT_TAC THEN SIMP_TAC[ty_list_chain]);;

let TY_LIST_CHAIN_DECODE = prove
 (`!xs n rows i D.
      ty_list_chain xs n rows i /\ ALL (\a:int64. val a < 2 EXP 60) xs /\ n < 2 EXP 64 /\ LENGTH D = n /\
      (!j. j < n ==> EL j D = pl_key (val(FST(rows j))) (val(SND(rows j))))
      ==> pl_tyids D i (MAP (val:int64->num) xs)`,
  let row = MP (SPEC `i:num` (ASSUME
    `!j. j < n ==> EL j D = pl_key (val(FST((rows:num->int64#int64) j))) (val(SND(rows j)))`))
    (ASSUME `i:num < n`) in
  LIST_INDUCT_TAC THEN REWRITE_TAC[ty_list_chain; ALL; MAP; pl_tyids] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THENL
   [ACCEPT_TAC(CONV_RULE (DEPTH_CONV WORD_RED_CONV THENC NUM_REDUCE_CONV)
     (REWRITE_RULE[ASSUME `(rows:num->int64#int64) i = (word 2,word 0)`; FST; SND; pl_key] row));
    FIRST_X_ASSUM(X_CHOOSE_THEN `tail:num` (CONJUNCTS_THEN ASSUME_TAC) o check (is_exists o concl)) THEN
    EXISTS_TAC `tail:num` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `tail < 2 EXP 64` ASSUME_TAC THENL
       [FIRST_ASSUM(ASSUME_TAC o MATCH_MP TY_LIST_CHAIN_INDEX) THEN ASM_ARITH_TAC; ALL_TAC] THEN
      (let actual = REWRITE_RULE[ASSUME `(rows:num->int64#int64) i = (ty_list_cons_tag h,word tail)`; FST; SND] row in
      let decoded = MP (SPECL [`h:int64`; `tail:num`] TY_LIST_PACKED_CELL)
        (CONJ (ASSUME `val(h:int64) < 2 EXP 60`) (ASSUME `tail < 2 EXP 64`)) in
      ACCEPT_TAC(TRANS actual decoded));
      FIRST_ASSUM(MATCH_MP_TAC o SPECL [`n:num`; `rows:num->int64#int64`; `tail:num`; `D:(num#num#num)list`]) THEN
      ASM_REWRITE_TAC[]]]);;

let TY_LIST_LOG_KEY_PREFIX = prove
 (`!st old log i j. j < old + i
      ==> ty_list_row_key st old (list_of_seq (\k. EL k log) i) j = ty_list_row_key st old log j`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ty_list_row_key] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `j - old < i` ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[EL_LIST_OF_SEQ]]);;

let TY_LIST_PUBLISHED_KEYS = prove
 (`!st old log u.
      ty_list_reservation_plan st old log /\ ty_list_publish_post st old (LENGTH log) 1 u
      ==> val(intern_count u) = old + LENGTH log /\ tisa_fword u 19 = ty_list_word st 7 64 /\
          (!i. i < old + LENGTH log
              ==> EL i (pl_rows3 u 0 (val(intern_count u))) =
                  pl_key (val(FST(ty_list_row_key st old log i))) (val(SND(ty_list_row_key st old log i))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let plan = ASSUME `ty_list_reservation_plan st old (log:((int64#int64)#num)list)` in
  let post = ASSUME `ty_list_publish_post st old (LENGTH(log:((int64#int64)#num)list)) 1 u` in
  let fields = CONJUNCTS(MP (SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `u:tisa_state`]
                                    TY_LIST_PUBLISH_TABLES) (CONJ plan post)) in
  let count = REWRITE_RULE[GSYM TY_LIST_INTERN_COUNT_WORD] (el 0 fields) in
  let bounded = MATCH_MP TY_LIST_PLAN_COUNT_BOUND plan in
  let n = `old + LENGTH(log:((int64#int64)#num)list)` in
  let count_val = TRANS (AP_TERM `val:int64->num` count) (MP (SPEC n TISA_VAL_WORD_EXACT) bounded) in
  CONJ_TAC THENL [ACCEPT_TAC count_val; ALL_TAC] THEN
  CONJ_TAC THENL [ACCEPT_TAC(el 1 fields); ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  let pair = REWRITE_RULE[GSYM ty_list_row_key]
    (MP (SPEC `i:num` (el 3 fields)) (ASSUME `i < old + LENGTH(log:((int64#int64)#num)list)`)) in
  let first = REWRITE_RULE[FST] (AP_TERM `FST:int64#int64->int64` pair) in
  let second = REWRITE_RULE[SND] (AP_TERM `SND:int64#int64->int64` pair) in
  ASM_SIMP_TAC[pl_rows3; count_val; EL_LIST_OF_SEQ; pl_w; GSYM ty_list_word;
    ARITH_RULE `8*(2*i) = 16*i /\ 8*(2*i+1) = 16*i+8`; first; second; pl_key]);;

let TY_LIST_DECODE_LOG_CELLS = prove
 (`!st old log ok D.
      ty_list_certifies_log st old ok [] log /\ LENGTH D = old + LENGTH log /\
      old + LENGTH log < 2 EXP 64 /\ (!a. ok a ==> val(a:int64) < 2 EXP 60) /\
      (!j. j < old + LENGTH log
           ==> EL j D = pl_key (val(FST(ty_list_row_key st old log j)))
                               (val(SND(ty_list_row_key st old log j))))
      ==> pl_ty_cells_new old D (\a. ?x:int64. val x = a /\ ok x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[pl_ty_cells_new] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  let cells = `log:((int64#int64)#num)list` in
  let new_count = `old + LENGTH(log:((int64#int64)#num)list)` in
  let count = ASSUME `LENGTH(D:(num#num#num)list) = old + LENGTH(log:((int64#int64)#num)list)` in
  let below = REWRITE_RULE[count] (ASSUME `i < LENGTH(D:(num#num#num)list)`) in
  let above = ASSUME `old <= i` in
  let place = MATCH_MP (ARITH_RULE `old <= i /\ i < old + n ==> i - old < n`) (CONJ above below) in
  let typed = MP (SPECL [cells; `st:tisa_state`; `old:num`; `ok:int64->bool`;
                         `[]:((int64#int64)#num)list`; `i-old:num`] TY_LIST_CERTIFIES_LOG_ENTRY)
    (CONJ (ASSUME `ty_list_certifies_log st old ok [] (log:((int64#int64)#num)list)`) place) in
  let fields = CONJUNCT2(REWRITE_RULE[APPEND; ty_list_typed_insert] typed) in
  MP_TAC fields THEN DISCH_THEN(X_CHOOSE_THEN `a:int64` (X_CHOOSE_THEN `b:num`
    (X_CHOOSE_THEN `tail:int64 list` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
  let reaches = ASSUME `ty_list_chain tail (old + LENGTH(list_of_seq (\j. EL j (log:((int64#int64)#num)list)) (i-old)))
    (ty_list_row_key st old (list_of_seq (\j. EL j log) (i-old))) b` in
  let n = REWRITE_RULE[LENGTH_LIST_OF_SEQ; MATCH_MP (ARITH_RULE `old <= i ==> old + (i-old) = i`) above] in
  let smaller = n (MATCH_MP TY_LIST_CHAIN_INDEX reaches) in
  let old_cell = `ty_list_row_key st old (log:((int64#int64)#num)list)` in
  let cell = ASSUME `FST(EL (i-old) (log:((int64#int64)#num)list)) = (ty_list_cons_tag a,word b)` in
  let selected = REWRITE_CONV[ty_list_row_key; MATCH_MP (ARITH_RULE `old <= i ==> ~(i < old)`) above] (mk_comb(old_cell,`i:num`)) in
  let word_pair = TRANS selected cell in
  let allows = ASSUME `(ok:int64->bool) a` in
  let range = ASSUME `!a:int64. ok a ==> val a < 2 EXP 60` in
  let head_range = MP (SPEC `a:int64` range) allows in
  let count_bound = ASSUME `old + LENGTH(log:((int64#int64)#num)list) < 2 EXP 64` in
  let tail_range = MATCH_MP (ARITH_RULE `b < i /\ i < n /\ n < limit ==> b < limit`)
    (CONJ smaller (CONJ below count_bound)) in
  let at = ASSUME `!j. j < old + LENGTH(log:((int64#int64)#num)list)
            ==> EL j D = pl_key (val(FST(ty_list_row_key st old log j))) (val(SND(ty_list_row_key st old log j)))` in
  let row = REWRITE_RULE[word_pair; FST; SND] (MP (SPEC `i:num` at) below) in
  let decoded = TRANS row (MP (SPECL [`a:int64`; `b:num`] TY_LIST_PACKED_CELL) (CONJ head_range tail_range)) in
  let other = `ty_list_row_key st old (list_of_seq (\j. EL j (log:((int64#int64)#num)list)) (i-old))` in
  MAP_EVERY EXISTS_TAC [`val(a:int64)`; `b:num`; `MAP (val:int64->num) (tail:int64 list)`] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC decoded;
    MATCH_MP_TAC (ARITH_RULE `a < old /\ old <= i ==> a < i`) THEN ASM_REWRITE_TAC[];
    ACCEPT_TAC smaller;
    EXISTS_TAC `a:int64` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC (SPECL [`tail:int64 list`; new_count; old_cell; `b:num`; `D:(num#num#num)list`] TY_LIST_CHAIN_DECODE) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(SPECL [`tail:int64 list`; `i:num`; new_count; other; old_cell; `b:num`] TY_LIST_CHAIN_EXTENDS) THEN
      REWRITE_TAC[n reaches; MATCH_MP LT_IMP_LE below] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC TY_LIST_LOG_KEY_PREFIX THEN
      REWRITE_TAC[MATCH_MP (ARITH_RULE `old <= i ==> old + (i-old) = i`) above] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ALL_IMP THEN EXISTS_TAC `ok:int64->bool` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
      ACCEPT_TAC(MP (SPEC `x:int64` range) (ASSUME `(ok:int64->bool) x`))];
    REWRITE_TAC[ALL_MAP; o_DEF] THEN MATCH_MP_TAC ALL_IMP THEN EXISTS_TAC `ok:int64->bool` THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let TY_LIST_PUBLISH_TYPED = prove
 (`!st old log ok xs u.
      ty_list_reservation_plan st old log /\ ty_list_publish_post st old (LENGTH log) 1 u /\
      ty_list_certifies_log st old ok [] log /\ ALL ok xs /\ (!a. ok a ==> val(a:int64) < 2 EXP 60) /\
      ty_list_chain xs (old + LENGTH log) (ty_list_row_key st old log) (val(ty_list_word st 7 64))
      ==> let D = pl_rows3 u 0 (val(intern_count u)) in
          pl_tyids D (val(tisa_fword u 19)) (MAP (val:int64->num) xs) /\
          pl_ty_cells_new old D (\a. ?x:int64. val x = a /\ ok x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  let n = `old + LENGTH(log:((int64#int64)#num)list)` in
  let decoded = `pl_rows3 u 0 (val(intern_count u))` in
  let rows = `ty_list_row_key st old (log:((int64#int64)#num)list)` in
  let plan = ASSUME `ty_list_reservation_plan st old (log:((int64#int64)#num)list)` in
  let published = MP (SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `u:tisa_state`]
                           TY_LIST_PUBLISHED_KEYS) (CONJ plan
      (ASSUME `ty_list_publish_post st old (LENGTH(log:((int64#int64)#num)list)) 1 u`)) in
  let count = CONJUNCT1 published in
  ASSUME_TAC(MATCH_MP TY_LIST_PLAN_COUNT_BOUND plan) THEN
  ASSUME_TAC(CONJUNCT2(CONJUNCT2 published)) THEN
  SUBGOAL_THEN `LENGTH(pl_rows3 u 0 (val(intern_count u))) = old + LENGTH(log:((int64#int64)#num)list)` ASSUME_TAC THENL
   [REWRITE_TAC[pl_rows3; LENGTH_LIST_OF_SEQ; count]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CONJUNCT1(CONJUNCT2 published)] THEN
    MATCH_MP_TAC(SPECL [`xs:int64 list`; n; rows; `val(ty_list_word st 7 64)`; decoded] TY_LIST_CHAIN_DECODE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ALL_IMP THEN EXISTS_TAC `ok:int64->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
    ACCEPT_TAC(MP (SPEC `x:int64` (ASSUME `!a:int64. ok a ==> val a < 2 EXP 60`))
                  (ASSUME `(ok:int64->bool) x`));
    MATCH_MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `ok:int64->bool`; decoded]
                       TY_LIST_DECODE_LOG_CELLS) THEN ASM_REWRITE_TAC[]]);;
