(* The type-list leaf's result as seen by the record plan. *)

needs "native/leaves/ty_list/ty_list_intern_run.ml";;
needs "native/leaves/ty_list/ty_list_publish_typed.ml";;
needs "native/hol/holr_leb.ml";;

(* Validation copies the operand coordinates to scratch; the arguments
   themselves still come from the caller's operand and map regions. *)

let TY_LIST_OPERAND_VALUES = prove
 (`!st initial old.
      tisa_entry_ok ty_list st /\ tisa_keeps ty_list_scratch_decls st initial /\
      ty_list_plan_inputs initial old /\
      ty_list_word initial 7 0 = tisa_fword st 22 /\ ty_list_word initial 7 8 = tisa_fword st 23
      ==> MAP (val:int64->num) (ty_list_tail_values initial) =
          MAP (\y. val(pl_w st 3 y))
            (list_of_seq (\j. val(pl_w st 6 (val(tisa_fword st 22) + j))) (val(tisa_fword st 23))) /\
          ALL (\a. val(a:int64) < old) (ty_list_tail_values initial)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let entry = ASSUME `tisa_entry_ok ty_list st` in
  let keep = ASSUME `tisa_keeps ty_list_scratch_decls st initial` in
  let frame = MATCH_MP TY_LIST_PREPARE_ENTRY entry in
  let length r range = CONJUNCT2 (MP
    (SPECL [`ty_list_scratch_decls`; `st:tisa_state`; `initial:tisa_state`; r] TISA_KEEPS_REGIONS)
    (CONJ frame (CONJ keep (MP (SPEC r TY_LIST_ALL_REGIONS_READABLE) (ARITH_RULE range))))) in
  let inputs = REWRITE_RULE[ty_list_plan_inputs; length `3` `3 < 8`; length `6` `6 < 8`]
    (ASSUME `ty_list_plan_inputs initial old`) in
  let table = el 5 (CONJUNCTS inputs) in
  let word_at r offset bound = MP
    (SPECL [`st:tisa_state`; `initial:tisa_state`; r; offset] TY_LIST_ENTRY_WORD_KEEP)
    (CONJ entry (CONJ keep bound)) in
  SUBGOAL_THEN
   `!j. j < ty_list_length initial
        ==> ty_list_type_at initial j = pl_w st 3 (val(pl_w st 6 (val(tisa_fword st 22) + j)))`
    ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    (let within = ASSUME `j < ty_list_length initial` in
    let map_bound = CONJUNCT1(MP (SPEC `j:num` table) within) in
    let map_word = word_at `3` `8 * val(ty_list_operand_at initial j)` (CONJ (ARITH_RULE `3 < 7`) map_bound) in
    let bounds = el 4 (CONJUNCTS inputs) in
    let operand_bound = MATCH_MP (ARITH_RULE `j < n /\ 8*(s+n) <= k ==> 8*(s+j)+8 <= k`)
       (CONJ within bounds) in
    let operand_word = word_at `6` `8 * (val(ty_list_word initial 7 0) + j)`
       (CONJ (ARITH_RULE `6 < 7`) operand_bound) in
    REWRITE_TAC[ty_list_type_at; map_word] THEN REWRITE_TAC[ty_list_operand_at] THEN
    ONCE_REWRITE_TAC[operand_word] THEN
    REWRITE_TAC[pl_w; GSYM ty_list_word; ASSUME `ty_list_word initial 7 0 = tisa_fword st 22`]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ty_list_tail_values; LIST_EQ; LENGTH_MAP; LENGTH_LIST_OF_SEQ] THEN
    SUBGOAL_THEN `val(tisa_fword st 23) = ty_list_length initial` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[ty_list_length]; ALL_TAC] THEN
    REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[EL_MAP; EL_LIST_OF_SEQ; LENGTH_LIST_OF_SEQ];
    REWRITE_TAC[ty_list_tail_values; GSYM ALL_EL; LENGTH_LIST_OF_SEQ] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SIMP_TAC[EL_LIST_OF_SEQ; ASSUME `j < ty_list_length initial`] THEN
    ACCEPT_TAC(CONJUNCT2(MP (SPEC `j:num` table) (ASSUME `j < ty_list_length initial`)))]);;

let TY_LIST_PREPARED_TYPED =
  let mem_image = prove
   (`!l:int64 list. (\a. ?x:int64. val x = a /\ MEM x l) = (\a. MEM a (MAP val l))`,
    REWRITE_TAC[FUN_EQ_THM; MEM_MAP] THEN MESON_TAC[]) in
  prove
 (`!st initial v u log.
      tisa_entry_ok ty_list st /\ intern_ok st /\
      tisa_exec ty_list_prepare st = TCont v /\
      tisa_keeps ty_list_scratch_decls st initial /\ ty_list_commit_geometry initial /\
      ty_list_plan_inputs initial (val(ty_list_word st 2 0)) /\
      ty_list_word initial 7 0 = tisa_fword st 22 /\ ty_list_word initial 7 8 = tisa_fword st 23 /\
      ty_list_reservation_plan v (val(ty_list_word st 2 0)) log /\
      ty_list_chain (ty_list_tail_values initial) (val(ty_list_word st 2 0) + LENGTH log)
        (ty_list_row_key v (val(ty_list_word st 2 0)) log) (val(ty_list_word v 7 64)) /\
      ty_list_certifies_log initial (val(ty_list_word st 2 0))
        (\a. MEM a (ty_list_tail_values initial)) [] log /\
      ty_list_publish_post v (val(ty_list_word st 2 0)) (LENGTH log) 1 u
      ==> let ys = list_of_seq (\j. val(pl_w st 6 (val(tisa_fword st 22) + j))) (val(tisa_fword st 23)) in
          let ids = MAP (\y. val(pl_w st 3 y)) ys in
          let rows = pl_rows3 u 0 (val(intern_count u)) in
          pl_tyids rows (val(tisa_fword u 19)) ids /\
          pl_ty_cells_new (val(intern_count st)) rows (\a. MEM a ids)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  let entry = ASSUME `tisa_entry_ok ty_list st` in
  let kept = ASSUME `tisa_keeps ty_list_scratch_decls st initial` in
  let old = `val(ty_list_word st 2 0)` in
  let log = `log:((int64#int64)#num)list` in
  let values = `ty_list_tail_values initial` in
  let ok = `\a:int64. MEM a (ty_list_tail_values initial)` in
  let operands = MP (SPECL [`st:tisa_state`; `initial:tisa_state`; old] TY_LIST_OPERAND_VALUES)
    (end_itlist CONJ [entry; kept;
      ASSUME `ty_list_plan_inputs initial (val(ty_list_word st 2 0))`;
      ASSUME `ty_list_word initial 7 0 = tisa_fword st 22`;
      ASSUME `ty_list_word initial 7 8 = tisa_fword st 23`]) in
  let initial_table = MP (SPECL [`st:tisa_state`; `initial:tisa_state`] TY_LIST_SCRATCH_PRESERVES_INTERN)
    (CONJ entry (CONJ kept (ASSUME `intern_ok st`))) in
  let fits = CONJUNCT1(REWRITE_RULE[INTERN_OK_BW; CONJUNCT1 initial_table; TY_LIST_INTERN_COUNT_WORD; bw_iok]
    (CONJUNCT2 initial_table)) in
  let ready = REWRITE_RULE[ASSUME `tisa_exec ty_list_prepare st = TCont v`; tisa_state_of]
    (MATCH_MP TY_LIST_PREPARE_FRAME entry) in
  let unchanged = MP (SPECL [`st:tisa_state`; `initial:tisa_state`; `v:tisa_state`]
     TY_LIST_PREPARATION_FRAME_BETWEEN) (CONJ entry (CONJ kept ready)) in
  let transfer = MP (SPECL [log; `initial:tisa_state`; `v:tisa_state`; old; ok; `[]:((int64#int64)#num)list`]
      TY_LIST_CERTIFIES_LOG_KEEP)
    (CONJ (ASSUME `ty_list_commit_geometry initial`) (CONJ unchanged fits)) in
  let cert = EQ_MP (SYM transfer) (ASSUME `ty_list_certifies_log initial (val(ty_list_word st 2 0))
        (\a. MEM a (ty_list_tail_values initial)) [] (log:((int64#int64)#num)list)`) in
  SUBGOAL_THEN `val(ty_list_word st 2 0) < 2 EXP 60` ASSUME_TAC THENL
   [MP_TAC fits THEN MP_TAC(ISPEC `tisa_len initial 0` VAL_BOUND_64) THEN
    REWRITE_TAC[LE_RDIV_EQ; ARITH_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  let x = `x:int64` in
  let mem = `MEM (x:int64) (ty_list_tail_values initial)` in
  let member_bound = MP (SPEC x (REWRITE_RULE[GSYM ALL_MEM] (CONJUNCT2 operands))) (ASSUME mem) in
  let allowed = GEN x (DISCH mem (MATCH_MP (ARITH_RULE `a < n /\ n < 2 EXP 60 ==> a < 2 EXP 60`)
    (CONJ member_bound (ASSUME `val(ty_list_word st 2 0) < 2 EXP 60`)))) in
  let all = prove(`ALL (\a:int64. MEM a (ty_list_tail_values initial)) (ty_list_tail_values initial)`,
    REWRITE_TAC[GSYM ALL_MEM]) in
  let published = MP (REWRITE_RULE[BETA_THM] (SPECL [`v:tisa_state`; old; log; ok; values; `u:tisa_state`]
      TY_LIST_PUBLISH_TYPED))
    (end_itlist CONJ [ASSUME `ty_list_reservation_plan v (val(ty_list_word st 2 0)) (log:((int64#int64)#num)list)`;
      ASSUME `ty_list_publish_post v (val(ty_list_word st 2 0)) (LENGTH(log:((int64#int64)#num)list)) 1 u`;
      cert; all; allowed;
      ASSUME `ty_list_chain (ty_list_tail_values initial) (val(ty_list_word st 2 0) + LENGTH(log:((int64#int64)#num)list))
         (ty_list_row_key v (val(ty_list_word st 2 0)) log) (val(ty_list_word v 7 64))`]) in
  ACCEPT_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF; mem_image; CONJUNCT1 operands; GSYM TY_LIST_INTERN_COUNT_WORD] published));;

let TY_LIST_RUN_TYPED = prove
 (`!st u. tisa_entry_ok ty_list st /\ ty_list_live_map_ok st (val(ty_list_word st 2 0)) /\
           intern_ok st /\ tisa_run ty_list st = TStop 1 u
       ==> let ys = list_of_seq (\j. val(pl_w st 6 (val(tisa_fword st 22) + j))) (val(tisa_fword st 23)) in
           let ids = MAP (\y. val(pl_w st 3 y)) ys in
           let rows = pl_rows3 u 0 (val(intern_count u)) in
           pl_tyids rows (val(tisa_fword u 19)) ids /\
           pl_ty_cells_new (val(intern_count st)) rows (\a. MEM a ids)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let admission = CONJ (ASSUME `tisa_entry_ok ty_list st`)
     (ASSUME `ty_list_live_map_ok st (val(ty_list_word st 2 0))`) in
  let returned = ASSUME `tisa_run ty_list st = TStop 1 u` in
  MP_TAC(MP (SPEC `st:tisa_state` TY_LIST_RUN_CERTIFIED_RESERVATIONS) admission) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `w:tisa_state` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))
    (X_CHOOSE_THEN `initial:tisa_state` (X_CHOOSE_THEN `v:tisa_state`
      (X_CHOOSE_THEN `w:tisa_state` (X_CHOOSE_THEN `log:((int64#int64)#num)list`
        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))))) THENL
   [(let eq = TRANS (SYM returned) (ASSUME `tisa_run ty_list st = TStop k w`) in
     let code = CONJUNCT1(REWRITE_RULE[TISA_RESULT_INJ] eq) in
     MP_TAC(REWRITE_RULE[GSYM code; ARITH_RULE `~(1 = 0) /\ ~(1 = 2)`] (ASSUME `k = 0 \/ k = 2`)) THEN
     REWRITE_TAC[]);
    (let eq = TRANS (SYM returned) (ASSUME `tisa_run ty_list st = TStop 1 w`) in
     let after = REWRITE_RULE[TISA_RESULT_INJ; ARITH_EQ] eq in
     SUBST_ALL_TAC(SYM after) THEN
     let checked = MP (SPECL [`st:tisa_state`; `val(ty_list_word st 2 0)`] TY_LIST_ADMIT_OPERANDS_WP) admission in
     let initial = REWRITE_RULE[tisa_wp;
       ASSUME `tisa_exec (TSeq ty_list_validate_layout ty_list_validate_all) st = TCont initial`;
       TISA_RWP_CONT; BETA_THM] checked in
     REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC initial THEN
     MATCH_MP_TAC(SPECL [`st:tisa_state`; `initial:tisa_state`; `v:tisa_state`; `u:tisa_state`;
                         `log:((int64#int64)#num)list`] TY_LIST_PREPARED_TYPED) THEN ASM_REWRITE_TAC[])]);;

(* The caller's existing type rows are the prefix of every returned table. *)
let TY_LIST_SCRATCH_ROW = prove
 (`!st u i.
     tisa_entry_ok ty_list st /\ tisa_keeps ty_list_scratch_decls st u /\
     intern_ok st /\ i < val(intern_count st)
     ==> pl_w u 0 (2 * i) = pl_w st 0 (2 * i) /\
         pl_w u 0 (2 * i + 1) = pl_w st 0 (2 * i + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC(CONJUNCT1(REWRITE_RULE[intern_ok; LE_RDIV_EQ; ARITH_EQ] (ASSUME `intern_ok st`))) THEN
  REWRITE_TAC[pl_w; GSYM ty_list_word;
              ARITH_RULE `8 * (2 * i) = 16 * i /\ 8 * (2 * i + 1) = 16 * i + 8`] THEN
  CONJ_TAC THEN MATCH_MP_TAC TY_LIST_ENTRY_WORD_KEEP THEN ASM_REWRITE_TAC[ARITH_EQ] THEN ASM_ARITH_TAC);;

let TY_LIST_RUN_ROWS = prove
 (`!st k u.
     tisa_entry_ok ty_list st /\ ty_list_live_map_ok st (val(ty_list_word st 2 0)) /\
     intern_ok st /\ tisa_run ty_list st = TStop k u
     ==> ?mt. pl_rows3 u 0 (val(intern_count u)) = APPEND (pl_rows3 st 0 (val(intern_count st))) mt /\
              (k = 0 \/ k = 1 \/ k = 2) /\ (~(k = 1) ==> mt = [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let start = ASSUME `tisa_entry_ok ty_list st` in
  let table = ASSUME `intern_ok st` in
  let returned = ASSUME `tisa_run ty_list st = TStop k u` in
  let cases = MP (SPEC `st:tisa_state` TY_LIST_RUN_CERTIFIED_RESERVATIONS)
    (CONJ start (ASSUME `ty_list_live_map_ok st (val(ty_list_word st 2 0))`)) in
  MP_TAC cases THEN DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `w:tisa_state` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))
    (X_CHOOSE_THEN `initial:tisa_state` (X_CHOOSE_THEN `v:tisa_state`
      (X_CHOOSE_THEN `w:tisa_state` (X_CHOOSE_THEN `log:((int64#int64)#num)list`
        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))))) THENL
   [(let result = REWRITE_RULE[TISA_RESULT_INJ]
        (TRANS (SYM returned) (ASSUME `tisa_run ty_list st = TStop j w`)) in
     SUBST_ALL_TAC(SYM(CONJUNCT2 result)) THEN ASSUME_TAC(CONJUNCT1 result) THEN
     let frame = ASSUME `tisa_keeps ty_list_scratch_decls st u` in
     let count = CONJUNCT1(MP (SPECL [`st:tisa_state`;`u:tisa_state`] TY_LIST_SCRATCH_PRESERVES_INTERN)
       (CONJ start (CONJ frame table))) in
     EXISTS_TAC `[]:(num#num#num)list` THEN ASM_REWRITE_TAC[count;APPEND_NIL] THEN CONJ_TAC THENL
      [(REWRITE_TAC[pl_rows3;LIST_EQ;LENGTH_LIST_OF_SEQ] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
       let row = MP (SPECL [`st:tisa_state`;`u:tisa_state`;`i:num`] TY_LIST_SCRATCH_ROW)
         (end_itlist CONJ [start;frame;table;ASSUME `i < val(intern_count st)`]) in
       ASM_SIMP_TAC[EL_LIST_OF_SEQ;row]);
       MP_TAC(ASSUME `j = 0 \/ j = 2`) THEN ARITH_TAC]);
    (let result = REWRITE_RULE[TISA_RESULT_INJ]
        (TRANS (SYM returned) (ASSUME `tisa_run ty_list st = TStop 1 w`)) in
     SUBST_ALL_TAC(SYM(CONJUNCT2 result)) THEN ASSUME_TAC(CONJUNCT1 result) THEN
     let old = `val(ty_list_word st 2 0)` in
     let log = `log:((int64#int64)#num)list` in
     let rows = MP (SPECL [`v:tisa_state`;old;log;`u:tisa_state`] TY_LIST_PUBLISHED_KEYS)
       (CONJ (ASSUME `ty_list_reservation_plan v (val(ty_list_word st 2 0)) (log:((int64#int64)#num)list)`)
             (ASSUME `ty_list_publish_post v (val(ty_list_word st 2 0)) (LENGTH(log:((int64#int64)#num)list)) 1 u`)) in
     let count = REWRITE_RULE[GSYM TY_LIST_INTERN_COUNT_WORD] (CONJUNCT1 rows) in
     let frame = REWRITE_RULE[ASSUME `tisa_exec ty_list_prepare st = TCont v`;tisa_state_of]
       (MATCH_MP TY_LIST_PREPARE_FRAME start) in
     let field = REWRITE_RULE[GSYM TY_LIST_INTERN_COUNT_WORD] (CONJUNCT2(CONJUNCT2 rows)) in
     ASM_REWRITE_TAC[] THEN
     REWRITE_TAC[pl_rows3;LIST_OF_SEQ_PREFIX;LENGTH_LIST_OF_SEQ;count;LE_ADD] THEN
     X_GEN_TAC `i:num` THEN DISCH_TAC THEN
     SUBGOAL_THEN `i < val(intern_count st) + LENGTH(log:((int64#int64)#num)list)` ASSUME_TAC THENL
      [ASM_ARITH_TAC;ALL_TAC] THEN
     let below = ASSUME `i < val(intern_count st)` in
     let row = MP (SPECL [`st:tisa_state`;`v:tisa_state`;`i:num`] TY_LIST_SCRATCH_ROW)
       (end_itlist CONJ [start;frame;table;below]) in
     let eq = MP (SPEC `i:num` field)
       (ASSUME `i < val(intern_count st) + LENGTH(log:((int64#int64)#num)list)`) in
     let mem = REWRITE_RULE[ty_list_row_key;GSYM TY_LIST_INTERN_COUNT_WORD;below;FST;SND;
       ty_list_word; ARITH_RULE `16*i = 8*(2*i) /\ 16*i+8 = 8*(2*i+1)`;
       GSYM pl_w;row;pl_key] eq in
     MP_TAC mem THEN
     ASM_SIMP_TAC[pl_rows3;EL_LIST_OF_SEQ;count;ARITH_RULE `i < n ==> i < n + m`])]);;

let TY_LIST_INTERN_ROWS = prove
 (`!t. intern_ok t
    ==> val(intern_count t) < 2 EXP 60 /\
        (!i j. i < val(intern_count t) /\ j < val(intern_count t) /\
           EL i (pl_rows3 t 0 (val(intern_count t))) = EL j (pl_rows3 t 0 (val(intern_count t)))
           ==> i = j)`,
  GEN_TAC THEN REWRITE_TAC[intern_ok;intern_distinct;intern_has] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPEC `tisa_len t 0` VAL_BOUND_64) THEN
    UNDISCH_TAC `val(intern_count t) <= val(tisa_len t 0) DIV 16` THEN
    REWRITE_TAC[LE_RDIV_EQ;ARITH_EQ] THEN ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`i:num`;`j:num`] THEN STRIP_TAC THEN
    let i = ASSUME `i < val(intern_count t)` and j = ASSUME `j < val(intern_count t)` in
    let fields = CONJUNCTS(SIMP_RULE[pl_rows3;EL_LIST_OF_SEQ;PAIR_EQ;i;j]
       (ASSUME `EL i (pl_rows3 t 0 (val(intern_count t))) = EL j (pl_rows3 t 0 (val(intern_count t)))`)) in
    let first = REWRITE_RULE[DIVISION_SIMP]
      (MK_COMB(AP_TERM `(+):num->num->num` (AP_TERM `\d:num. d * 8` (el 1 fields)),el 0 fields)) in
    let distinct = SPECL [`i:num`;`j:num`]
     (ASSUME `!i j. i < val(intern_count t) /\ j < val(intern_count t) /\
        (intern_word t (2 * i) = intern_word t (2 * j) /\
         intern_word t (2 * i + 1) = intern_word t (2 * j + 1)) ==> i = j`) in
    let physical = REWRITE_RULE[intern_word;GSYM pl_w] distinct in
    ACCEPT_TAC(MP physical (CONJ i (CONJ j (REWRITE_RULE[VAL_EQ] (CONJ first (el 2 fields))))))]);;

let TY_LIST_RETURN_TYPED = prove
 (`!t k u. tisa_entry_ok ty_list t /\ tisa_run ty_list t = TStop k u
    ==> intern_ok t /\ ty_list_live_map_ok t (val(ty_list_word t 2 0))
        ==> intern_ok u /\ tisa_fword u 18 = word k /\
            (k = 0 \/ k = 1 \/ k = 2) /\
            ?mt. pl_rows3 u 0 (val(intern_count u)) = APPEND (pl_rows3 t 0 (val(intern_count t))) mt /\
                 (~(k = 1) ==> mt = []) /\
                 (k = 1
                  ==> let ys = list_of_seq (\j. val(pl_w t 6 (val(tisa_fword t 22) + j))) (val(tisa_fword t 23)) in
                      let ids = MAP (\y. val(pl_w t 3 y)) ys in
                      let rows = pl_rows3 u 0 (val(intern_count u)) in
                      pl_tyids rows (val(tisa_fword u 19)) ids /\
                      pl_ty_cells_new (val(intern_count t)) rows (\a. MEM a ids))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN STRIP_TAC THEN
  let run = ASSUME `tisa_run ty_list t = TStop k u` in
  let pre = end_itlist CONJ [ASSUME `tisa_entry_ok ty_list t`;
    ASSUME `ty_list_live_map_ok t (val(ty_list_word t 2 0))`;ASSUME `intern_ok t`;run] in
  let apply th = MP (SPECL [`t:tisa_state`;`k:num`;`u:tisa_state`] th) pre in
  CONJ_TAC THENL [ACCEPT_TAC(apply TY_LIST_RETURN_INTERNS); ALL_TAC] THEN
  CONJ_TAC THENL [ACCEPT_TAC(CONJUNCT1(MATCH_MP TISA_RUN_STATUS run)); ALL_TAC] THEN
  MP_TAC(apply TY_LIST_RUN_ROWS) THEN
  DISCH_THEN(X_CHOOSE_THEN `mt:(num#num#num)list` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `mt:(num#num#num)list` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun success ->
    ACCEPT_TAC(MP (SPECL [`t:tisa_state`;`u:tisa_state`] TY_LIST_RUN_TYPED) (REWRITE_RULE[success] pre))));;

