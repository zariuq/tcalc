(* The complete type-list leaf preserves the interner on every outcome. *)

needs "native/leaves/ty_list/ty_list_publish_interner.ml";;
needs "native/leaves/ty_list/ty_list_contract.ml";;

let TY_LIST_SCRATCH_PRESERVES_INTERN = prove
 (`!st u. tisa_entry_ok ty_list st /\ tisa_keeps ty_list_scratch_decls st u /\ intern_ok st
          ==> intern_count u = intern_count st /\ intern_ok u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let entry = ASSUME `tisa_entry_ok ty_list st` in
  let keep = ASSUME `tisa_keeps ty_list_scratch_decls st u` in
  let separate = MATCH_MP TY_LIST_PREPARE_ENTRY entry in
  let region r bound =
    CONJUNCT2 (MP (SPECL [`ty_list_scratch_decls`; `st:tisa_state`; `u:tisa_state`; r] TISA_KEEPS_REGIONS)
      (CONJ separate (CONJ keep (MP (SPEC r TY_LIST_ALL_REGIONS_READABLE) (ARITH_RULE bound))))) in
  let word_at r off = MP (REWRITE_RULE[ADD_CLAUSES]
    (SPECL [`st:tisa_state`; `u:tisa_state`; r; off] TY_LIST_ENTRY_WORD_KEEP)) in
  let count = `val(intern_count st)` in
  let geom = CONJUNCTS (REWRITE_RULE[ty_list_commit_geometry] (MATCH_MP TY_LIST_COMMIT_GEOMETRY_ENTRY entry)) in
  let old_count = REWRITE_RULE[GSYM TY_LIST_INTERN_COUNT_WORD]
    (word_at `2` `0` (CONJ entry (CONJ keep (CONJ (ARITH_RULE `2 < 7`) (el 6 geom))))) in
  let ok = REWRITE_RULE[INTERN_OK_BW] (ASSUME `intern_ok st`) in
  ASSUME_TAC(CONJUNCT1(REWRITE_RULE[bw_iok] ok)) THEN
  CONJ_TAC THENL [ACCEPT_TAC old_count; REWRITE_TAC[INTERN_OK_BW; old_count]] THEN
  MATCH_MP_TAC(SPECL [`st:tisa_state`; `u:tisa_state`; count] BW_IOK_TRANSFER) THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC ok;
    REWRITE_TAC[intern_slots; region `1` `1 < 8`];
    ACCEPT_TAC(region `0` `0 < 8`);
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `8 * j + 8 <= val(tisa_len st 0)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`val(tisa_len st 0)`; `16`] DIVISION) THEN
      REWRITE_TAC[ARITH_RULE `~(16 = 0)`] THEN ASM_ARITH_TAC;
      REWRITE_TAC[intern_word; GSYM ty_list_word] THEN
      ACCEPT_TAC(word_at `0` `8*j` (CONJ entry (CONJ keep (CONJ (ARITH_RULE `0 < 7`)
        (ASSUME `8*j+8 <= val(tisa_len st 0)`)))))];
    X_GEN_TAC `p:int64` THEN REWRITE_TAC[INTERN_SLOTS_VAL] THEN DISCH_TAC THEN
    SUBGOAL_THEN `8*val(p:int64) + 8 <= val(tisa_len st 1)` ASSUME_TAC THENL
     [UNDISCH_TAC `val(p:int64) < val(tisa_len st 1) DIV 8` THEN
      REWRITE_TAC[ARITH_RULE `a < b <=> a + 1 <= b`; LE_RDIV_EQ; ARITH_EQ] THEN ARITH_TAC;
      REWRITE_TAC[intern_slot; GSYM ty_list_word] THEN
      ACCEPT_TAC(word_at `1` `8*val(p:int64)` (CONJ entry (CONJ keep (CONJ (ARITH_RULE `1 < 7`)
        (ASSUME `8*val(p:int64)+8 <= val(tisa_len st 1)`)))))]]);;

let TY_LIST_PREPARATION_FRAME_BETWEEN = prove
 (`!st u v. tisa_entry_ok ty_list st /\ tisa_keeps ty_list_scratch_decls st u /\
            tisa_keeps ty_list_scratch_decls st v
            ==> tisa_keeps ty_list_scratch_decls u v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let frame = MATCH_MP TY_LIST_PREPARE_ENTRY (ASSUME `tisa_entry_ok ty_list st`) in
  let ukeep = ASSUME `tisa_keeps ty_list_scratch_decls st u` in
  let vkeep = ASSUME `tisa_keeps ty_list_scratch_decls st v` in
  let writable = CONJUNCT1 (MP
    (SPECL [`ty_list_scratch_decls`; `st:tisa_state`; `u:tisa_state`] TISA_KEEPS_WRITABLE)
    (CONJ frame ukeep)) in
  let ub = REWRITE_RULE[tisa_keeps] ukeep and vb = REWRITE_RULE[tisa_keeps] vkeep in
  let frame_base = TRANS (CONJUNCT1 vb) (SYM(CONJUNCT1 ub)) in
  REWRITE_TAC[tisa_keeps; writable; frame_base] THEN X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
  let outside = ASSUME `~tisa_writable ty_list_scratch_decls st (a:int64)` in
  let unchanged th = MP (SPEC `a:int64` (CONJUNCT2 th)) outside in
  ACCEPT_TAC(TRANS (unchanged vb) (SYM(unchanged ub))));;

(* A successful publication consumes the prepared certificate while the
   old interner is still represented by the read-only part of the frame. *)
let TY_LIST_PUBLISH_INTERNS_FROM_ENTRY = prove
 (`!st initial v u log.
      tisa_entry_ok ty_list st /\ intern_ok st /\
      tisa_exec ty_list_prepare st = TCont v /\
      tisa_keeps ty_list_scratch_decls st initial /\ ty_list_commit_geometry initial /\
      ty_list_reservation_plan v (val(ty_list_word st 2 0)) log /\
      ty_list_certifies_log initial (val(ty_list_word st 2 0))
        (\a. MEM a (ty_list_tail_values initial)) [] log /\
      ty_list_publish_post v (val(ty_list_word st 2 0)) (LENGTH log) 1 u
      ==> intern_ok u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let entry = ASSUME `tisa_entry_ok ty_list st` in
  let start = ASSUME `intern_ok st` in
  ABBREV_TAC `old = val(ty_list_word st 2 0)` THEN
  let ik = ASSUME `tisa_keeps ty_list_scratch_decls st initial` in
  let vk = REWRITE_RULE[ASSUME `tisa_exec ty_list_prepare st = TCont v`; tisa_state_of]
    (MATCH_MP TY_LIST_PREPARE_FRAME entry) in
  let old_i = MP (SPECL [`st:tisa_state`; `initial:tisa_state`] TY_LIST_SCRATCH_PRESERVES_INTERN)
    (CONJ entry (CONJ ik start)) in
  let old_v = MP (SPECL [`st:tisa_state`; `v:tisa_state`] TY_LIST_SCRATCH_PRESERVES_INTERN)
    (CONJ entry (CONJ vk start)) in
  let prefix = REWRITE_RULE[INTERN_OK_BW; CONJUNCT1 old_i; TY_LIST_INTERN_COUNT_WORD;
                            ASSUME `val(ty_list_word st 2 0) = old`] (CONJUNCT2 old_i) in
  let fits = CONJUNCT1(REWRITE_RULE[bw_iok] prefix) in
  let keep = MP (SPECL [`st:tisa_state`; `initial:tisa_state`; `v:tisa_state`]
                 TY_LIST_PREPARATION_FRAME_BETWEEN) (CONJ entry (CONJ ik vk)) in
  let log = `log:((int64#int64)#num)list` in
  let ok = `\a:int64. MEM a (ty_list_tail_values initial)` in
  let same_certificate = MP (SPECL [log; `initial:tisa_state`; `v:tisa_state`; `old:num`; ok;
                                    `[]:((int64#int64)#num)list`] TY_LIST_CERTIFIES_LOG_KEEP)
    (CONJ (ASSUME `ty_list_commit_geometry initial`) (CONJ keep fits)) in
  let cert = EQ_MP (SYM (REWRITE_RULE[BETA_THM] same_certificate))
    (ASSUME `ty_list_certifies_log initial old (\a. MEM a (ty_list_tail_values initial)) []
                                (log:((int64#int64)#num)list)`) in
  ACCEPT_TAC(MP (SPECL [`v:tisa_state`; `old:num`; log; ok; `u:tisa_state`]
                          TY_LIST_PUBLISH_CERTIFIED_INTERN_OK)
    (CONJ (ASSUME `ty_list_reservation_plan v old (log:((int64#int64)#num)list)`)
      (CONJ (CONJUNCT2 old_v)
        (CONJ cert (ASSUME `ty_list_publish_post v old (LENGTH(log:((int64#int64)#num)list)) 1 u`))))));;


let TY_LIST_RUN_INTERNS = prove
 (`!st. tisa_entry_ok ty_list st /\ ty_list_live_map_ok st (val(ty_list_word st 2 0)) /\ intern_ok st
     ==> ?k u. tisa_run ty_list st = TStop k u /\ intern_ok u`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `st:tisa_state` TY_LIST_RUN_CERTIFIED_RESERVATIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))
    (X_CHOOSE_THEN `initial:tisa_state` (X_CHOOSE_THEN `v:tisa_state`
      (X_CHOOSE_THEN `u:tisa_state` (X_CHOOSE_THEN `log:((int64#int64)#num)list`
        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))))) THENL
   [MAP_EVERY EXISTS_TAC [`k:num`; `u:tisa_state`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`st:tisa_state`; `u:tisa_state`] TY_LIST_SCRATCH_PRESERVES_INTERN) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MAP_EVERY EXISTS_TAC [`1`; `u:tisa_state`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC (SPECL [`st:tisa_state`; `initial:tisa_state`; `v:tisa_state`;
                         `u:tisa_state`; `log:((int64#int64)#num)list`] TY_LIST_PUBLISH_INTERNS_FROM_ENTRY) THEN
    ASM_REWRITE_TAC[]]);;

let TY_LIST_RETURN_INTERNS = prove
 (`!st k u. tisa_entry_ok ty_list st /\ ty_list_live_map_ok st (val(ty_list_word st 2 0)) /\
             intern_ok st /\ tisa_run ty_list st = TStop k u ==> intern_ok u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC `st:tisa_state` TY_LIST_RUN_INTERNS) THEN
  ASM_REWRITE_TAC[TISA_RESULT_INJ] THEN MESON_TAC[]);;
