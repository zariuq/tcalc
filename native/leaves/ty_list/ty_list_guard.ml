(* The operand validation in the emitted type-list program. *)
needs "native/leaves/ty_list/ty_list_typed_run.ml";;

let ty_list_input_live = new_definition
 `ty_list_input_live t <=>
    !j. j < val(tisa_fword t 23)
        ==> let y = val(pl_w t 6 (val(tisa_fword t 22) + j)) in
            y < val(pl_w t 4 0) /\ pl_w t 5 y = word 0`;;

let TY_LIST_LAYOUT_LIVE = prove
 (`!t v. tisa_entry_ok ty_list t /\ ty_list_layout_fits t /\
         tisa_exec ty_list_validate_layout t = TCont v
         ==> ty_list_validation_layout v /\ ty_list_commit_geometry v /\
             (ty_list_input_live t <=> !j. j < ty_list_length v ==> ty_list_live_id v j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `t:tisa_state` TY_LIST_LAYOUT_ENTRY_WP) THEN
  ASM_REWRITE_TAC[tisa_wp;TISA_RWP_CONT] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!j. j < val(tisa_fword t 23)
     ==> (ty_list_live_id v j <=>
         let y = val(pl_w t 6 (val(tisa_fword t 22) + j)) in
         y < val(pl_w t 4 0) /\ pl_w t 5 y = word 0)` ASSUME_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[ty_list_input_live;ty_list_length] THEN ASM_MESON_TAC[]] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ty_list_layout_fits;LE_RDIV_EQ;ARITH_EQ]
    (ASSUME `ty_list_layout_fits t`)) THEN
  let entry = ASSUME `tisa_entry_ok ty_list t` in
  let kept = ASSUME `tisa_keeps ty_list_scratch_decls t v` in
  let word_keep r off bound =
     MP (SPECL [`t:tisa_state`;`v:tisa_state`;r;off] TY_LIST_ENTRY_WORD_KEEP)
        (CONJ entry (CONJ kept bound)) in
  SUBGOAL_THEN `8 * (val(tisa_fword t 22) + j) + 8 <= val(tisa_len t 6)` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  let operand = word_keep `6` `8 * (val(tisa_fword t 22) + j)`
     (CONJ (ARITH_RULE `6 < 7`)
           (ASSUME `8 * (val(tisa_fword t 22) + j) + 8 <= val(tisa_len t 6)`)) in
  ASM_REWRITE_TAC[ty_list_live_id;ty_list_operand_at;LET_DEF;LET_END_DEF;operand;pl_w;GSYM ty_list_word;MULT_CLAUSES] THEN
  ABBREV_TAC `y = val(ty_list_word t 6 (8 * (val(tisa_fword t 22) + j)))` THEN
  ASM_CASES_TAC `y < val(ty_list_word t 4 0)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `8 * y + 8 <= val(tisa_len t 5)` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[word_keep `5` `8 * y`
    (CONJ (ARITH_RULE `5 < 7`) (ASSUME `8 * y + 8 <= val(tisa_len t 5)`))]);;

let TY_LIST_FIRED_LIVE = prove
 (`!t u. tisa_entry_ok ty_list t /\ ty_list_layout_fits t /\
         ty_list_live_map_ok t (val(ty_list_word t 2 0)) /\
         tisa_run ty_list t = TStop 1 u
         ==> ty_list_input_live t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let ready = CONJ (ASSUME `tisa_entry_ok ty_list t`)
    (ASSUME `ty_list_live_map_ok t (val(ty_list_word t 2 0))`) in
  MP_TAC(MP (SPEC `t:tisa_state` TY_LIST_RUN_RESERVATIONS) ready) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `w:tisa_state`
      (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)))
    (X_CHOOSE_THEN `initial:tisa_state` (X_CHOOSE_THEN `v:tisa_state`
     (X_CHOOSE_THEN `w:tisa_state` (X_CHOOSE_THEN `log:((int64#int64)#num)list` STRIP_ASSUME_TAC))))) THENL
   [(let run = TRANS (SYM(ASSUME `tisa_run ty_list t = TStop 1 u`))
                    (ASSUME `tisa_run ty_list t = TStop k w`) in
    MP_TAC(CONJUNCT1(REWRITE_RULE[TISA_RESULT_INJ] run)) THEN
    MP_TAC(ASSUME `k = 0 \/ k = 2`) THEN ARITH_TAC);
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[TY_LIST_EXEC_SEQUENCE;TISA_THEN_CONT_EQ]
   (ASSUME `tisa_exec (TSeq ty_list_validate_layout ty_list_validate_all) t = TCont initial`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:tisa_state` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`t:tisa_state`;`q:tisa_state`] TY_LIST_LAYOUT_LIVE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `q:tisa_state` TY_LIST_VALIDATE_ALL_WP) THEN
  ASM_REWRITE_TAC[tisa_wp;TISA_RWP_CONT;ty_list_validated] THEN ASM_MESON_TAC[]);;

let TY_LIST_REFUSED_IFF = prove
 (`!t k u. tisa_entry_ok ty_list t /\ ty_list_layout_fits t /\
           ty_list_live_map_ok t (val(ty_list_word t 2 0)) /\
           tisa_run ty_list t = TStop k u
           ==> (k = 0 <=> ~ty_list_input_live t)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let entry = ASSUME `tisa_entry_ok ty_list t` and fits = ASSUME `ty_list_layout_fits t` in
  let live = ASSUME `ty_list_live_map_ok t (val(ty_list_word t 2 0))` in
  let ready = CONJ entry live in
  SUBGOAL_THEN `?v. tisa_exec ty_list_validate_layout t = TCont v`
    (X_CHOOSE_TAC `v:tisa_state`) THENL
   [MP_TAC(MATCH_MP TY_LIST_LAYOUT_ENTRY_WP entry) THEN
    MP_TAC(ISPEC `tisa_exec ty_list_validate_layout t` TISA_RESULT_CASES) THEN
    DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `v:tisa_state` ASSUME_TAC)
     (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `v:tisa_state` ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[tisa_wp;TISA_RWP_STOP] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  let layout = MP (SPECL [`t:tisa_state`;`v:tisa_state`] TY_LIST_LAYOUT_LIVE)
    (CONJ entry (CONJ fits (ASSUME `tisa_exec ty_list_validate_layout t = TCont v`))) in
  let valid,geo,agrees = match CONJUNCTS layout with
    | [a;b;c] -> a,b,c | _ -> failwith "type-list validation layout" in
  let validate = MP (SPEC `v:tisa_state` TY_LIST_VALIDATE_ALL_OUTCOMES) (CONJ valid geo) in
  MP_TAC(REWRITE_RULE[GSYM agrees] validate) THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [(DISCH_THEN(X_CHOOSE_THEN `i:tisa_state` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `tisa_exec (TSeq ty_list_validate_layout ty_list_validate_all) t = TCont i`
      ASSUME_TAC THENL [ASM_REWRITE_TAC[TY_LIST_EXEC_SEQUENCE;tisa_then];ALL_TAC] THEN
    MP_TAC(MATCH_MP TY_LIST_ADMIT_OPERANDS_WP ready) THEN
    ASM_REWRITE_TAC[tisa_wp;TISA_RWP_CONT] THEN STRIP_TAC THEN
    let before = MATCH_MP TY_LIST_COMMIT_GEOMETRY_ENTRY entry in
    let apart = MATCH_MP TY_LIST_PREPARE_ENTRY entry in
    let kept = ASSUME `tisa_keeps ty_list_scratch_decls t i` in
    let after = MP (SPECL [`t:tisa_state`;`i:tisa_state`] TY_LIST_SCRATCH_COMMIT_GEOMETRY)
      (CONJ before (CONJ apart kept)) in
    ASSUME_TAC before THEN ASSUME_TAC(CONJUNCT1 after) THEN
    SUBGOAL_THEN `ty_list_word i 2 0 = ty_list_word t 2 0` ASSUME_TAC THENL
     [MATCH_MP_TAC TY_LIST_ENTRY_WORD_KEEP THEN ASM_REWRITE_TAC[ARITH_RULE `2 < 7 /\ 0 + 8 = 8`] THEN
      ASM_MESON_TAC[ty_list_commit_geometry];ALL_TAC] THEN
    MP_TAC(SPECL [`i:tisa_state`;`val(ty_list_word t 2 0)`] TY_LIST_SEED_AND_CONSTRUCT_WP) THEN
    ASM_REWRITE_TAC[tisa_wp] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2 o REWRITE_RULE[tisa_rwp]) THEN
    DISCH_TAC THEN MP_TAC(MATCH_MP TY_LIST_RUN_RESERVATIONS ready) THEN
    ASM_REWRITE_TAC[TY_LIST_PREPARE_PHASES;tisa_then;TISA_RESULT_INJ;ARITH_EQ] THEN
    BETA_TAC THEN ASM_MESON_TAC[ARITH_RULE `~(0 = 2)`]);
    DISCH_THEN(X_CHOOSE_TAC `v':tisa_state`) THEN
    SUBGOAL_THEN `tisa_exec ty_list_prepare t = TStop 0 v'` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[TY_LIST_PREPARE_PHASES;TY_LIST_EXEC_SEQUENCE;tisa_then];ALL_TAC] THEN
    let stopped = CONJUNCT1(MATCH_MP TY_LIST_PREPARE_STOPS
      (CONJ entry (ASSUME `tisa_exec ty_list_prepare t = TStop 0 v'`))) in
    ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[TISA_RESULT_INJ]
      (TRANS (SYM(ASSUME `tisa_run ty_list t = TStop k u`)) stopped)))]);;
