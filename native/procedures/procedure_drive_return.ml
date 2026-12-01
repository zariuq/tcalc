(* Read back the prepared driver descriptor in its caller's memory. *)
needs "native/procedures/procedure_drive_ready.ml";;

let PROCEDURE_PREPARE_RETURN_WORD = prove
 (`!m u prepare_sp base len off.
    val base + len <= 2 EXP 64 /\ off + 8 <= len /\
    (val base + len <= val prepare_sp - 40 \/ val prepare_sp + 8 <= val base) /\
    (!a. ~tisa_saved prepare_sp a ==> m a = tmem u a)
    ==> drv_word m (word_add base (word off)) =
        drv_word (tmem u) (word_add base (word off))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC DRV_WORD_AGREE THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[DRV_ADDR_ASSOC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `word_add base (word(off + j)):int64` o
    check (is_forall o concl)) THEN REWRITE_TAC[tisa_saved] THEN
  MP_TAC(SPECL [`base:int64`;`off + j`] TISA_VAL_OFFSET) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC]);;

let PROCEDURE_PREPARE_HOLDS_RETURN = prove
 (`!t u m prepare_sp (P:(int64 list)list) bw nbw lpc nl.
    let first = val(tisa_fword t 22) in
    let plan = word_add (tisa_base t 0) (word(144 * first)) in
    tisa_entry_ok procedure_drive_prepare t /\
    144 * (first + LENGTH P) <= val(tisa_len t 0) /\
    8 * nbw <= val(tisa_len t 2) /\ 8 * nl <= val(tisa_len t 3) /\
    (!r. r < 5 ==> val(tisa_len t r) = 0 \/
       val(tisa_base t r) + val(tisa_len t r) <= val prepare_sp - 40 \/
       val prepare_sp + 8 <= val(tisa_base t r)) /\
    (!a. ~tisa_saved prepare_sp a ==> m a = tmem u a) /\
    drv_holds (tmem u) (tisa_base t 4) plan (LENGTH P) (tisa_base t 1)
      (tisa_base t 2) (tisa_base t 3) (tisa_fword t 20) (tisa_fword t 21) P bw nbw lpc nl
    ==> drv_holds m (tisa_base t 4) plan (LENGTH P) (tisa_base t 1)
      (tisa_base t 2) (tisa_base t 3) (tisa_fword t 20) (tisa_fword t 21) P bw nbw lpc nl`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `first = val(tisa_fword t 22)` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let entry = ASSUME `tisa_entry_ok procedure_drive_prepare t` in
  REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC(MATCH_MP PROCEDURE_DRIVE_PREPARE_ENTRY entry) THEN
  ASSUME_TAC(MATCH_MP PROCEDURE_DRIVE_PREPARE_READ_REGIONS entry) THEN
  SUBGOAL_THEN
   `!r off. r < 5 /\ off + 8 <= val(tisa_len t r)
      ==> drv_word m (word_add (tisa_base t r) (word off)) =
          drv_word (tmem u) (word_add (tisa_base t r) (word off))`
   (LABEL_TAC "returned") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`m:int64->byte`;`u:tisa_state`;`prepare_sp:int64`;`tisa_base t r`;
      `val(tisa_len t r)`;`off:num`] PROCEDURE_PREPARE_RETURN_WORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `val(tisa_base t r) + val(tisa_len t r) <= 2 EXP 64` ASSUME_TAC THENL
     [ASM_CASES_TAC `r = 4` THENL
       [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        SUBGOAL_THEN `r < 4` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
        ASM_MESON_TAC[LT_IMP_LE]];
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ARITH_RULE `off + 8 <= len ==> ~(len = 0)`]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o REWRITE_RULE[drv_holds;DRV_ADDR_ASSOC] o
    check(fun th -> fst(strip_comb(concl th)) = `drv_holds`)) THEN
  REWRITE_TAC[drv_holds;DRV_ADDR_ASSOC] THEN ASM_REWRITE_TAC[] THEN
  let transfer =
    W(fun (_,goal) -> TRANS_TAC EQ_TRANS (subst [`tmem u`,`m:int64->byte`] (lhs goal))) THEN
    CONJ_TAC THENL
     [USE_THEN "returned" (fun th -> FIRST
       [MATCH_MP_TAC th;
        MATCH_MP_TAC(REWRITE_RULE[WORD_ADD_0] (SPECL [`4`;`0`] th))]) THEN
      ASM_ARITH_TAC;
      ASM_SIMP_TAC[]] in
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN transfer);;

let PROCEDURE_DIRECTORY_PREPARE_RETURN =
  let holds = REWRITE_RULE[LET_DEF;LET_END_DEF] (SPEC_ALL PROCEDURE_DIRECTORY_PREPARE_HOLDS) in
  let inputs,ready = dest_imp(concl holds) in
  let executed = `tisa_run procedure_drive_prepare t = TStop 1 u` in
  let actual = `tisa_run procedure_drive_prepare t = TStop k u` in
  let state = `(!r. r < 5 ==> val(tisa_len t r) = 0 \/
                  val(tisa_base t r) + val(tisa_len t r) <= val prepare_sp - 40 \/
                  val prepare_sp + 8 <= val(tisa_base t r)) /\
               (!a. ~tisa_saved prepare_sp a ==> m a = tmem u a)` in
  let post = mk_conj(`k = 1`,subst[`m:int64->byte`,`tmem u`] ready) in
  GEN_ALL(prove(mk_imp(mk_conj(subst[actual,executed] inputs,state),post),
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `procedure_drive_prepare_bounds t` ASSUME_TAC THENL
     [MATCH_MP_TAC PROCEDURE_DIRECTORY_PREPARE_BOUNDS THEN
      MAP_EVERY EXISTS_TAC [`dir:(num#num)list#(num#num)list#(int64 list)list`;
        `pid:num`;`clause:num`;`position:num`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(MATCH_MP PROCEDURE_DRIVE_PREPARE_RUN
      (CONJ (ASSUME `tisa_entry_ok procedure_drive_prepare t`) (ASSUME actual))) THEN
    ASM_REWRITE_TAC[procedure_drive_prepare_post] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    MP_TAC holds THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC `first = val(tisa_fword t 22)` THEN
    ABBREV_TAC `finish = val(tisa_fword t 23)` THEN
    ABBREV_TAC `selected = list_of_seq (\j. EL (first + j) (SND(SND(dir:(num#num)list#(num#num)list#(int64 list)list))))
                  (finish - first)` THEN
    SUBGOAL_THEN `LENGTH(selected:(int64 list)list) = finish - first` ASSUME_TAC THENL
     [EXPAND_TAC "selected" THEN REWRITE_TAC[LENGTH_LIST_OF_SEQ];ALL_TAC] THEN
    SUBGOAL_THEN `144 * (first + LENGTH(selected:(int64 list)list)) <= val(tisa_len t 0)`
      ASSUME_TAC THENL
     [MP_TAC(MATCH_MP PROCEDURE_DIRECTORY_RESULT_RANGE
       (ASSUME `procedure_directory_lookup dir pid clause position = SOME(first,finish)`)) THEN
      MP_TAC(REWRITE_RULE[procedure_drive_prepare_bounds;NATIVE_ABI_StepBytes]
        (ASSUME `procedure_drive_prepare_bounds t`)) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`t:tisa_state`;`u:tisa_state`;`m:int64->byte`;`prepare_sp:int64`;
      `selected:(int64 list)list`;`bw:num->int64`;`nbw:num`;`lpc:num->num`;`nl:num`]
      PROCEDURE_PREPARE_HOLDS_RETURN) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC));;
