(* A prepared descriptor borrows the compiled clause and driver tables. *)
needs "native/leaves/procedure_drive_prepare/procedure_drive_prepare.ml";;
needs "native/procedures/procedure_directory_driver.ml";;

let PROCEDURE_DRIVE_PREPARE_READ_REGIONS = prove
 (`!t. tisa_entry_ok procedure_drive_prepare t ==>
    !r. r < 4 ==>
        val(tisa_base t r) + val(tisa_len t r) < 2 EXP 64 /\
        (val(tisa_len t r) = 0 \/
         val(tisa_base t r) + val(tisa_len t r) <= val(tregs t 0) + 144 \/
         val(tregs t 0) + 192 <= val(tisa_base t r)) /\
        (val(tisa_len t r) = 0 \/
         val(tisa_base t r) + val(tisa_len t r) <= val(tisa_base t 4) \/
         val(tisa_base t 4) + val(tisa_len t 4) <= val(tisa_base t r))`,
  GEN_TAC THEN REWRITE_TAC[PROCEDURE_DRIVE_PREPARE_TERM;tisa_entry_ok;tisa_decls_ok;
    tisa_pairs_ok;tisa_pair_ok;tisa_init_ok;tisa_region_ok;tisa_canonical;tisa_norm;
    tisa_frame;tisa_len;tisa_base] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(val(tisa_fword t 9) = 0)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `64 <= val(tisa_fword t 9)`) THEN ARITH_TAC;ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~(val(tisa_fword t 9) = 0)`]) THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let PROCEDURE_DRIVE_PREPARE_READS = prove
 (`!t k u r.
    tisa_entry_ok procedure_drive_prepare t /\
    tisa_run procedure_drive_prepare t = TStop k u /\ r < 4
    ==> !a. val(tisa_base t r) <= val a /\ val a < val(tisa_base t r) + val(tisa_len t r)
            ==> tmem u a = tmem t a`,
  let only_output = prove
   (`!r. tisa_rw (tisa_decls procedure_drive_prepare) r <=> r = 4`,
    GEN_TAC THEN REWRITE_TAC[PROCEDURE_DRIVE_PREPARE_DECLS;tisa_rw;LENGTH;
      ARITH_RULE `r < SUC(SUC(SUC(SUC(SUC 0)))) <=> r=0 \/ r=1 \/ r=2 \/ r=3 \/ r=4`] THEN
    EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) MP_TAC);
      DISCH_THEN SUBST1_TAC] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN REWRITE_TAC[FST;ARITH_EQ]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `r:num` (MATCH_MP PROCEDURE_DRIVE_PREPARE_READ_REGIONS
    (ASSUME `tisa_entry_ok procedure_drive_prepare t`))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`procedure_drive_prepare`;`t:tisa_state`;`k:num`;`u:tisa_state`] TISA_RUN_KEEPS) THEN
  ASM_REWRITE_TAC[PROCEDURE_DRIVE_PREPARE_WF;tisa_keeps;tisa_writable;
    only_output;UNWIND_THM2] THEN
  DISCH_THEN(LABEL_TAC "keeps" o CONJUNCT2) THEN X_GEN_TAC `a:int64` THEN STRIP_TAC THEN
  USE_THEN "keeps" MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let PROCEDURE_DRIVE_PREPARE_READ_WORD = prove
 (`!t k u r off.
    tisa_entry_ok procedure_drive_prepare t /\
    tisa_run procedure_drive_prepare t = TStop k u /\ r < 4 /\ off + 8 <= val(tisa_len t r)
    ==> drv_word (tmem u) (word_add (tisa_base t r) (word off)) =
        drv_word (tmem t) (word_add (tisa_base t r) (word off))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC DRV_WORD_AGREE THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[DRV_ADDR_ASSOC] THEN
  let entry = ASSUME `tisa_entry_ok procedure_drive_prepare t` in
  let executed = ASSUME `tisa_run procedure_drive_prepare t = TStop k u` in
  let belongs = ASSUME `(r:num) < 4` in
  let read = MP (SPECL [`t:tisa_state`;`k:num`;`u:tisa_state`;`r:num`] PROCEDURE_DRIVE_PREPARE_READS)
    (CONJ entry (CONJ executed belongs)) in
  ASSUME_TAC(CONJUNCT1(MP (SPEC `r:num` (MATCH_MP PROCEDURE_DRIVE_PREPARE_READ_REGIONS entry)) belongs)) THEN
  MATCH_MP_TAC(SPEC `word_add (tisa_base t r) (word(off + j)):int64` read) THEN
  SUBGOAL_THEN `val(word_add (tisa_base t r) (word(off + j))) =
                val(tisa_base t r) + off + j` SUBST1_TAC THENL
   [MP_TAC(SPECL [`tisa_base t r`;`off + j`] TISA_VAL_OFFSET) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC;ARITH_TAC];
    ASM_ARITH_TAC]);;

let PROCEDURE_DRIVE_PREPARE_HOLDS = prove
 (`!t u (P:(int64 list)list) bw nbw lpc nl.
    let first = val(tisa_fword t 22) in
    let plan = word_add (tisa_base t 0) (word(144 * first)) in
    tisa_entry_ok procedure_drive_prepare t /\ tisa_run procedure_drive_prepare t = TStop 1 u /\
    val(tisa_fword t 23) = first + LENGTH P /\
    8 * nbw <= val(tisa_len t 2) /\ 8 * nl <= val(tisa_len t 3) /\
    (!i f. i < LENGTH P /\ f < 18 ==>
      drv_word (tmem t) (word_add (tisa_base t 0) (word(144 * first + (144 * i + 8 * f)))) =
      EL f (EL i P)) /\
    (!j. j < nbw ==> drv_word (tmem t) (word_add (tisa_base t 2) (word(8 * j))) = bw j) /\
    (!j. j < nl ==> drv_word (tmem t) (word_add (tisa_base t 3) (word(8 * j))) = word(lpc j))
    ==> drv_holds (tmem u) (tisa_base t 4) plan (LENGTH P) (tisa_base t 1)
          (tisa_base t 2) (tisa_base t 3) (tisa_fword t 20) (tisa_fword t 21) P bw nbw lpc nl`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `first = val(tisa_fword t 22)` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let prepared = CONJ (ASSUME `tisa_entry_ok procedure_drive_prepare t`)
                     (ASSUME `tisa_run procedure_drive_prepare t = TStop 1 u`) in
  SUBGOAL_THEN `144 * (first + LENGTH(P:(int64 list)list)) <= val(tisa_len t 0)` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP PROCEDURE_DRIVE_PREPARE_RUN prepared) THEN
    REWRITE_TAC[procedure_drive_prepare_post;procedure_drive_prepare_bounds;NATIVE_ABI_StepBytes;
      ARITH_EQ] THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP PROCEDURE_DRIVE_PREPARE_READBACK prepared) THEN
  CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN
  REWRITE_TAC[tisa_read;GSYM drv_word;procedure_drive_prepare_words;
    NATIVE_ABI_StepBytes;LET_DEF;LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[drv_holds;DRV_ADDR_ASSOC] THEN ASM_REWRITE_TAC[LEFT_ADD_DISTRIB] THEN
  let keeps =
    W(fun (_,goal) -> TRANS_TAC EQ_TRANS (subst [`tmem t`,`tmem u`] (lhs goal))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PROCEDURE_DRIVE_PREPARE_READ_WORD THEN EXISTS_TAC `1` THEN
      ASM_REWRITE_TAC[ARITH_RULE `0 < 4 /\ 2 < 4 /\ 3 < 4`] THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[]] in
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN keeps);;

let PROCEDURE_DIRECTORY_PREPARE_BOUNDS = prove
 (`!t dir pid clause position.
    procedure_directory_lookup dir pid clause position =
      SOME(val(tisa_fword t 22),val(tisa_fword t 23)) /\
    val(tisa_len t 0) = 144 * LENGTH(SND(SND dir))
    ==> procedure_drive_prepare_bounds t`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o MATCH_MP PROCEDURE_DIRECTORY_RESULT_RANGE) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[procedure_drive_prepare_bounds;NATIVE_ABI_StepBytes] THEN ASM_ARITH_TAC);;

let PROCEDURE_DIRECTORY_PREPARE_HOLDS = prove
 (`!t u dir pid clause position bw nbw lpc nl.
    let first = val(tisa_fword t 22) in
    let finish = val(tisa_fword t 23) in
    let packed = SND(SND dir) in
    let plan = word_add (tisa_base t 0) (word(144 * first)) in
    let selected = list_of_seq (\j. EL (first + j) packed) (finish - first) in
    tisa_entry_ok procedure_drive_prepare t /\
    tisa_run procedure_drive_prepare t = TStop 1 u /\
    procedure_directory_lookup dir pid clause position = SOME(first,finish) /\
    val(tisa_len t 0) = 144 * LENGTH packed /\
    8 * nbw <= val(tisa_len t 2) /\ 8 * nl <= val(tisa_len t 3) /\
    (!i f. i < LENGTH packed /\ f < 18 ==>
      drv_word (tmem t) (word_add (tisa_base t 0) (word(144 * i + 8 * f))) = EL f (EL i packed)) /\
    (!j. j < nbw ==> drv_word (tmem t) (word_add (tisa_base t 2) (word(8 * j))) = bw j) /\
    (!j. j < nl ==> drv_word (tmem t) (word_add (tisa_base t 3) (word(8 * j))) = word(lpc j))
    ==> drv_holds (tmem u) (tisa_base t 4) plan (finish - first) (tisa_base t 1)
          (tisa_base t 2) (tisa_base t 3) (tisa_fword t 20) (tisa_fword t 21) selected bw nbw lpc nl`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `first = val(tisa_fword t 22)` THEN
  ABBREV_TAC `finish = val(tisa_fword t 23)` THEN
  ABBREV_TAC `packed = SND(SND(dir:(num#num)list#(num#num)list#(int64 list)list))` THEN
  ABBREV_TAC `selected = list_of_seq (\j. EL (first + j) (packed:(int64 list)list)) (finish - first)` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let found = ASSUME `procedure_directory_lookup dir pid clause position = SOME(first,finish)` in
  STRIP_ASSUME_TAC(REWRITE_RULE[ASSUME `SND(SND(dir:(num#num)list#(num#num)list#(int64 list)list)) = packed`]
    (MATCH_MP PROCEDURE_DIRECTORY_RESULT_RANGE found)) THEN
  REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC(MATCH_MP PROCEDURE_DRIVE_PREPARE_ENTRY
    (ASSUME `tisa_entry_ok procedure_drive_prepare t`)) THEN
  SUBGOAL_THEN `LENGTH(selected:(int64 list)list) = finish - first` ASSUME_TAC THENL
   [EXPAND_TAC "selected" THEN REWRITE_TAC[LENGTH_LIST_OF_SEQ];ALL_TAC] THEN
  MP_TAC(SPECL [`t:tisa_state`;`u:tisa_state`;`selected:(int64 list)list`;
    `bw:num->int64`;`nbw:num`;`lpc:num->num`;`nl:num`] PROCEDURE_DRIVE_PREPARE_HOLDS) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_ARITH_TAC;
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `first + i < LENGTH(packed:(int64 list)list)` ASSUME_TAC THENL
       [ASM_ARITH_TAC;ALL_TAC] THEN
      EXPAND_TAC "selected" THEN
      ASM_SIMP_TAC[EL_LIST_OF_SEQ;
        ARITH_RULE `144 * first + (144 * i + 8 * f) = 144 * (first + i) + 8 * f`]];
    SIMP_TAC[]]);;
