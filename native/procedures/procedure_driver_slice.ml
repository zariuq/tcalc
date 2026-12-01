(* Restrict the driver geometry and step admission to a chosen clause suffix. *)
needs "native/procedures/procedure_directory_driver.ml";;

let DRV_SLICE_RANGE = prove
 (`!base first count total.
    first + count <= total /\ val base + 144 * total < 2 EXP 64
    ==> val(word_add base (word(144 * first)):int64) = val base + 144 * first /\
        val(word_add base (word(144 * first)):int64) + 144 * count <= val base + 144 * total`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`base:int64`;`144 * first`] TISA_VAL_OFFSET) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC]);;

let DRV_LAYOUT_SLICE = prove
 (`!pc cfr d base total ctl nctl bind nbw leaves nl lpc lmc first count.
    drv_layout pc cfr d base total ctl nctl bind nbw leaves nl lpc lmc /\
    first + count <= total
    ==> drv_layout pc cfr d (word_add base (word(144 * first))) count
          ctl nctl bind nbw leaves nl lpc lmc`,
  let apart = prove
   (`!a l base first count total.
      drv_apart a l base (144 * total) /\
      first + count <= total /\ val base + 144 * total < 2 EXP 64
      ==> drv_apart a l (word_add base (word(144 * first))) (144 * count)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`base:int64`;`first:num`;`count:num`;`total:num`] DRV_SLICE_RANGE) THEN
    ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[drv_apart]) THEN
    REWRITE_TAC[drv_apart] THEN ASM_ARITH_TAC) in
  REPEAT GEN_TAC THEN REWRITE_TAC[drv_layout] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC apart THEN EXISTS_TAC `total:num` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MP_TAC(SPECL [`base:int64`;`first:num`;`count:num`;`total:num`] DRV_SLICE_RANGE) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let DRV_STEP_OK_SLICE = prove
 (`!progs pc cfr d base total nctl bind nbw leaves nl lpc lmc bw st first count.
    drv_step_ok progs pc cfr d base total nctl bind nbw leaves nl lpc lmc bw st /\
    first + count <= total /\ val base + 144 * total < 2 EXP 64
    ==> drv_step_ok progs pc cfr d (word_add base (word(144 * first))) count
          nctl bind nbw leaves nl lpc lmc bw st`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o REWRITE_RULE[drv_step_ok])
    (LABEL_TAC "range")) THEN
  STRIP_ASSUME_TAC(MATCH_MP
    (SPECL [`base:int64`;`first:num`;`count:num`;`total:num`] DRV_SLICE_RANGE)
    (ASSUME `first + count <= total /\ val(base:int64) + 144 * total < 2 EXP 64`)) THEN
  REWRITE_TAC[drv_step_ok] THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o SPECL [`r:num`;`a:int64`] o check
    (fun th -> length(fst(strip_forall(concl th))) = 2 &&
               can(find_term ((=) `drv_static`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `drv_static pc cfr d (word_add base (word(144 * first))) count bind nbw leaves nl lpc lmc a` THEN
  REWRITE_TAC[drv_static] THEN
  SUBGOAL_THEN `drv_in a (word_add base (word(144 * first))) (144 * count)
                    ==> drv_in a base (144 * total)` MP_TAC THENL
   [REWRITE_TAC[drv_in] THEN ASM_ARITH_TAC; MESON_TAC[]]);;

let PROCEDURE_DIRECTORY_DRIVER_ADMISSION = prove
 (`!dir pid clause position first finish progs pc cfr d base ctl nctl bind nbw leaves nl lpc lmc bw.
    let packed = SND(SND dir) in
    let total = LENGTH packed in
    let plan = word_add base (word(144 * first)) in
    let count = finish - first in
    let selected = list_of_seq (\j. EL (first + j) packed) count in
    procedure_directory_lookup dir pid clause position = SOME(first,finish) /\
    drv_layout pc cfr d base total ctl nctl bind nbw leaves nl lpc lmc /\
    ALL (drv_step_ok progs pc cfr d base total nctl bind nbw leaves nl lpc lmc bw) packed
    ==> drv_layout pc cfr d plan count ctl nctl bind nbw leaves nl lpc lmc /\
        ALL (drv_step_ok progs pc cfr d plan count nctl bind nbw leaves nl lpc lmc bw) selected`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `packed = SND(SND(dir:(num#num)list#(num#num)list#(int64 list)list))` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(MATCH_MP PROCEDURE_DIRECTORY_RESULT_RANGE
    (ASSUME `procedure_directory_lookup dir pid clause position = SOME(first,finish)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `first + (finish - first) <= LENGTH(packed:(int64 list)list)` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DRV_LAYOUT_SLICE THEN EXISTS_TAC `LENGTH(packed:(int64 list)list)` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM ALL_EL;LENGTH_LIST_OF_SEQ] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN
    MATCH_MP_TAC DRV_STEP_OK_SLICE THEN EXISTS_TAC `LENGTH(packed:(int64 list)list)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `first + j` o REWRITE_RULE[GSYM ALL_EL] o
        check(fun th -> fst(dest_const(fst(strip_comb(concl th)))) = "ALL")) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC;SIMP_TAC[]];
      ASM_MESON_TAC[drv_layout]]]);;
