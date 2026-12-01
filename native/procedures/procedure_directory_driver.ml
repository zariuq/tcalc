(* Relate a selected clause to the native driver's borrowed step array. *)
needs "native/procedures/procedure_directory.ml";;
needs "native/driver/driver.ml";;
needs "native/abi/native_abi_decl_load.ml";;

let PROCEDURE_DIRECTORY_RESULT_RANGE = prove
 (`!dir pid clause position first finish.
    procedure_directory_lookup dir pid clause position = SOME(first,finish)
    ==> first <= finish /\ finish <= LENGTH(SND(SND dir))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_directory_lookup;LET_DEF;LET_END_DEF] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT;option_INJ;PAIR_EQ]) THEN
  STRIP_TAC THEN ASM_ARITH_TAC);;

let PROCEDURE_DIRECTORY_DRIVER_WORDS = prove
 (`!m (base:int64) dir pid clause position first finish.
    let steps = SND(SND dir) in
    let start = word_add base (word(native_abi_StepBytes * first)) in
    let stop = word_add base (word(native_abi_StepBytes * finish)) in
    val base + native_abi_StepBytes * LENGTH steps < 2 EXP 64 /\
    (!i f. i < LENGTH steps /\ f < native_abi_StepWords ==>
      drv_word m (word_add base (word(native_abi_StepBytes * i + native_abi_WordBytes * f))) =
        EL f (EL i steps)) /\
    procedure_directory_lookup dir pid clause position = SOME(first,finish)
    ==> val start + native_abi_StepBytes * (finish - first) = val stop /\ val stop < 2 EXP 64 /\
        word_add start (word(native_abi_StepBytes * (finish - first))) = stop /\
        (!i f. i < finish - first /\ f < native_abi_StepWords ==>
          drv_word m (word_add start (word(native_abi_StepBytes * i + native_abi_WordBytes * f))) =
          EL f (EL i (list_of_seq (\j. EL (first + j) steps) (finish - first))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;NATIVE_ABI_StepBytes;
    NATIVE_ABI_StepWords;NATIVE_ABI_WordBytes] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "code") (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP PROCEDURE_DIRECTORY_RESULT_RANGE th)))) THEN
  SUBGOAL_THEN `val(word_add (base:int64) (word(144 * first))) = val base + 144 * first /\
                val(word_add (base:int64) (word(144 * finish))) = val base + 144 * finish`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(ASM_ARITH_TAC THEN NO_TAC) THENL
   [REWRITE_TAC[DRV_ADDR_ASSOC] THEN
    SUBGOAL_THEN `144 * first + 144 * (finish - first) = 144 * finish` SUBST1_TAC THEN ASM_ARITH_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ;DRV_ADDR_ASSOC;
      ARITH_RULE `144 * first + (144 * i + 8 * f) = 144 * (first + i) + 8 * f`] THEN
    USE_THEN "code" (MP_TAC o SPECL [`first + i`;`f:num`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC;SIMP_TAC[]]]);;
