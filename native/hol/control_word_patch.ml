(* Word-array updates, independent of any initialization program. *)
needs "native/leaves/common/leaf_lib.ml";;
needs "native/hol/memory_words.ml";;

let CONTROL_WORD_WRITE = prove
 (`!base length i j (v:int64) m.
     val(base:int64) + length < 2 EXP 64 /\
     8 * i + 8 <= length /\ 8 * j + 8 <= length
     ==> drv_word (write (bytes(word_add base (word(8 * i)),8)) (val v) m)
                  (word_add base (word(8 * j))) =
         if i = j then v else drv_word m (word_add base (word(8 * j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `i:num = j` THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM TISA_WRITE_BYTES64;DRV_WORD_WRITE_SAME];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `val(word_add base (word(8 * i)):int64) = val base + 8 * i` ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add base (word(8 * j)):int64) = val base + 8 * j` ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[drv_word] THEN AP_TERM_TAC THEN MATCH_MP_TAC TISA_READ_WRITE_APART THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let CONTROL_WORD_PATCH = prove
 (`!indices base (values:num->int64) m length j.
     val(base:int64) + length < 2 EXP 64 /\ 8 * j + 8 <= length /\
     ALL (\i. 8 * i + 8 <= length) indices
     ==> drv_word
          (ITLIST (\i mem. write (bytes(word_add base (word(8 * i)),8))
                                (val(values i)) mem) indices m)
          (word_add base (word(8 * j))) =
         if MEM j indices then values j
         else drv_word m (word_add base (word(8 * j)))`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[ITLIST;MEM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ITLIST;MEM;ALL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`base:int64`;`length:num`;`h:num`;`j:num`;`(values:num->int64) h`;
    `ITLIST (\i mem. write (bytes(word_add base (word(8 * i)),8))
                           (val((values:num->int64) i)) mem) t m:(int64->byte)`] CONTROL_WORD_WRITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `h:num = j` THENL
   [ASM_REWRITE_TAC[];
    SUBGOAL_THEN `~(j:num = h)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `length:num` THEN ASM_REWRITE_TAC[]]);;

let CONTROL_MEM_REVERSE = prove
 (`!l:num list. !j. MEM j (REVERSE l) <=> MEM j l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[REVERSE;MEM_APPEND;MEM] THEN MESON_TAC[]);;

let CONTROL_INDEX_MEMBER = prove
 (`!j n. MEM j (REVERSE(list_of_seq (\i:num. i) n)) <=> j < n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CONTROL_MEM_REVERSE;MEM_EXISTS_EL;LENGTH_LIST_OF_SEQ] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN ASM_ARITH_TAC;
    DISCH_TAC THEN EXISTS_TAC `j:num` THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ]]);;

let control_word_patch_theorems =
 ["CONTROL_WORD_WRITE",CONTROL_WORD_WRITE;
  "CONTROL_WORD_PATCH",CONTROL_WORD_PATCH;
  "CONTROL_MEM_REVERSE",CONTROL_MEM_REVERSE;
  "CONTROL_INDEX_MEMBER",CONTROL_INDEX_MEMBER];;
