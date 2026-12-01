(* Locate a clause and prepare its descriptor with one driver plan. *)
needs "native/driver/driver.ml";;
needs "native/leaves/procedure_locate/procedure_locate.ml";;
needs "native/procedures/procedure_frame_plan.ml";;
needs "native/procedures/procedure_drive_ready.ml";;

(* The preparation controls contain pid, clause, position, first, finish, and
   a discard slot. Bindings give procedures, clauses, packed code, the
   two-word span at controls 3 and 4, clause controls, clause bindings, the
   clause leaf table, the prepared descriptor, and the empty region. *)
let procedure_prepare_clause_locate_step = new_definition
 `procedure_prepare_clause_locate_step =
    [word 0;word 0;word 2;word 4;word 6;word 16;word 16;word 16;word 16;word 16;
     word 0;word 1;word 2;word 5;word 5;word 5;word 5;word 5]:int64 list`;;

let procedure_prepare_clause_build_step = new_definition
 `procedure_prepare_clause_build_step =
    [word 1;word 4;word 8;word 10;word 12;word 14;word 16;word 16;word 16;word 16;
     word 3;word 4;word 5;word 5;word 5;word 5;word 5;word 5]:int64 list`;;

let procedure_prepare_clause_plan = new_definition
 `procedure_prepare_clause_plan =
    [procedure_prepare_clause_locate_step;procedure_prepare_clause_build_step]`;;

let procedure_prepare_clause_program = new_definition
 `procedure_prepare_clause_program j =
    if j = 0 then procedure_locate else procedure_drive_prepare`;;

let PROCEDURE_PREPARE_CLAUSE_WORDS_TAC =
  REWRITE_TAC[procedure_prepare_clause_locate_step;procedure_prepare_clause_build_step] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC WORD_REDUCE_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];;

let PROCEDURE_PREPARE_CLAUSE_STEP_DATA = prove
 (`!bw.
    LENGTH procedure_prepare_clause_locate_step = 18 /\
    LENGTH procedure_prepare_clause_build_step = 18 /\
    EL 0 procedure_prepare_clause_locate_step = word 0 /\
    drv_base bw procedure_prepare_clause_locate_step 0 = bw 0 /\
    drv_base bw procedure_prepare_clause_locate_step 1 = bw 2 /\
    drv_base bw procedure_prepare_clause_locate_step 2 = bw 4 /\
    drv_base bw procedure_prepare_clause_locate_step 3 = bw 6 /\
    drv_len bw procedure_prepare_clause_locate_step 0 = bw 1 /\
    drv_len bw procedure_prepare_clause_locate_step 1 = bw 3 /\
    drv_len bw procedure_prepare_clause_locate_step 2 = bw 5 /\
    drv_len bw procedure_prepare_clause_locate_step 3 = bw 7 /\
    EL 10 procedure_prepare_clause_locate_step = word 0 /\
    EL 11 procedure_prepare_clause_locate_step = word 1 /\
    EL 12 procedure_prepare_clause_locate_step = word 2 /\
    EL 17 procedure_prepare_clause_locate_step = word 5 /\
    EL 0 procedure_prepare_clause_build_step = word 1 /\
    drv_base bw procedure_prepare_clause_build_step 0 = bw 4 /\
    drv_base bw procedure_prepare_clause_build_step 1 = bw 8 /\
    drv_base bw procedure_prepare_clause_build_step 2 = bw 10 /\
    drv_base bw procedure_prepare_clause_build_step 3 = bw 12 /\
    drv_base bw procedure_prepare_clause_build_step 4 = bw 14 /\
    drv_len bw procedure_prepare_clause_build_step 0 = bw 5 /\
    drv_len bw procedure_prepare_clause_build_step 1 = bw 9 /\
    drv_len bw procedure_prepare_clause_build_step 2 = bw 11 /\
    drv_len bw procedure_prepare_clause_build_step 3 = bw 13 /\
    drv_len bw procedure_prepare_clause_build_step 4 = bw 15 /\
    EL 10 procedure_prepare_clause_build_step = word 3 /\
    EL 11 procedure_prepare_clause_build_step = word 4 /\
    EL 17 procedure_prepare_clause_build_step = word 5`,
  GEN_TAC THEN REWRITE_TAC[procedure_prepare_clause_locate_step;procedure_prepare_clause_build_step;
    drv_base;drv_len;LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

let PROCEDURE_PREPARE_CLAUSE_SELECT = prove
 (`procedure_prepare_clause_program (val(EL 0 procedure_prepare_clause_locate_step)) =
      procedure_locate /\
   procedure_prepare_clause_program (val(EL 0 procedure_prepare_clause_build_step)) =
      procedure_drive_prepare`,
  REWRITE_TAC[procedure_prepare_clause_program] THEN PROCEDURE_PREPARE_CLAUSE_WORDS_TAC);;

let PROCEDURE_PREPARE_CLAUSE_LOCATE_INPUT = prove
 (`!bw ctl budget cfr m used t.
    drv_child bw ctl budget cfr procedure_prepare_clause_locate_step m used t
    ==> tisa_base t 0 = bw 0 /\ tisa_len t 0 = bw 1 /\
        tisa_base t 1 = bw 2 /\ tisa_len t 1 = bw 3 /\
        tisa_base t 2 = bw 4 /\ tisa_len t 2 = bw 5 /\
        tisa_base t 3 = bw 6 /\ tisa_len t 3 = bw 7 /\
        tisa_fword t 22 = drv_cw ctl m (word 0) /\
        tisa_fword t 23 = drv_cw ctl m (word 1) /\
        tregs t 1 = drv_cw ctl m (word 2) /\ tisa_fword t 21 = used`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  let child = ASSUME `drv_child bw ctl budget cfr procedure_prepare_clause_locate_step m used t` in
  let regions = CONJUNCT2(MATCH_MP DRV_CHILD_REGIONS child) in
  MAP_EVERY (MP_TAC o C SPEC regions) [`0`;`1`;`2`;`3`] THEN
  REWRITE_TAC[PROCEDURE_PREPARE_CLAUSE_STEP_DATA;ARITH_RULE `0 < 9 /\ 1 < 9 /\ 2 < 9 /\ 3 < 9`] THEN
  REPEAT STRIP_TAC THEN STRIP_ASSUME_TAC(REWRITE_RULE[drv_child] child) THEN
  ASM_SIMP_TAC[drv_fw;drv_regs;ARITH_RULE `21 < 24 /\ 22 < 24 /\ 23 < 24`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN PROCEDURE_PREPARE_CLAUSE_WORDS_TAC);;

let PROCEDURE_PREPARE_CLAUSE_BUILD_INPUT = prove
 (`!bw ctl budget cfr m used t.
    drv_child bw ctl budget cfr procedure_prepare_clause_build_step m used t
    ==> tisa_base t 0 = bw 4 /\ tisa_len t 0 = bw 5 /\
        tisa_base t 1 = bw 8 /\ tisa_len t 1 = bw 9 /\
        tisa_base t 2 = bw 10 /\ tisa_len t 2 = bw 11 /\
        tisa_base t 3 = bw 12 /\ tisa_len t 3 = bw 13 /\
        tisa_base t 4 = bw 14 /\ tisa_len t 4 = bw 15 /\
        tisa_fword t 20 = budget /\ tisa_fword t 21 = used /\
        tisa_fword t 22 = drv_cw ctl m (word 3) /\ tisa_fword t 23 = drv_cw ctl m (word 4)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  let child = ASSUME `drv_child bw ctl budget cfr procedure_prepare_clause_build_step m used t` in
  let regions = CONJUNCT2(MATCH_MP DRV_CHILD_REGIONS child) in
  MAP_EVERY (MP_TAC o C SPEC regions) [`0`;`1`;`2`;`3`;`4`] THEN
  REWRITE_TAC[PROCEDURE_PREPARE_CLAUSE_STEP_DATA;ARITH_RULE `0 < 9 /\ 1 < 9 /\ 2 < 9 /\ 3 < 9 /\ 4 < 9`] THEN
  REPEAT STRIP_TAC THEN STRIP_ASSUME_TAC(REWRITE_RULE[drv_child] child) THEN
  ASM_SIMP_TAC[drv_fw;ARITH_RULE `20 < 24 /\ 21 < 24 /\ 22 < 24 /\ 23 < 24`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN PROCEDURE_PREPARE_CLAUSE_WORDS_TAC);;

let PROCEDURE_LOCATE_RESULT_WORDS = prove
 (`!t k u first finish.
    tisa_entry_ok procedure_locate t /\ tisa_run procedure_locate t = TStop k u /\
    procedure_locate_expected t = SOME(first,finish)
    ==> k = 1 /\ tisa_fword u 18 = word 1 /\ tisa_fword u 21 = tisa_fword t 21 /\
        drv_word (tmem u) (tisa_base t 3) = word first /\
        drv_word (tmem u) (word_add (tisa_base t 3) (word 8)) = word finish`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let entry = ASSUME `tisa_entry_ok procedure_locate t` in
  STRIP_ASSUME_TAC(MATCH_MP PROCEDURE_LOCATE_ENTRY entry) THEN
  MP_TAC(MATCH_MP PROCEDURE_LOCATE_RUN
    (CONJ entry (ASSUME `tisa_run procedure_locate t = TStop k u`))) THEN
  ASM_REWRITE_TAC[procedure_locate_post;option_DISTINCT;option_INJ;
    UNWIND_THM1;UNWIND_THM2;FST;SND] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[drv_word] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM tisa_read] THEN LEAF_FOCUS_TAC TISA_STATE_NORM_TAC);;

let PROCEDURE_PREPARE_CLAUSE_SPAN_WORD = prove
 (`!ctl u j.
    val ctl + 48 <= 2 EXP 64 /\ j < 2
    ==> drv_cw ctl (drv_after ctl procedure_prepare_clause_locate_step u) (word(3+j)) =
        drv_word (tmem u) (word_add (word_add ctl (word 24)) (word(8*j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[drv_cw] THEN
  SUBGOAL_THEN `val(word(3+j):int64) = 3+j` SUBST1_TAC THENL
   [MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[DRV_ADDR_ASSOC;ARITH_RULE `8 * (3+j) = 24 + 8*j`;
    drv_after;PROCEDURE_PREPARE_CLAUSE_STEP_DATA] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  MATCH_MP_TAC PROCEDURE_WRITE_WORD_APART THEN REWRITE_TAC[drv_apart] THEN
  SUBGOAL_THEN `val(word_add ctl (word(24 + 8*j)):int64) = val ctl + (24 + 8*j)` SUBST1_TAC THENL
   [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add ctl (word 40):int64) = val ctl + 40` SUBST1_TAC THENL
   [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let PROCEDURE_PREPARE_CLAUSE_SPAN = prove
 (`!bw ctl budget cfr m used t0 k0 u0 t first finish.
    drv_child bw ctl budget cfr procedure_prepare_clause_locate_step m used t0 /\
    tisa_entry_ok procedure_locate t0 /\ tisa_run procedure_locate t0 = TStop k0 u0 /\
    procedure_locate_expected t0 = SOME(first,finish) /\
    drv_child bw ctl budget cfr procedure_prepare_clause_build_step
      (drv_after ctl procedure_prepare_clause_locate_step u0) (tisa_fword u0 21) t /\
    bw 6 = word_add ctl (word 24) /\ val ctl + 48 <= 2 EXP 64
    ==> k0 = 1 /\ tisa_fword t 22 = word first /\ tisa_fword t 23 = word finish /\
        tisa_fword t 20 = budget /\ tisa_fword t 21 = used`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PROCEDURE_PREPARE_CLAUSE_LOCATE_INPUT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PROCEDURE_PREPARE_CLAUSE_BUILD_INPUT) THEN
  MP_TAC(SPECL [`t0:tisa_state`;`k0:num`;`u0:tisa_state`;`first:num`;`finish:num`]
    PROCEDURE_LOCATE_RESULT_WORDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun index -> MP_TAC(SPECL [`ctl:int64`;`u0:tisa_state`;index]
    PROCEDURE_PREPARE_CLAUSE_SPAN_WORD)) [`0`;`1`] THEN
  ASM_REWRITE_TAC[ARITH_RULE
    `0 < 2 /\ 1 < 2 /\ 3 + 0 = 3 /\ 3 + 1 = 4 /\ 8 * 0 = 0 /\ 8 * 1 = 8`;
    WORD_ADD_0] THEN MESON_TAC[]);;

let procedure_directory_rows = new_definition
 `procedure_directory_rows (m:int64->byte) base (rows:(num#num)list) <=>
    !i. i < LENGTH rows ==>
        (val(drv_word m (word_add base (word(16*i)))),
         val(drv_word m (word_add base (word(16*i+8))))) = EL i rows`;;

let procedure_prepare_directory = new_definition
 `procedure_prepare_directory bw (m:int64->byte) (dir:(num#num)list#(num#num)list#(int64 list)list) <=>
    val(bw 1:int64) = 16 * LENGTH(FST dir) /\
    val(bw 3:int64) = 16 * LENGTH(FST(SND dir)) /\
    val(bw 5:int64) = 144 * LENGTH(SND(SND dir)) /\
    procedure_directory_rows m (bw 0) (FST dir) /\
    procedure_directory_rows m (bw 2) (FST(SND dir))`;;

let PROCEDURE_LOCATE_CHILD_ROWS = prove
 (`!bw ctl budget cfr step m used t r rows.
    drv_child bw ctl budget cfr step m used t /\ 48 <= val cfr /\
    val(tisa_base t r) + val(tisa_len t r) <= 2 EXP 64 /\
    drv_apart (word_sub cfr (word 48)) 304 (tisa_base t r) (val(tisa_len t r)) /\
    val(tisa_len t r) = 16 * LENGTH rows /\ procedure_directory_rows m (tisa_base t r) rows
    ==> !i. i < LENGTH rows ==> procedure_locate_row t r i = EL i rows`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  let read = SPEC `i:num` (REWRITE_RULE[procedure_directory_rows]
    (ASSUME `procedure_directory_rows m (tisa_base t r) rows`)) in
  MP_TAC read THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[procedure_locate_row;tisa_read;GSYM drv_word;PAIR_EQ] THEN
  let same_word idx address =
    REWRITE_TAC[GSYM(ARITH_RULE address)] THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
      `step:int64 list`;`m:int64->byte`;`used:int64`;`t:tisa_state`;
      `tisa_base t r`;`val(tisa_len t r)`;idx] PROCEDURE_FRAME_CHILD_WORD) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC;REWRITE_TAC[]] in
  CONJ_TAC THENL
   [same_word `2 * i` `8 * (2 * i) = 16 * i`;
    same_word `2 * i + 1` `8 * (2 * i + 1) = 16 * i + 8`]);;

let PROCEDURE_PREPARE_CLAUSE_LOOKUP = prove
 (`!bw ctl budget cfr m used t dir.
    drv_child bw ctl budget cfr procedure_prepare_clause_locate_step m used t /\
    tisa_entry_ok procedure_locate t /\ 48 <= val cfr /\
    procedure_prepare_directory bw m dir /\
    drv_apart (word_sub cfr (word 48)) 304 (bw 0) (val(bw 1)) /\
    drv_apart (word_sub cfr (word 48)) 304 (bw 2) (val(bw 3))
    ==> procedure_locate_expected t =
        procedure_directory_lookup dir (val(drv_cw ctl m (word 0)))
          (val(drv_cw ctl m (word 1))) (val(drv_cw ctl m (word 2)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o MATCH_MP PROCEDURE_PREPARE_CLAUSE_LOCATE_INPUT) THEN
  FIRST_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o REWRITE_RULE[procedure_prepare_directory] o
    check (fun th -> fst(strip_comb(concl th)) = `procedure_prepare_directory`)) THEN
  MAP_EVERY (fun (extent,region) -> ASSUME_TAC(REWRITE_RULE[ASSUME extent] (ASSUME region)))
   [`val((bw:num->int64) 1) = 16 * LENGTH(FST(dir:(num#num)list#(num#num)list#(int64 list)list))`,
    `drv_apart (word_sub cfr (word 48)) 304 (bw 0) (val(bw 1))`;
    `val((bw:num->int64) 3) = 16 * LENGTH(FST(SND(dir:(num#num)list#(num#num)list#(int64 list)list)))`,
    `drv_apart (word_sub cfr (word 48)) 304 (bw 2) (val(bw 3))`] THEN
  MP_TAC(MATCH_MP PROCEDURE_LOCATE_ENTRY (ASSUME `tisa_entry_ok procedure_locate t`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`t:tisa_state`;`dir:(num#num)list#(num#num)list#(int64 list)list`] PROCEDURE_LOCATE_DIRECTORY) THEN
  ASM_REWRITE_TAC[procedure_directory_view;NATIVE_ABI_StepBytes] THEN DISCH_THEN MATCH_MP_TAC THEN
  let same_rows = fun r rows ->
    MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
      `procedure_prepare_clause_locate_step`;`m:int64->byte`;`used:int64`;`t:tisa_state`;r;rows]
      PROCEDURE_LOCATE_CHILD_ROWS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC;SIMP_TAC[]] in
  CONJ_TAC THENL
   [same_rows `0` `FST(dir:(num#num)list#(num#num)list#(int64 list)list)`;
    same_rows `1` `FST(SND(dir:(num#num)list#(num#num)list#(int64 list)list))`]);;

let PROCEDURE_PREPARE_CLAUSE_RUN = prove
 (`!bw ctl budget cfr i m used res dir.
    let lookup = procedure_directory_lookup dir (val(drv_cw ctl m (word 0)))
                   (val(drv_cw ctl m (word 1))) (val(drv_cw ctl m (word 2))) in
    drv_sem procedure_prepare_clause_program bw ctl budget cfr procedure_prepare_clause_plan i m used res /\
    procedure_prepare_directory bw m dir /\ 48 <= val cfr /\
    drv_apart (word_sub cfr (word 48)) 304 (bw 0) (val(bw 1)) /\
    drv_apart (word_sub cfr (word 48)) 304 (bw 2) (val(bw 3)) /\
    bw 6 = word_add ctl (word 24) /\ val ctl + 48 <= 2 EXP 64
    ==> if val budget < val used then res = (word 3,i,m,used)
        else ?t0 k0 u0.
          drv_child bw ctl budget cfr procedure_prepare_clause_locate_step m used t0 /\
          tisa_entry_ok procedure_locate t0 /\ tisa_run procedure_locate t0 = TStop k0 u0 /\
          (if lookup = NONE
           then k0 = 2 /\ res = (word 2,i,drv_after ctl procedure_prepare_clause_locate_step u0,used)
           else ?first finish t u.
             lookup = SOME(first,finish) /\ k0 = 1 /\
             drv_child bw ctl budget cfr procedure_prepare_clause_build_step
               (drv_after ctl procedure_prepare_clause_locate_step u0) used t /\
             tisa_entry_ok procedure_drive_prepare t /\
             tisa_run procedure_drive_prepare t = TStop 1 u /\
             val(tisa_fword t 22) = first /\ val(tisa_fword t 23) = finish /\
             tisa_fword t 20 = budget /\ tisa_fword t 21 = used /\
             res = (word 1,i+2,drv_after ctl procedure_prepare_clause_build_step u,used))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;procedure_prepare_clause_plan;
    drv_sem;PROCEDURE_PREPARE_CLAUSE_SELECT] THEN
  ASM_CASES_TAC `val(budget:int64) < val(used:int64)` THEN ASM_REWRITE_TAC[] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `t0:tisa_state` (X_CHOOSE_THEN `k0:num` (X_CHOOSE_THEN `u0:tisa_state`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "after-lookup")))))))
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  let locate = end_itlist CONJ (map ASSUME
    [`drv_child bw ctl budget cfr procedure_prepare_clause_locate_step m used t0`;
     `tisa_entry_ok procedure_locate t0`; `tisa_run procedure_locate t0 = TStop k0 u0`]) in
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `m:int64->byte`;`used:int64`;`t0:tisa_state`;`dir:(num#num)list#(num#num)list#(int64 list)list`]
    PROCEDURE_PREPARE_CLAUSE_LOOKUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "lookup") THEN
  STRIP_ASSUME_TAC(MATCH_MP PROCEDURE_PREPARE_CLAUSE_LOCATE_INPUT (CONJUNCT1 locate)) THEN
  let outcome = REWRITE_RULE[procedure_locate_post] (MATCH_MP PROCEDURE_LOCATE_RUN (CONJUNCT2 locate)) in
  let common,cases = chop_list 4 (CONJUNCTS outcome) in
  MAP_EVERY ASSUME_TAC common THEN
  MAP_EVERY EXISTS_TAC [`t0:tisa_state`;`k0:num`;`u0:tisa_state`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(hd cases) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
    (X_CHOOSE_THEN `span:num#num` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THENL
   [SUBGOAL_THEN
      `procedure_directory_lookup dir (val(drv_cw ctl m (word 0))) (val(drv_cw ctl m (word 1)))
         (val(drv_cw ctl m (word 2))) = NONE` ASSUME_TAC THENL
     [USE_THEN "lookup" (fun th -> REWRITE_TAC[GSYM th]) THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REMOVE_THEN "after-lookup" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `first = FST(span:num#num)` THEN ABBREV_TAC `finish = SND(span:num#num)` THEN
  SUBGOAL_THEN `procedure_locate_expected t0 = SOME(first,finish)` ASSUME_TAC THENL
   [EXPAND_TAC "first" THEN EXPAND_TAC "finish" THEN REWRITE_TAC[PAIR] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
    `procedure_directory_lookup dir (val(drv_cw ctl m (word 0))) (val(drv_cw ctl m (word 1)))
       (val(drv_cw ctl m (word 2))) = SOME(first,finish)` ASSUME_TAC THENL
   [USE_THEN "lookup" (fun th -> REWRITE_TAC[GSYM th]) THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REMOVE_THEN "after-lookup" MP_TAC THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:tisa_state` (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "after-build"))))))) THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`m:int64->byte`;
    `used:int64`;`t0:tisa_state`;`k0:num`;`u0:tisa_state`;`t:tisa_state`;
    `first:num`;`finish:num`] PROCEDURE_PREPARE_CLAUSE_SPAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o MATCH_MP PROCEDURE_PREPARE_CLAUSE_BUILD_INPUT) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[procedure_prepare_directory]
    (ASSUME `procedure_prepare_directory bw m dir`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PROCEDURE_DIRECTORY_RESULT_RANGE) THEN
  SUBGOAL_THEN `val(word first:int64) = first /\ val(word finish:int64) = finish` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `(bw:num->int64) 5` VAL_BOUND_64) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN CONJ_TAC THEN MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `procedure_drive_prepare_bounds t` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[procedure_drive_prepare_bounds;NATIVE_ABI_StepBytes] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`t:tisa_state`;`k:num`;`u:tisa_state`] PROCEDURE_DRIVE_PREPARE_RUN) THEN
  ASM_REWRITE_TAC[procedure_drive_prepare_post] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REMOVE_THEN "after-build" MP_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `((i:num)+1)+1 = i+2`] THEN
  DISCH_THEN SUBST1_TAC THEN MAP_EVERY EXISTS_TAC [`first:num`;`finish:num`;`t:tisa_state`;`u:tisa_state`] THEN
  ASM_REWRITE_TAC[]);;
