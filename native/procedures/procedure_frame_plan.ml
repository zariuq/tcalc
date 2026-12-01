(* The activation plan clears the tail, installs the prefix, and returns
   with the initialized controls available to the procedure controller. *)
needs "native/leaves/procedure_frame/procedure_frame_words.ml";;
needs "native/procedures/procedure_work_controls.ml";;
needs "native/hol/zero_init.ml";;

let PROCEDURE_FRAME_PREFIX_CONTROLS = prove
 (`!is_seed t k u (args:num list) nctl.
    tisa_entry_ok (procedure_frame_prefix is_seed) t /\
    procedure_frame_prefix_post is_seed t k u /\ procedure_frame_prefix_supported t /\
    nctl = val(tisa_fword t 22) /\
    (!j. j < 7 ==> EL j args = val(procedure_frame_argument is_seed t j)) /\
    (!j. 15 <= j /\ j < nctl ==>
        drv_word (tmem t) (word_add (tisa_base t 1) (word(8 * (10 + j)))) = word 0)
    ==> procedure_work_controls (tmem u) (word_add (tisa_base t 1) (word 80))
          nctl (procedure_frame args)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[procedure_work_controls;procedure_control_word;TISA_WORD_ADD_OFFSETS;
    ARITH_RULE `80 + 8 * (j:num) = 8 * (10 + j)`] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`is_seed:bool`;`t:tisa_state`;`k:num`;`u:tisa_state`;`10 + j`]
    PROCEDURE_FRAME_PREFIX_POST_WORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `~(10 + (j:num) = 1) /\ ~(10 + j = 2) /\ 10 <= 10 + j /\
                          (10 + j < 25 <=> j < 15)`;COND_ID] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `(j:num) < 15` THENL
   [REWRITE_TAC[procedure_frame_prefix_value;procedure_frame;ADD_SUB2;
      CONV_RULE NUM_REDUCE_CONV (SPECL [`10`;`j:num`;`8`] SUB_ADD_LCANCEL);
      ARITH_RULE `~(10 + (j:num) = 0) /\ ~(10 + j = 1) /\ ~(10 + j = 2) /\ ~(10 + j < 10) /\
                  (10 + j < 17 <=> j <= 6) /\ (10 + j = 17 <=> j = 7)`] THEN
    ASM_CASES_TAC `(j:num) <= 6` THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `(j:num) = 7` THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `8 <= (j:num) /\ j - 8 < 7` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[WORD_VAL;VAL_BOUND_64];
    SUBGOAL_THEN `15 <= (j:num) /\ ~(j <= 6)` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[procedure_frame] THEN ARITH_TAC]);;

(* Private bindings are the arguments, activation, control tail and empty span.
   Both calls publish into control word 7. The constructor's inputs are 8--10. *)
let procedure_frame_zero_step = new_definition
 `procedure_frame_zero_step =
    [word 0;word 4;word 6;word 6;word 6;word 6;word 6;word 6;word 6;word 6;
     word 0;word 0;word 0;word 0;word 0;word 0;word 0;word 7]:int64 list`;;

let procedure_frame_prefix_step = new_definition
 `procedure_frame_prefix_step is_seed =
    [(if is_seed then word 1 else word 2);word 0;word 2;word 6;word 6;
     word 6;word 6;word 6;word 6;word 6;
     word 8;word 9;word 10;word 0;word 0;word 0;word 0;word 7]:int64 list`;;

let procedure_frame_plan = new_definition
 `procedure_frame_plan is_seed = [procedure_frame_zero_step;procedure_frame_prefix_step is_seed]`;;

let procedure_frame_plan_program = new_definition
 `procedure_frame_plan_program j =
    if j = 0 then zero_words else procedure_frame_prefix (j = 1)`;;

let PROCEDURE_FRAME_PLAN_WORDS_TAC =
  REWRITE_TAC[procedure_frame_zero_step;procedure_frame_prefix_step] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC WORD_REDUCE_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];;

let PROCEDURE_FRAME_PLAN_SELECT = prove
 (`procedure_frame_plan_program (val(EL 0 procedure_frame_zero_step)) = zero_words /\
   !is_seed. procedure_frame_plan_program (val(EL 0 (procedure_frame_prefix_step is_seed))) =
             procedure_frame_prefix is_seed`,
  CONJ_TAC THENL
   [REWRITE_TAC[procedure_frame_plan_program] THEN PROCEDURE_FRAME_PLAN_WORDS_TAC;
    GEN_TAC THEN BOOL_CASES_TAC `is_seed:bool` THEN
    REWRITE_TAC[procedure_frame_plan_program] THEN PROCEDURE_FRAME_PLAN_WORDS_TAC]);;

let PROCEDURE_FRAME_PLAN_BINDINGS = prove
 (`!bw is_seed.
     drv_base bw procedure_frame_zero_step 0 = bw 4 /\
     drv_len bw procedure_frame_zero_step 0 = bw 5 /\
     drv_base bw (procedure_frame_prefix_step is_seed) 0 = bw 0 /\
     drv_len bw (procedure_frame_prefix_step is_seed) 0 = bw 1 /\
     drv_base bw (procedure_frame_prefix_step is_seed) 1 = bw 2 /\
     drv_len bw (procedure_frame_prefix_step is_seed) 1 = bw 3`,
  REPEAT GEN_TAC THEN REWRITE_TAC[drv_base;drv_len] THEN CONV_TAC NUM_REDUCE_CONV THEN
  PROCEDURE_FRAME_PLAN_WORDS_TAC);;

let PROCEDURE_FRAME_PLAN_ZERO_CHILD = prove
 (`!bw ctl budget cfr m used t.
     drv_child bw ctl budget cfr procedure_frame_zero_step m used t
     ==> tisa_base t 0 = bw 4 /\ tisa_len t 0 = bw 5 /\
         tisa_fword t 20 = budget /\ tisa_fword t 21 = used`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  let child = ASSUME `drv_child bw ctl budget cfr procedure_frame_zero_step m used t` in
  MP_TAC(SPEC `0` (CONJUNCT2(MATCH_MP DRV_CHILD_REGIONS child))) THEN
  REWRITE_TAC[PROCEDURE_FRAME_PLAN_BINDINGS;ARITH_RULE `0 < 9`] THEN
  STRIP_TAC THEN STRIP_ASSUME_TAC(REWRITE_RULE[drv_child] child) THEN
  ASM_SIMP_TAC[drv_fw;ARITH_RULE `20 < 24 /\ 21 < 24`] THEN CONV_TAC NUM_REDUCE_CONV);;

let PROCEDURE_FRAME_PLAN_PREFIX_CHILD = prove
 (`!is_seed bw ctl budget cfr m used t.
     drv_child bw ctl budget cfr (procedure_frame_prefix_step is_seed) m used t
     ==> tisa_base t 0 = bw 0 /\ tisa_len t 0 = bw 1 /\
         tisa_base t 1 = bw 2 /\ tisa_len t 1 = bw 3 /\
         tisa_fword t 20 = budget /\ tisa_fword t 21 = used /\
         tisa_fword t 22 = drv_cw ctl m (word 8) /\
         tisa_fword t 23 = drv_cw ctl m (word 9) /\ tregs t 1 = drv_cw ctl m (word 10)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  let child = ASSUME `drv_child bw ctl budget cfr (procedure_frame_prefix_step is_seed) m used t` in
  let regions = CONJUNCT2(MATCH_MP DRV_CHILD_REGIONS child) in
  MP_TAC(SPEC `0` regions) THEN MP_TAC(SPEC `1` regions) THEN
  REWRITE_TAC[PROCEDURE_FRAME_PLAN_BINDINGS;ARITH_RULE `0 < 9 /\ 1 < 9`] THEN
  STRIP_TAC THEN STRIP_TAC THEN STRIP_ASSUME_TAC(REWRITE_RULE[drv_child] child) THEN
  ASM_SIMP_TAC[drv_fw;drv_regs;ARITH_RULE `20 < 24 /\ 21 < 24 /\ 22 < 24 /\ 23 < 24`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN PROCEDURE_FRAME_PLAN_WORDS_TAC);;

(* A borrowed span lies outside the driver's private frame even while the
   next step sets up a different child. *)
let PROCEDURE_FRAME_CHILD_WORD = prove
 (`!bw ctl budget cfr st m used t (base:int64) length i.
     drv_child bw ctl budget cfr st m used t /\ 48 <= val cfr /\
     val base + length <= 2 EXP 64 /\ 8 * i + 8 <= length /\
     drv_apart (word_sub cfr (word 48)) 304 base length
     ==> drv_word (tmem t) (word_add base (word(8 * i))) =
         drv_word m (word_add base (word(8 * i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC DRV_WORD_AGREE THEN
  X_GEN_TAC `byte:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE[drv_child] o
    check (fun th -> fst(strip_comb(concl th)) = `drv_child`)) THEN
  MATCH_MP_TAC DRV_IN_NOT_STACK THEN
  MAP_EVERY EXISTS_TAC [`base:int64`;`length:num`] THEN ASM_REWRITE_TAC[drv_in;DRV_ADDR_ASSOC] THEN
  SUBGOAL_THEN `val(word_add base (word(8 * i + byte)):int64) = val base + (8 * i + byte)`
    SUBST1_TAC THENL [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;ASM_ARITH_TAC]);;

let PROCEDURE_FRAME_PLAN_AFTER_APART = prove
 (`!ctl st u (a:int64).
     EL 17 st = word 7 /\ val ctl + 88 <= 2 EXP 64 /\ val a + 8 <= 2 EXP 64 /\
     drv_apart a 8 ctl 88
     ==> drv_word (drv_after ctl st u) a = drv_word (tmem u) a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[drv_after] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC PROCEDURE_WRITE_WORD_APART THEN
  SUBGOAL_THEN `val(word_add ctl (word 56):int64) = val ctl + 56` ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[drv_apart] THEN RULE_ASSUM_TAC(REWRITE_RULE[drv_apart]) THEN ASM_ARITH_TAC);;

let PROCEDURE_FRAME_PLAN_ZERO = prove
 (`!bw ctl budget cfr m used t k u.
     drv_child bw ctl budget cfr procedure_frame_zero_step m used t /\
     tisa_entry_ok zero_words t /\ tisa_run zero_words t = TStop k u
     ==> tisa_fword u 20 = budget /\ tisa_fword u 21 = used /\
         tisa_fword u 18 = (if zinit_supported bw 4 then word 1 else word 2) /\
         (zinit_supported bw 4 ==> zinit_zero bw [4] (tmem u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PROCEDURE_FRAME_PLAN_ZERO_CHILD) THEN
  MP_TAC(SPECL [`t:tisa_state`;`k:num`;`u:tisa_state`] ZINIT_RUN_REGIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(SPECL [`t:tisa_state`;`k:num`;`u:tisa_state`] ZERO_WORDS_RUN) THEN
  ASM_REWRITE_TAC[zero_words_post;zero_words_supported;zero_words_count;zinit_supported] THEN
  CONV_TAC NUM_REDUCE_CONV THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[zinit_zero;MEM] THEN X_GEN_TAC `slot:num` THEN X_GEN_TAC `i:num` THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT2 th) THEN SUBST_ALL_TAC(CONJUNCT1 th)) THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[drv_word;GSYM tisa_read] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN SIMP_TAC[LDIV_LT_EQ;ARITH_EQ] THEN ASM_ARITH_TAC);;

let PROCEDURE_FRAME_PLAN_PAYLOAD_SLOT = prove
 (`EL 17 procedure_frame_zero_step = word 7 /\
   !is_seed. EL 17 (procedure_frame_prefix_step is_seed) = word 7`,
  CONJ_TAC THENL [ALL_TAC;GEN_TAC] THEN PROCEDURE_FRAME_PLAN_WORDS_TAC);;

(* The zeroed words survive the driver's temporary frame and payload write. *)
let PROCEDURE_FRAME_PLAN_TAIL = prove
 (`!is_seed bw ctl budget cfr used u t.
     drv_child bw ctl budget cfr (procedure_frame_prefix_step is_seed)
       (drv_after ctl procedure_frame_zero_step u) used t /\
     zinit_zero bw [4] (tmem u) /\ bw 4 = word_add (bw 2) (word 80) /\
     val(bw 5) = val(bw 3) - 80 /\
     48 <= val cfr /\ val(bw 2) + val(bw 3) < 2 EXP 64 /\
     val ctl + 88 <= 2 EXP 64 /\ drv_apart (bw 2) (val(bw 3)) ctl 88 /\
     drv_apart (word_sub cfr (word 48)) 304 (bw 2) (val(bw 3)) /\
     8 * (10 + val(tisa_fword t 22)) <= val(bw 3)
     ==> !j. j < val(tisa_fword t 22) ==>
          drv_word (tmem t) (word_add (tisa_base t 1) (word(8 * (10 + j)))) = word 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o el 2 o CONJUNCTS o MATCH_MP PROCEDURE_FRAME_PLAN_PREFIX_CHILD) THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
   `procedure_frame_prefix_step is_seed`;`drv_after ctl procedure_frame_zero_step u`;
   `used:int64`;`t:tisa_state`;`(bw:num->int64) 2`;`val((bw:num->int64) 3)`;`10 + (j:num)`]
   PROCEDURE_FRAME_CHILD_WORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`ctl:int64`;`procedure_frame_zero_step`;`u:tisa_state`;
   `word_add ((bw:num->int64) 2) (word(8 * (10 + j))):int64`]
   PROCEDURE_FRAME_PLAN_AFTER_APART) THEN
  SUBGOAL_THEN
   `val(word_add ((bw:num->int64) 2) (word(8 * (10 + j))):int64) = val(bw 2) + 8 * (10 + j)`
    ASSUME_TAC THENL [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PROCEDURE_FRAME_PLAN_PAYLOAD_SLOT;drv_apart] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[drv_apart]) THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`4`;`j:num`]
    (REWRITE_RULE[zinit_zero] (ASSUME `zinit_zero bw [4] (tmem u)`))) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[MEM;DRV_ADDR_ASSOC;ARITH_RULE `80 + 8 * (j:num) = 8 * (10 + j)`] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;REWRITE_TAC[]]);;

let PROCEDURE_FRAME_PLAN_BEHAVIOUR = prove
 (`!is_seed.
    (!t k u. tisa_entry_ok (procedure_frame_prefix is_seed) t /\
             tisa_run (procedure_frame_prefix is_seed) t = TStop k u ==>
             procedure_frame_prefix_post is_seed t k u)
    ==> !bw ctl budget cfr i m used res.
      drv_sem procedure_frame_plan_program bw ctl budget cfr (procedure_frame_plan is_seed) i m used res ==>
      if val(budget:int64) < val(used:int64) then res = (word 3,i,m,used)
      else ?t0 k0 u0.
        drv_child bw ctl budget cfr procedure_frame_zero_step m used t0 /\
        tisa_entry_ok zero_words t0 /\ tisa_run zero_words t0 = TStop k0 u0 /\
        tisa_fword u0 21 = used /\
        (if zinit_supported bw 4 then
           zinit_zero bw [4] (tmem u0) /\
           ?t k u.
             drv_child bw ctl budget cfr (procedure_frame_prefix_step is_seed)
               (drv_after ctl procedure_frame_zero_step u0) used t /\
             tisa_entry_ok (procedure_frame_prefix is_seed) t /\
             tisa_run (procedure_frame_prefix is_seed) t = TStop k u /\
             procedure_frame_prefix_post is_seed t k u /\
             res = (if procedure_frame_prefix_supported t
                    then (word 1,i + 2,drv_after ctl (procedure_frame_prefix_step is_seed) u,used)
                    else (word 2,i + 1,drv_after ctl (procedure_frame_prefix_step is_seed) u,used))
         else res = (word 2,i,drv_after ctl procedure_frame_zero_step u0,used))`,
  GEN_TAC THEN DISCH_THEN(LABEL_TAC "prefix") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[procedure_frame_plan;drv_sem;PROCEDURE_FRAME_PLAN_SELECT] THEN
  ASM_CASES_TAC `val(budget:int64) < val(used:int64)` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:tisa_state` (X_CHOOSE_THEN `k0:num` (X_CHOOSE_THEN `u0:tisa_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "first"))))))) THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`m:int64->byte`;
    `used:int64`;`t0:tisa_state`;`k0:num`;`u0:tisa_state`] PROCEDURE_FRAME_PLAN_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MAP_EVERY EXISTS_TAC [`t0:tisa_state`;`k0:num`;`u0:tisa_state`] THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `zinit_supported bw 4` THENL
   [SUBGOAL_THEN `zinit_zero bw [4] (tmem u0)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC];ALL_TAC] THEN
  REMOVE_THEN "first" MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:tisa_state` (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "second"))))))) THEN
  USE_THEN "prefix" (fun th ->
    ASSUME_TAC(MP (SPECL [`t:tisa_state`;`k:num`;`u:tisa_state`] th)
      (CONJ (ASSUME `tisa_entry_ok (procedure_frame_prefix is_seed) t`)
            (ASSUME `tisa_run (procedure_frame_prefix is_seed) t = TStop k u`)))) THEN
  MAP_EVERY EXISTS_TAC [`t:tisa_state`;`k:num`;`u:tisa_state`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PROCEDURE_FRAME_PLAN_PREFIX_CHILD) THEN
  MP_TAC(REWRITE_RULE[procedure_frame_prefix_post]
    (ASSUME `procedure_frame_prefix_post is_seed t k u`)) THEN
  ASM_CASES_TAC `procedure_frame_prefix_supported t` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REMOVE_THEN "second" MP_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `((i:num) + 1) + 1 = i + 2`] THEN
  CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[]);;

let PROCEDURE_FRAME_PLAN_INITIAL_CONTROLS = prove
 (`!is_seed bw ctl budget cfr used u0 t k u (args:num list).
     drv_child bw ctl budget cfr (procedure_frame_prefix_step is_seed)
       (drv_after ctl procedure_frame_zero_step u0) used t /\
     tisa_entry_ok (procedure_frame_prefix is_seed) t /\
     procedure_frame_prefix_post is_seed t k u /\ procedure_frame_prefix_supported t /\
     zinit_zero bw [4] (tmem u0) /\ bw 4 = word_add (bw 2) (word 80) /\
     val(bw 5) = val(bw 3) - 80 /\ 48 <= val cfr /\
     val(bw 2) + val(bw 3) < 2 EXP 64 /\ val ctl + 88 <= 2 EXP 64 /\
     drv_apart (bw 2) (val(bw 3)) ctl 88 /\
     drv_apart (word_sub cfr (word 48)) 304 (bw 2) (val(bw 3)) /\
     (!j. j < 7 ==> EL j args = val(procedure_frame_argument is_seed t j))
     ==> procedure_work_controls (drv_after ctl (procedure_frame_prefix_step is_seed) u)
           (word_add (bw 2) (word 80)) (val(tisa_fword t 22)) (procedure_frame args)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM((fun facts -> ASSUME_TAC(el 2 facts) THEN ASSUME_TAC(el 3 facts)) o
    CONJUNCTS o MATCH_MP PROCEDURE_FRAME_PLAN_PREFIX_CHILD) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[procedure_frame_prefix_supported;ASSUME `tisa_len t 1 = bw 3`]
    (ASSUME `procedure_frame_prefix_supported t`)) THEN
  MP_TAC(SPECL [`is_seed:bool`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `used:int64`;`u0:tisa_state`;`t:tisa_state`] PROCEDURE_FRAME_PLAN_TAIL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`is_seed:bool`;`t:tisa_state`;`k:num`;`u:tisa_state`;`args:num list`;
    `val(tisa_fword t 22)`] PROCEDURE_FRAME_PREFIX_CONTROLS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[procedure_work_controls;procedure_control_word;DRV_ADDR_ASSOC;
              ARITH_RULE `80 + 8 * (j:num) = 8 * (10 + j)`] THEN
  DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`ctl:int64`;`procedure_frame_prefix_step is_seed`;`u:tisa_state`;
   `word_add ((bw:num->int64) 2) (word(8 * (10 + j))):int64`] PROCEDURE_FRAME_PLAN_AFTER_APART) THEN
  SUBGOAL_THEN
   `val(word_add ((bw:num->int64) 2) (word(8 * (10 + j))):int64) = val(bw 2) + 8 * (10 + j)`
    ASSUME_TAC THENL [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PROCEDURE_FRAME_PLAN_PAYLOAD_SLOT;drv_apart] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[drv_apart]) THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;
