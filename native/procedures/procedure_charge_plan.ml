(* Reserve a work frame and charge its activation before the seed plan. *)
needs "native/procedures/procedure_frame_push.ml";;
needs "native/procedures/procedure_enter_link.ml";;
needs "native/driver/driver_seq.ml";;

(* This private control bank supplies depth and capacity in words 5 and 6.
   The returned depth or diagnostic goes to its result word 7. *)
let procedure_charge_step = new_definition
 `procedure_charge_step =
    [word 3;word 6;word 6;word 6;word 6;word 6;word 6;word 6;word 6;word 6;
     word 5;word 6;word 0;word 0;word 0;word 0;word 0;word 7]:int64 list`;;

let procedure_charged_seed_plan = new_definition
 `procedure_charged_seed_plan = CONS procedure_charge_step (procedure_frame_plan T)`;;

let procedure_charged_seed_program = new_definition
 `procedure_charged_seed_program j =
    if j = 3 then procedure_enter else procedure_frame_plan_program j`;;

let PROCEDURE_CHARGE_STEP_FIELDS = prove
 (`val(EL 0 procedure_charge_step) = 3 /\
    EL 10 procedure_charge_step = word 5 /\ EL 11 procedure_charge_step = word 6 /\
    EL 17 procedure_charge_step = word 7`,
  REWRITE_TAC[procedure_charge_step] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[]);;

let PROCEDURE_CHARGE_CHILD_INPUTS = prove
 (`!bw ctl budget cfr m used t.
    drv_child bw ctl budget cfr procedure_charge_step m used t ==>
    tisa_fword t 20 = budget /\ tisa_fword t 21 = used /\
    tisa_fword t 22 = drv_cw ctl m (word 5) /\
    tisa_fword t 23 = drv_cw ctl m (word 6)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[drv_child]) THEN
  ASM_SIMP_TAC[drv_fw;ARITH_RULE `20 < 24 /\ 21 < 24 /\ 22 < 24 /\ 23 < 24`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[PROCEDURE_CHARGE_STEP_FIELDS]);;

let PROCEDURE_CHARGE_LEAF = prove
 (`!bw ctl budget cfr m used t k u.
    drv_child bw ctl budget cfr procedure_charge_step m used t /\
    tisa_entry_ok procedure_enter t /\ tisa_run procedure_enter t = TStop k u
    ==> let result = procedure_activation (val budget) (val(drv_cw ctl m (word 6)))
              (val(drv_cw ctl m (word 5))) (val used) in
        tisa_fword u 18 = word(FST result) /\
        val(tisa_fword u 21) = SND(SND result) /\
        tisa_fword u 19 = word(if FST result = 1 then FST(SND result)
                            else if FST result = 4 then 4 else 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o MATCH_MP PROCEDURE_CHARGE_CHILD_INPUTS) THEN
  let run = CONJ (ASSUME `tisa_entry_ok procedure_enter t`)
                 (ASSUME `tisa_run procedure_enter t = TStop k u`) in
  MP_TAC(MATCH_MP PROCEDURE_ENTER_ACTIVATION run) THEN
  ASSUME_TAC(MATCH_MP PROCEDURE_ENTER_RUN run) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(REWRITE_RULE[procedure_enter_post](ASSUME `procedure_enter_post t k u`)) THEN
  REWRITE_TAC[FST;SND] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH_EQ;WORD_VAL]) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_EQ;WORD_VAL]);;

let PROCEDURE_CHARGE_RUN = prove
 (`!bw ctl budget cfr i m used res.
    drv_sem (\j. procedure_enter) bw ctl budget cfr [procedure_charge_step] i m used res
    ==> let result = procedure_activation (val budget) (val(drv_cw ctl m (word 6)))
               (val(drv_cw ctl m (word 5))) (val used) in
        FST res = word(FST result) /\ val(SND(SND(SND res))) = SND(SND result) /\
        FST(SND res) = i + (if FST res = word 1 then 1 else 0) /\
        (if val budget < val used then FST(SND(SND res)) = m
         else drv_cw ctl (FST(SND(SND res))) (word 7) =
              word(if FST result = 1 then FST(SND result)
                   else if FST result = 4 then 4 else 0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;drv_sem] THEN
  ASM_CASES_TAC `val(budget:int64) < val(used:int64)` THENL
   [ASM_REWRITE_TAC[procedure_activation] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FST;SND] THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[ADD_CLAUSES];
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:tisa_state` (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`; `m:int64->byte`;
    `used:int64`;`t:tisa_state`;`k:num`;`u:tisa_state`] PROCEDURE_CHARGE_LEAF) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(fun code ->
    let code = check (fun th -> is_eq(concl th) && lhs(concl th) = `tisa_fword u 18`) code in
  FIRST_X_ASSUM(fun outcome ->
    let outcome = check (is_cond o concl) outcome in
    let finish branch = SUBST1_TAC(REWRITE_RULE[branch] outcome) THEN
      ASSUME_TAC(REWRITE_RULE[code] branch) in
    DISJ_CASES_THEN finish (SPEC `tisa_fword u 18 = word 1` EXCLUDED_MIDDLE))) THEN
  REWRITE_TAC[FST;SND;ADD_CLAUSES] THEN
  (SUBGOAL_THEN `drv_cw ctl (drv_after ctl procedure_charge_step u) (word 7) = tisa_fword u 19`
    SUBST1_TAC THENL
   [REWRITE_TAC[drv_after;drv_cw;PROCEDURE_CHARGE_STEP_FIELDS;DRV_WORD_WRITE_SAME];
    ASM_REWRITE_TAC[ADD_CLAUSES]]));;

(* A table extension affects a plan only at its selected entries. *)
let DRV_SEM_AGREE_ON_PLAN = prove
 (`!p q bw ctl budget cfr steps.
    (!st. MEM st steps ==> p(val(EL 0 st)) = q(val(EL 0 st))) ==>
    !i m used res. drv_sem p bw ctl budget cfr steps i m used res <=>
                    drv_sem q bw ctl budget cfr steps i m used res`,
  REPLICATE_TAC 6 GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[drv_sem;MEM;TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;
    FORALL_AND_THM;FORALL_UNWIND_THM2] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN ASM_SIMP_TAC[]);;

let PROCEDURE_CHARGED_SEED_SPLIT = prove
 (`!bw ctl budget cfr i m used res.
    drv_sem procedure_charged_seed_program bw ctl budget cfr procedure_charged_seed_plan i m used res <=>
    ?charge. drv_sem (\j. procedure_enter) bw ctl budget cfr [procedure_charge_step] i m used charge /\
      (if FST charge = word 1
       then drv_sem procedure_frame_plan_program bw ctl budget cfr (procedure_frame_plan T) (i + 1)
              (FST(SND(SND charge))) (SND(SND(SND charge))) res
       else res = charge)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[procedure_charged_seed_plan;
    GSYM(REWRITE_CONV[APPEND] `APPEND [procedure_charge_step] (procedure_frame_plan T)`);
    DRV_SEM_APPEND;LENGTH;ARITH_RULE `SUC 0 = 1`] THEN
  SUBGOAL_THEN
   `(!i m used res. drv_sem procedure_charged_seed_program bw ctl budget cfr [procedure_charge_step] i m used res <=>
                    drv_sem (\j. procedure_enter) bw ctl budget cfr [procedure_charge_step] i m used res) /\
    (!i m used res. drv_sem procedure_charged_seed_program bw ctl budget cfr (procedure_frame_plan T) i m used res <=>
                    drv_sem procedure_frame_plan_program bw ctl budget cfr (procedure_frame_plan T) i m used res)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC DRV_SEM_AGREE_ON_PLAN THEN
    REWRITE_TAC[MEM;procedure_frame_plan;TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;
      FORALL_AND_THM;FORALL_UNWIND_THM2;PROCEDURE_CHARGE_STEP_FIELDS;procedure_charged_seed_program;ARITH_EQ] THEN
    PROCEDURE_FRAME_PLAN_WORDS_TAC;
    ASM_REWRITE_TAC[]]);;

let PROCEDURE_CHARGE_KEEPS = prove
 (`!bw ctl budget cfr i m used res.
    drv_sem (\j. procedure_enter) bw ctl budget cfr [procedure_charge_step] i m used res /\
    val ctl + 88 <= 2 EXP 64
    ==> !a. ~drv_stack cfr a /\ ~drv_in a (procedure_control_word ctl 7) 8
      ==> FST(SND(SND res)) a = m a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`\j:num. procedure_enter`;`bw:num->int64`;`ctl:int64`;`11`;`budget:int64`;`cfr:int64`;
    `[procedure_charge_step]`;`i:num`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`]
    DRV_SEM_KEEPS) THEN
  REWRITE_TAC[MEM;FORALL_UNWIND_THM2;PROCEDURE_ENTER_LEAF_WF;PROCEDURE_CHARGE_STEP_FIELDS;
    PROCEDURE_ENTER_DECLS;tisa_rw;LENGTH;LT;ARITH_EQ;procedure_control_word] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[]);;

let PROCEDURE_CHARGE_READ_KEPT = prove
 (`!bw ctl budget cfr i m used res base n.
    drv_sem (\j. procedure_enter) bw ctl budget cfr [procedure_charge_step] i m used res /\
    48 <= val cfr /\ val ctl + 88 <= 2 EXP 64 /\ val base + 8 * n <= 2 EXP 64 /\
    drv_apart (word_sub cfr (word 48)) 304 base (8 * n) /\
    drv_apart base (8 * n) (procedure_control_word ctl 7) 8
    ==> procedure_activation_read (FST(SND(SND res))) base n = procedure_activation_read m base n`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC PROCEDURE_ACTIVATION_READ_AGREE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`i:num`;
    `m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`] PROCEDURE_CHARGE_KEEPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `a:int64`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DRV_IN_NOT_STACK THEN MAP_EVERY EXISTS_TAC [`base:int64`;`8 * n`] THEN ASM_REWRITE_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[drv_in;drv_apart]) THEN REWRITE_TAC[drv_in] THEN ASM_ARITH_TAC];
    REWRITE_TAC[]]);;

let PROCEDURE_CHARGE_CONTROL_KEPT = prove
 (`!bw ctl budget cfr i m used res j.
    drv_sem (\j. procedure_enter) bw ctl budget cfr [procedure_charge_step] i m used res /\
    48 <= val cfr /\ val ctl + 88 <= 2 EXP 64 /\
    drv_apart (word_sub cfr (word 48)) 304 ctl 88 /\ j < 11 /\ ~(j = 7)
    ==> drv_cw ctl (FST(SND(SND res))) (word j) = drv_cw ctl m (word j)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[drv_cw] THEN SUBGOAL_THEN `val(word j:int64) = j` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM procedure_control_word] THEN
  SUBGOAL_THEN `val(procedure_control_word ctl j) = val ctl + 8 * j /\
                val(procedure_control_word ctl 7) = val ctl + 56` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[procedure_control_word;ARITH_RULE `8 * 7 = 56`] THEN
    CONJ_TAC THEN MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`i:num`;
    `m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`;
    `procedure_control_word ctl j`;`1`] PROCEDURE_CHARGE_READ_KEPT) THEN
  ASM_REWRITE_TAC[ARITH_RULE `8 * 1 = 8`] THEN ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[drv_apart]) THEN ASM_REWRITE_TAC[drv_apart] THEN ASM_ARITH_TAC;
    REWRITE_TAC[procedure_activation_read;procedure_control_word;MULT_CLAUSES;WORD_ADD_0] THEN
    CONV_TAC(DEPTH_CONV LIST_OF_SEQ_CONV) THEN
    REWRITE_TAC[CONS_11;MULT_CLAUSES;WORD_ADD_0] THEN
    DISCH_THEN(MP_TAC o AP_TERM `word:num->int64`) THEN REWRITE_TAC[WORD_VAL]]);;

let PROCEDURE_ACTIVATION_STATUS_ONE = prove
 (`!b cap depth used.
    (word(FST(procedure_activation b cap depth used)):int64 = word 1)
     <=> FST(procedure_activation b cap depth used) = 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_activation] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[FST;ARITH_EQ]) THEN
  CONV_TAC WORD_REDUCE_CONV);;

let PROCEDURE_ACTIVATION_READY = prove
 (`!b cap depth used. FST(procedure_activation b cap depth used) = 1 ==>
    depth < cap /\ used < b /\ FST(SND(procedure_activation b cap depth used)) = SUC depth /\
    SND(SND(procedure_activation b cap depth used)) = SUC used`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_activation] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[FST;SND;ARITH_EQ;ADD1]) THEN ASM_ARITH_TAC);;

let PROCEDURE_CHARGED_SEED_RUN = prove
 (`(!t k u. tisa_entry_ok (procedure_frame_prefix T) t /\
      tisa_run (procedure_frame_prefix T) t = TStop k u ==>
      procedure_frame_prefix_post T t k u)
    ==> !bw ctl budget cfr i m used res.
      let act = procedure_activation (val budget) (val(drv_cw ctl m (word 6)))
                 (val(drv_cw ctl m (word 5))) (val used) in
      let nctl = val(drv_cw ctl m (word 8)) in
      drv_sem procedure_charged_seed_program bw ctl budget cfr procedure_charged_seed_plan i m used res /\
      (FST act = 1 ==> procedure_frame_seed_ranges bw ctl cfr /\
        val(bw 3) = procedure_activation_stride nctl /\ 15 <= nctl /\ nctl <= native_abi_ProcedureFrameLoopCap)
      ==> FST res = word(FST act) /\ val(SND(SND(SND res))) = SND(SND act) /\
          FST(SND res) = i + (if FST act = 1 then 3 else 0)`,
  DISCH_THEN(LABEL_TAC "prefix") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `act = procedure_activation (val(budget:int64)) (val(drv_cw ctl m (word 6)))
               (val(drv_cw ctl m (word 5))) (val(used:int64))` THEN
  ABBREV_TAC `nctl = val(drv_cw ctl m (word 8))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o REWRITE_RULE[PROCEDURE_CHARGED_SEED_SPLIT]) (LABEL_TAC "place")) THEN
  DISCH_THEN(X_CHOOSE_THEN `charge:int64#num#(int64->byte)#int64`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "next"))) THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`i:num`;
    `m:int64->byte`;`used:int64`;`charge:int64#num#(int64->byte)#int64`] PROCEDURE_CHARGE_RUN) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(FST(charge:int64#num#(int64->byte)#int64) = word 1) <=> FST(act:num#num#num) = 1`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "act" THEN REWRITE_TAC[PROCEDURE_ACTIVATION_STATUS_ONE];ALL_TAC] THEN
  ASM_CASES_TAC `FST(act:num#num#num) = 1` THENL
   [ALL_TAC;
    REMOVE_THEN "next" MP_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES]] THEN
  USE_THEN "place" (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o
    C MATCH_MP (ASSUME `FST(act:num#num#num) = 1`)) THEN
  REMOVE_THEN "next" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `SND(SND(act:num#num#num)) <= val(budget:int64)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`val(budget:int64)`;`val(drv_cw ctl m (word 6))`;
      `val(drv_cw ctl m (word 5))`;`val(used:int64)`] PROCEDURE_ACTIVATION_READY) THEN
    ASM_REWRITE_TAC[ADD1] THEN ARITH_TAC;
    ALL_TAC] THEN
  let ranges = REWRITE_RULE[procedure_frame_seed_ranges]
    (ASSUME `procedure_frame_seed_ranges bw ctl cfr`) in
  let plan_ranges = CONJUNCT1 ranges in
  ASSUME_TAC(CONJUNCT1(CONJUNCT2 ranges)) THEN
  let layout = CONJUNCTS(REWRITE_RULE[procedure_frame_plan_ranges] plan_ranges) in
  ASSUME_TAC(el 2 layout) THEN ASSUME_TAC(el 4 layout) THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`i:num`;
    `m:int64->byte`;`used:int64`;`charge:int64#num#(int64->byte)#int64`;`8`] PROCEDURE_CHARGE_CONTROL_KEPT) THEN
  ASM_REWRITE_TAC[ARITH_RULE `8 < 11 /\ ~(8 = 7)`] THEN DISCH_TAC THEN
  USE_THEN "prefix" (fun th -> MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `i + 1`;`FST(SND(SND(charge:int64#num#(int64->byte)#int64)))`;
    `SND(SND(SND(charge:int64#num#(int64->byte)#int64)))`;
    `res:int64#num#(int64->byte)#int64`] (MP PROCEDURE_FRAME_SEED_ENABLED th))) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;ARITH_RULE `(i + 1) + 2 = i + 3`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[]);;

let PROCEDURE_CHARGE_SEED_INPUTS_KEPT = prove
 (`!bw ctl budget cfr i m used charge.
    drv_sem (\j. procedure_enter) bw ctl budget cfr [procedure_charge_step] i m used charge /\
    procedure_frame_seed_ranges bw ctl cfr
    ==> (!j. 8 <= j /\ j < 11 ==>
          drv_cw ctl (FST(SND(SND charge))) (word j) = drv_cw ctl m (word j)) /\
        procedure_activation_read (FST(SND(SND charge))) (bw 0) 7 =
        procedure_activation_read m (bw 0) 7`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_frame_seed_ranges;procedure_frame_plan_ranges] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`i:num`;
      `m:int64->byte`;`used:int64`;`charge:int64#num#(int64->byte)#int64`;`j:num`]
       PROCEDURE_CHARGE_CONTROL_KEPT) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`i:num`;
      `m:int64->byte`;`used:int64`;`charge:int64#num#(int64->byte)#int64`;`bw 0:int64`;`7`]
       PROCEDURE_CHARGE_READ_KEPT) THEN ASM_REWRITE_TAC[ARITH_RULE `8 * 7 = 56`]]);;

let PROCEDURE_CHARGE_STACK_KEPT = prove
 (`!bw ctl budget cfr i m used charge work extent nctl program depth.
    let stride = procedure_activation_stride nctl in
    drv_sem (\j. procedure_enter) bw ctl budget cfr [procedure_charge_step] i m used charge /\
    48 <= val cfr /\ val ctl + 88 <= 2 EXP 64 /\ val work + extent < 2 EXP 64 /\
    depth <= procedure_capacity extent stride /\
    drv_apart (word_sub cfr (word 48)) 304 work extent /\ drv_apart work extent ctl 88
    ==> procedure_work_stack_read (FST(SND(SND charge))) work nctl program depth =
        procedure_work_stack_read m work nctl program depth`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[procedure_work_stack_read] THEN AP_TERM_TAC THEN
  REWRITE_TAC[LIST_EQ;LENGTH_LIST_OF_SEQ] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ;procedure_work_decode_at] THEN AP_TERM_TAC THEN
  ABBREV_TAC `stride = procedure_activation_stride nctl` THEN
  ABBREV_TAC `base = procedure_frame_base work stride k` THEN
  SUBGOAL_THEN `0 < stride /\ procedure_capacity extent stride * stride <= extent`
    STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "stride" THEN SIMP_TAC[PROCEDURE_WORK_CAPACITY_FITS;PROCEDURE_ACTIVATION_STRIDE];ALL_TAC] THEN
  MP_TAC(SPECL [`work:int64`;`extent:num`;`stride:num`;`procedure_capacity extent stride`;`k:num`]
    PROCEDURE_FRAME_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`i:num`; `m:int64->byte`;
    `used:int64`;`charge:int64#num#(int64->byte)#int64`;`base:int64`;
    `native_abi_ProcedureActivationHeaderWords + nctl`] PROCEDURE_CHARGE_READ_KEPT) THEN
  ASM_REWRITE_TAC[NATIVE_ABI_ProcedureActivationHeaderWords;
    GSYM(CONJUNCT1(SPEC_ALL PROCEDURE_ACTIVATION_STRIDE))] THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `val(procedure_control_word ctl 7) = val ctl + 56` ASSUME_TAC THENL
     [REWRITE_TAC[procedure_control_word;ARITH_RULE `8 * 7 = 56`] THEN
      MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;
      RULE_ASSUM_TAC(REWRITE_RULE[drv_apart]) THEN ASM_REWRITE_TAC[drv_apart] THEN ASM_ARITH_TAC];
    REWRITE_TAC[NATIVE_ABI_ProcedureActivationHeaderWords]]);;

let DRV_FINAL_SHIFT_ONE = prove
 (`!d plan res seed. FST(SND res) = FST(SND seed) + 1 /\ SND(SND seed) = SND(SND res)
    ==> drv_final d plan res = drv_final d (word_add plan (word 144)) seed`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[drv_final;DRV_ADDR_ASSOC;
    ARITH_RULE `144 * (j + 1) = 144 + 144 * j`]);;

let PROCEDURE_SEED_FROM_ONE = prove
 (`!bw ctl budget cfr m used res.
    drv_sem procedure_frame_plan_program bw ctl budget cfr (procedure_frame_plan T) 1 m used res /\
    FST res = word 1
    ==> ?seed. drv_sem procedure_frame_plan_program bw ctl budget cfr (procedure_frame_plan T) 0 m used seed /\
        FST seed = FST res /\ FST(SND res) = FST(SND seed) + 1 /\ SND(SND seed) = SND(SND res)`,
  let shift = prove
   (`!bw ctl budget cfr m used k j memory receipt.
      drv_sem procedure_frame_plan_program bw ctl budget cfr (procedure_frame_plan T)
        1 m used (k,j + 1,memory,receipt) <=>
      drv_sem procedure_frame_plan_program bw ctl budget cfr (procedure_frame_plan T)
        0 m used (k,j,memory,receipt)`,
    REWRITE_TAC[procedure_frame_plan;drv_sem;PAIR_EQ;
      ARITH_RULE `1 + 1 = 2 /\ 2 + 1 = 3 /\ 0 + 1 = 1 /\
        (j + 1 = 1 <=> j = 0) /\ (j + 1 = 2 <=> j = 1) /\ (j + 1 = 3 <=> j = 2)`]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun run ->
    CONJUNCTS_THEN ASSUME_TAC run THEN
    ASSUME_TAC(REWRITE_RULE[procedure_frame_plan;LENGTH;ARITH_RULE `1 + SUC(SUC 0) = 3`]
      (MATCH_MP DRV_SEM_FIRED_INDEX run))) THEN
  EXISTS_TAC `(FST(res:int64#num#(int64->byte)#int64),2,SND(SND res))` THEN
  ASM_REWRITE_TAC[FST;SND;ARITH_RULE `2 + 1 = 3`] THEN
  SUBGOAL_THEN `(word 1,3,SND(SND res)):int64#num#(int64->byte)#int64 = res` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(ASSUME `FST(res:int64#num#(int64->byte)#int64) = word 1`);
       GSYM(ASSUME `FST(SND(res:int64#num#(int64->byte)#int64)) = 3`)] THEN
    REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`m:int64->byte`;`used:int64`;
    `FST(res:int64#num#(int64->byte)#int64)`;`2`;`FST(SND(SND(res:int64#num#(int64->byte)#int64)))`;
    `SND(SND(SND(res:int64#num#(int64->byte)#int64)))`] shift) THEN
  ASM_REWRITE_TAC[PAIR;ARITH_RULE `2 + 1 = 3`]);;

let PROCEDURE_CHARGED_SEED_INSTALL = prove
 (`(!t k u. tisa_entry_ok (procedure_frame_prefix T) t /\
      tisa_run (procedure_frame_prefix T) t = TStop k u ==>
      procedure_frame_prefix_post T t k u) /\ tisa_leaf_wf (procedure_frame_prefix T)
    ==> !work extent bw ctl budget cfr m used res d plan m' program.
      let depth = val(drv_cw ctl m (word 5)) in
      let nctl = val(drv_cw ctl m (word 8)) in
      let pid = val(drv_cw ctl m (word 9)) in
      let clause = val(drv_cw ctl m (word 10)) in
      let args = procedure_activation_read m (bw 0) 7 in
      drv_sem procedure_charged_seed_program bw ctl budget cfr procedure_charged_seed_plan 0 m used res /\
      FST res = word 1 /\ procedure_frame_stack_ranges work extent depth nctl bw ctl cfr d /\
      val d + 64 <= 2 EXP 64 /\ (!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a)
      ==> FST(SND res) = 3 /\ val(SND(SND(SND res))) = val used + 1 /\
          procedure_work_stack_read m' work nctl program depth =
            procedure_work_stack_read m work nctl program depth /\
          procedure_work_stack_read m' work nctl program (SUC depth) =
            CONS (procedure_cursor_frame program pid clause 0 (procedure_frame args) args)
                 (procedure_work_stack_read m work nctl program depth)`,
  DISCH_THEN(LABEL_TAC "prefix") THEN REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `depth = val(drv_cw ctl m (word 5))` THEN
  ABBREV_TAC `nctl = val(drv_cw ctl m (word 8))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o REWRITE_RULE[PROCEDURE_CHARGED_SEED_SPLIT])
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `charge:int64#num#(int64->byte)#int64`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "next"))) THEN
  ASM_CASES_TAC `FST(charge:int64#num#(int64->byte)#int64) = word 1` THENL
   [REMOVE_THEN "next" (ASSUME_TAC o REWRITE_RULE[ASSUME `FST(charge:int64#num#(int64->byte)#int64) = word 1`]);
    REMOVE_THEN "next" (fun next ->
      let refused = ASSUME `~(FST(charge:int64#num#(int64->byte)#int64) = word 1)` in
      CONTR_TAC(REWRITE_RULE[REWRITE_RULE[refused] next;refused]
        (ASSUME `FST(res:int64#num#(int64->byte)#int64) = word 1`)))] THEN
  ABBREV_TAC `charged_mem = FST(SND(SND(charge:int64#num#(int64->byte)#int64)))` THEN
  ABBREV_TAC `charged_used = SND(SND(SND(charge:int64#num#(int64->byte)#int64)))` THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`0`;
    `m:int64->byte`;`used:int64`;`charge:int64#num#(int64->byte)#int64`] PROCEDURE_CHARGE_RUN) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  GEN_REWRITE_TAC LAND_CONV[EQ_SYM_EQ] THEN REWRITE_TAC[PROCEDURE_ACTIVATION_STATUS_ONE] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o MATCH_MP PROCEDURE_ACTIVATION_READY) THEN
  let suffix = ASSUME `drv_sem procedure_frame_plan_program bw ctl budget cfr
      (procedure_frame_plan T) 1 charged_mem charged_used res` in
  MP_TAC(MATCH_MP PROCEDURE_SEED_FROM_ONE (CONJ suffix
    (ASSUME `FST(res:int64#num#(int64->byte)#int64) = word 1`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `seed:int64#num#(int64->byte)#int64`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  FIRST_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o
    REWRITE_RULE[procedure_frame_stack_ranges;LET_DEF;LET_END_DEF] o
    check (fun th -> fst(strip_comb(concl th)) = `procedure_frame_stack_ranges`)) THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`0`;
    `m:int64->byte`;`used:int64`;`charge:int64#num#(int64->byte)#int64`] PROCEDURE_CHARGE_SEED_INPUTS_KEPT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `val(drv_cw ctl charged_mem (word 8)) = nctl` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `8 <= 8 /\ 8 < 11`];ALL_TAC] THEN
  SUBGOAL_THEN `drv_final d (word_add plan (word 144)) seed = drv_final d plan res` ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC DRV_FINAL_SHIFT_ONE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  let pair = ASSUME `SND(SND(seed:int64#num#(int64->byte)#int64)) =
                     SND(SND(res:int64#num#(int64->byte)#int64))` in
  ASSUME_TAC(AP_TERM `SND:(int64->byte)#int64->int64` pair) THEN
  let frame = REWRITE_RULE[procedure_frame_seed_ranges;procedure_frame_plan_ranges]
    (ASSUME `procedure_frame_seed_ranges bw ctl cfr`) in
  ASSUME_TAC(el 2(CONJUNCTS frame)) THEN ASSUME_TAC(el 4(CONJUNCTS frame)) THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`0`; `m:int64->byte`;
    `used:int64`;`charge:int64#num#(int64->byte)#int64`;`work:int64`;`extent:num`;`nctl:num`;
    `program:(((int64 list)list)list)list`;`depth:num`] PROCEDURE_CHARGE_STACK_KEPT) THEN
  ASM_SIMP_TAC[LET_DEF;LET_END_DEF;LT_IMP_LE] THEN DISCH_TAC THEN
  USE_THEN "prefix" (fun th -> MP_TAC(SPECL [`work:int64`;`extent:num`;`depth:num`;`bw:num->int64`;
    `ctl:int64`;`budget:int64`;`cfr:int64`;`charged_mem:int64->byte`;`charged_used:int64`;
    `seed:int64#num#(int64->byte)#int64`;`d:int64`;`word_add plan (word 144):int64`;
    `m':int64->byte`;`program:(((int64 list)list)list)list`] (MP PROCEDURE_FRAME_SEED_STACK th))) THEN
  ASM_SIMP_TAC[LET_DEF;LET_END_DEF;ARITH_RULE `8 <= 9 /\ 9 < 11 /\ 8 <= 10 /\ 10 < 11`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[ADD1] THEN ASM_ARITH_TAC);;

let PROCEDURE_CHARGED_SEED_BLOCKED = prove
 (`!bw ctl budget cfr i m used res.
    drv_sem procedure_charged_seed_program bw ctl budget cfr procedure_charged_seed_plan i m used res /\
    ~(FST(procedure_activation (val budget) (val(drv_cw ctl m (word 6)))
      (val(drv_cw ctl m (word 5))) (val used)) = 1)
    ==> drv_sem (\j. procedure_enter) bw ctl budget cfr [procedure_charge_step] i m used res`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PROCEDURE_CHARGED_SEED_SPLIT] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `charge:int64#num#(int64->byte)#int64` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "next")))
    ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[LET_DEF;LET_END_DEF] o MATCH_MP PROCEDURE_CHARGE_RUN) THEN
  REMOVE_THEN "next" MP_TAC THEN ASM_REWRITE_TAC[PROCEDURE_ACTIVATION_STATUS_ONE] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

let PROCEDURE_CHARGED_SEED_OBSERVED = prove
 (`(!t k u. tisa_entry_ok (procedure_frame_prefix T) t /\
      tisa_run (procedure_frame_prefix T) t = TStop k u ==>
      procedure_frame_prefix_post T t k u) /\ tisa_leaf_wf (procedure_frame_prefix T)
    ==> !work extent bw ctl budget cfr m used res d plan m' program.
      let depth = val(drv_cw ctl m (word 5)) in
      let nctl = val(drv_cw ctl m (word 8)) in
      let cap = procedure_capacity extent (procedure_activation_stride nctl) in
      let act = procedure_activation (val budget) cap depth (val used) in
      let pid = val(drv_cw ctl m (word 9)) in
      let clause = val(drv_cw ctl m (word 10)) in
      let args = procedure_activation_read m (bw 0) 7 in
      drv_sem procedure_charged_seed_program bw ctl budget cfr procedure_charged_seed_plan 0 m used res /\
      val(drv_cw ctl m (word 6)) = cap /\
      48 <= val cfr /\ val ctl + 88 <= 2 EXP 64 /\ val d + 64 <= 2 EXP 64 /\
      drv_apart (word_sub cfr (word 48)) 304 work extent /\
      drv_apart work extent ctl 88 /\ drv_apart work extent d 64 /\
      (!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a) /\
      (FST act = 1 ==> procedure_frame_stack_ranges work extent depth nctl bw ctl cfr d /\
        15 <= nctl /\ nctl <= native_abi_ProcedureFrameLoopCap)
      ==> FST res = word(FST act) /\ val(SND(SND(SND res))) = SND(SND act) /\
          FST(SND res) = (if FST act = 1 then 3 else 0) /\
          if FST act = 1 then
            procedure_work_stack_read m' work nctl program (SUC depth) =
              CONS (procedure_cursor_frame program pid clause 0 (procedure_frame args) args)
                   (procedure_work_stack_read m work nctl program depth)
          else !a. drv_in a work extent ==> m' a = m a`,
  DISCH_THEN(LABEL_TAC "prefix") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `depth = val(drv_cw ctl m (word 5))` THEN
  ABBREV_TAC `nctl = val(drv_cw ctl m (word 8))` THEN
  ABBREV_TAC `cap = procedure_capacity extent (procedure_activation_stride nctl)` THEN
  ABBREV_TAC `act = procedure_activation (val(budget:int64)) cap depth (val(used:int64))` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `FST(act:num#num#num) = 1 ==> procedure_frame_seed_ranges bw ctl cfr /\
    val(bw 3) = procedure_activation_stride nctl /\ 15 <= nctl /\ nctl <= native_abi_ProcedureFrameLoopCap`
    ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o C MATCH_MP (ASSUME `FST(act:num#num#num) = 1`) o
      check (fun th -> is_imp(concl th) &&
        can (find_term ((=) `procedure_frame_stack_ranges`)) (rand(concl th)))) THEN
    FIRST_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o
      REWRITE_RULE[procedure_frame_stack_ranges;LET_DEF;LET_END_DEF] o
      check (fun th -> fst(strip_comb(concl th)) = `procedure_frame_stack_ranges`)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "prefix" (fun th -> MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `0`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`]
      (MP PROCEDURE_CHARGED_SEED_RUN (CONJUNCT1 th)))) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;ADD_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `FST(act:num#num#num) = 1` THENL
   [FIRST_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o C MATCH_MP (ASSUME `FST(act:num#num#num) = 1`) o
      check (fun th -> is_imp(concl th) &&
        can (find_term ((=) `procedure_frame_stack_ranges`)) (rand(concl th)))) THEN
    USE_THEN "prefix" (fun th -> MP_TAC(SPECL [`work:int64`;`extent:num`;`bw:num->int64`;
      `ctl:int64`;`budget:int64`;`cfr:int64`;`m:int64->byte`;`used:int64`;
      `res:int64#num#(int64->byte)#int64`;`d:int64`;`plan:int64`;`m':int64->byte`;
      `program:(((int64 list)list)list)list`] (MP PROCEDURE_CHARGED_SEED_INSTALL th))) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`0`;
      `m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`] PROCEDURE_CHARGED_SEED_BLOCKED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~drv_stack cfr a` ASSUME_TAC THENL
     [MATCH_MP_TAC DRV_IN_NOT_STACK THEN MAP_EVERY EXISTS_TAC [`work:int64`;`extent:num`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~drv_in a d 64 /\ ~drv_in a (procedure_control_word ctl 7) 8` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `val(procedure_control_word ctl 7) = val ctl + 56` ASSUME_TAC THENL
       [REWRITE_TAC[procedure_control_word;ARITH_RULE `8 * 7 = 56`] THEN
        MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;
        RULE_ASSUM_TAC(REWRITE_RULE[drv_in;drv_apart]) THEN ASM_REWRITE_TAC[drv_in] THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `drv_final d plan res a` THEN CONJ_TAC THENL [ASM_SIMP_TAC[];ALL_TAC] THEN
    ASM_SIMP_TAC[ZINIT_FINAL_BYTE] THEN
    MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`0`;
      `m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`] PROCEDURE_CHARGE_KEEPS) THEN
    ASM_SIMP_TAC[]]);;
