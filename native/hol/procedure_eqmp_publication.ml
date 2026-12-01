(* EQ_MP publishes its theorem after all guards and recursive work. *)
needs "native/hol/procedure_record_plans.ml";;
needs "native/procedures/procedure_plan_sequence.ml";;

let PROCEDURE_EQMP_PUBLICATION_LAST = prove
 (`rc_plan_eqmp = APPEND (BUTLAST rc_plan_eqmp) [LAST rc_plan_eqmp] /\
    ALL (rc_step_in (\r. r = 1) (F,T,F)) (BUTLAST rc_plan_eqmp) /\
    val(EL 0 (LAST rc_plan_eqmp)) = 6 /\ val(EL 1 (LAST rc_plan_eqmp)) = 18 /\
    val(EL 12 (LAST rc_plan_eqmp)) = 2`,
  REWRITE_TAC[rc_plan_eqmp;BUTLAST;LAST;APPEND;NOT_CONS_NIL] THEN
  CONV_TAC RC_STEPS_CONV);;

let PROCEDURE_APPEND_REFUSAL = prove
 (`!st cw (ns:nstate) (stk:num list) k pay ns'.
    val(EL 0 st) = 6 /\ val(EL 12 st) = 2 /\ cw 2 = 2 /\
    rc_leaf st (cw,ns,stk) k pay ns' /\ ~(k = 1)
    ==> ns' = ns`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_const_app "rc_leaf" o concl)) THEN
  ASM_REWRITE_TAC[rc_leaf;pl_leaf;pl_append_th;LET_DEF;LET_END_DEF;ARITH_EQ] THEN MESON_TAC[]);;

let PROCEDURE_EQMP_UNPUBLISHED = prove
 (`!L budget cap depth i cw (ns:nstate) used res stk.
    procedure_recipe_leaf_frame L (\r. r = 1) (F,T,F) /\
    (!st b cv world u k pay world' u'. st = LAST rc_plan_eqmp /\
       L b st cv world u k pay world' u' ==> rc_leaf st (cv,world,stk) k pay world') /\
    procedure_leaf_receipt_ok L budget /\ used <= budget /\ (!j. j <= 6 ==> cw j = j) /\
    procedure_exec 32 L procedure_hyps_union_program budget cap depth rc_plan_eqmp i cw ns used res /\
    ~(FST res = 1)
    ==> rc_grows (F,T,F) ns (FST(SND(SND(SND res)))) /\
        used <= SND(SND(SND(SND res))) /\ SND(SND(SND(SND res))) <= budget`,
  let nil = prove
   (`!tag L P b cap depth i cw (s:nstate) used r.
       procedure_exec tag L P b cap depth [] i cw s used r <=> r = (1,i,cw,s,used)`,
    REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [PROCEDURE_EXEC_CASES] THEN
    REWRITE_TAC[NOT_CONS_NIL;GSYM NOT_CONS_NIL] THEN MESON_TAC[]) in
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let receipt = CONJUNCT1(INST_TYPE [`:nstate`,`:A`] PROCEDURE_RECEIPTS) in
  MP_TAC(SPECL [`32`;`L:num->int64 list->(num->num)->nstate->num->num->num->nstate->num->bool`;
    `procedure_hyps_union_program`;`budget:num`;`cap:num`;`depth:num`;`rc_plan_eqmp`;`i:num`;
    `cw:num->num`;`ns:nstate`;`used:num`;`res:num#num#(num->num)#nstate#num`] receipt) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  let split,in_prefix = CONJ_PAIR PROCEDURE_EQMP_PUBLICATION_LAST in
  MP_TAC(MATCH_MP (ISPEC `BUTLAST rc_plan_eqmp` (INST_TYPE [`:nstate`,`:A`] PROCEDURE_EXEC_PREFIX))
    (ONCE_REWRITE_RULE[split] (ASSUME `procedure_exec 32 L procedure_hyps_union_program budget cap depth
      rc_plan_eqmp i cw (ns:nstate) used res`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num#num#(num->num)#nstate#num`
    (CONJUNCTS_THEN2 (LABEL_TAC "prefix") (LABEL_TAC "tail"))) THEN
  USE_THEN "prefix" (MP_TAC o MATCH_MP
    (CONJUNCT1(SPECL [`\r:num. r = 1`;`(F,T,F)`] PROCEDURE_RECIPE_FRAME))) THEN
  ASM_REWRITE_TAC[in_prefix;PROCEDURE_UNION_CLOSED] THEN STRIP_TAC THEN
  ASM_CASES_TAC `FST(p:num#num#(num->num)#nstate#num) = 1` THENL
   [ALL_TAC;REMOVE_THEN "tail" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
  REMOVE_THEN "tail" MP_TAC THEN ASM_REWRITE_TAC[PROCEDURE_EXEC_CONS;in_prefix;nil;ARITH_EQ;
    ARITH_RULE `6 < 32 /\ ~(32 < 6)`] THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `pay:num` (X_CHOOSE_THEN `world':nstate` (X_CHOOSE_THEN `u':num`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))
    (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `pay:num` (X_CHOOSE_THEN `world':nstate` (X_CHOOSE_THEN `u':num`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))))) THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[FST];ALL_TAC] THEN
  REWRITE_TAC[FST;SND] THEN
  SUBGOAL_THEN `world' = FST(SND(SND(SND(p:num#num#(num->num)#nstate#num))))` SUBST1_TAC THENL
   [MATCH_MP_TAC PROCEDURE_APPEND_REFUSAL THEN
    MAP_EVERY EXISTS_TAC [`LAST rc_plan_eqmp`;`FST(SND(SND(p:num#num#(num->num)#nstate#num)))`;
      `stk:num list`;`k:num`;`pay:num`] THEN
    ASM_SIMP_TAC[in_prefix;ARITH_RULE `2 <= 6`] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[]]);;
