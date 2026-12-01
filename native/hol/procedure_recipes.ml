(* Project completed bounded procedure runs to the checker recipe semantics. *)
needs "native/hol/kernel_source_load.ml";;
needs "native/hol/recipes.ml";;
needs "native/procedures/procedure_rules.ml";;

let procedure_recipe_leaves = new_definition
 `procedure_recipe_leaves L stk <=>
    !(budget:num) st cw (ns:nstate) (used:num) k pay ns' (used':num).
      L budget st cw ns used k pay ns' used' /\ k <= 1
      ==> rc_leaf st (cw,ns,stk) k pay ns'`;;

let PROCEDURE_RECIPE_FIELDS = prove
 (`(!st cw. procedure_args st cw = rc_args st cw) /\
   (!cw n v. procedure_set cw n v = pl_set cw n v) /\
   (!args. rc_frame (procedure_frame args) args)`,
  REWRITE_TAC[procedure_args;rc_args;procedure_set;pl_set;FUN_EQ_THM;rc_frame] THEN
  SIMP_TAC[PROCEDURE_FRAME_CONSTANTS;procedure_frame;ARITH_RULE
    `~(8 <= 6) /\ ~(8 <= 7) /\ 8 <= 8`;ARITH]);;

let PROCEDURE_CALL_OUTCOME_FIRED = prove
 (`!k. procedure_call_outcome k = 1 <=> k = 1`,
  GEN_TAC THEN REWRITE_TAC[procedure_call_outcome] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH_EQ]);;

let PROCEDURE_RECIPE_PROJECTION = prove
 (`!stk.
   (!call_tag L P budget cap depth plan i cw (ns:nstate) used r.
      procedure_exec call_tag L P budget cap depth plan i cw ns used r
      ==> call_tag = 32 /\ procedure_recipe_leaves L stk /\ FST r <= 1
      ==> rc_exec P plan i (cw,ns,stk)
            (FST r,FST(SND r),(FST(SND(SND r)),FST(SND(SND(SND r))),stk))) /\
   (!call_tag L P budget cap depth clauses args (ns:nstate) used r.
      procedure_choose call_tag L P budget cap depth clauses args ns used r
      ==> call_tag = 32 /\ procedure_recipe_leaves L stk /\ FST r <= 1
      ==> rc_call P clauses args ns stk (FST r,FST(SND r),FST(SND(SND r)))) /\
   (!call_tag L P budget cap depth pid args (ns:nstate) used r.
      procedure_call call_tag L P budget cap depth pid args ns used r
      ==> ~(FST r = 0) /\
          (call_tag = 32 /\ procedure_recipe_leaves L stk /\ FST r = 1
           ==> pid < LENGTH P /\ rc_call P (EL pid P) args ns stk (1,FST(SND r),FST(SND(SND r)))))`,
  GEN_TAC THEN MATCH_MP_TAC (INST_TYPE [`:nstate`,`:A`] procedure_INDUCT) THEN
  REWRITE_TAC[FST;SND;PROCEDURE_RECIPE_FIELDS;procedure_recipe_leaves;
              PROCEDURE_CALL_OUTCOME_FIRED;PROCEDURE_CALL_NOT_REFUSED] THEN
  let rule n = el n (CONJUNCTS rc_RULES) in
  let cases = REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
              DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) in
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[rule 0];
    cases THEN MATCH_MP_TAC(rule 1) THEN MAP_EVERY EXISTS_TAC [`pay:num`;`s1:nstate`] THEN
    ASM_MESON_TAC[PROCEDURE_RECIPE_FIELDS;LE_REFL];
    cases THEN MATCH_MP_TAC(rule 2) THEN ASM_MESON_TAC[];
    cases THEN MATCH_MP_TAC(rule 3) THEN MAP_EVERY EXISTS_TAC [`pay:num`;`s1:nstate`] THEN
    ASM_MESON_TAC[PROCEDURE_RECIPE_FIELDS;LE_REFL];
    cases THEN ASM_ARITH_TAC;
    REWRITE_TAC[ARITH_RULE `~(3 <= 1)`];
    SIMP_TAC[rule 5];
    cases THEN REWRITE_TAC[RC_CALL_CONS] THEN
    MAP_EVERY EXISTS_TAC [`procedure_frame args`;`0`;`i:num`;`cw1:num->num`;`s1:nstate`;`stk:num list`] THEN
    ASM_MESON_TAC[PROCEDURE_RECIPE_FIELDS;LE_0];
    cases THEN REWRITE_TAC[RC_CALL_CONS] THEN
    MAP_EVERY EXISTS_TAC [`procedure_frame args`;`k:num`;`i:num`;`cw1:num->num`;`s1:nstate`;`stk:num list`] THEN
    ASM_MESON_TAC[PROCEDURE_RECIPE_FIELDS];
    REWRITE_TAC[ARITH_EQ];
    REWRITE_TAC[ARITH_EQ];
    REWRITE_TAC[ARITH_EQ];
    REWRITE_TAC[ARITH_EQ];
    cases THEN ASM_MESON_TAC[LE_REFL]]);;

let PROCEDURE_RECIPE_CALL = prove
 (`!L P budget cap depth pid args (ns:nstate) used pay ns' used' stk.
    procedure_recipe_leaves L stk /\
    procedure_call 32 L P budget cap depth pid args ns used (1,pay,ns',used')
    ==> pid < LENGTH P /\ rc_call P (EL pid P) args ns stk (1,pay,ns')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let project = last(CONJUNCTS(SPEC `stk:num list` PROCEDURE_RECIPE_PROJECTION)) in
  let call = SPECL
    [`32`;`L:num->int64 list->(num->num)->nstate->num->num->num->nstate->num->bool`;
     `P:(((int64 list)list)list)list`;`budget:num`;`cap:num`;`depth:num`;`pid:num`;
     `args:num list`;`ns:nstate`;`used:num`;`(1,pay,ns',used'):num#num#nstate#num`] project in
  let result = CONJUNCT2(MP call
    (ASSUME `procedure_call 32 L P budget cap depth pid args (ns:nstate) used (1,pay,ns',used')`)) in
  ACCEPT_TAC(MP (REWRITE_RULE[FST;SND] result) (ASSUME `procedure_recipe_leaves L stk`)));;

(* A primitive's frame covers its completed effects even when it stops. *)
let procedure_recipe_leaf_frame = new_definition
 `procedure_recipe_leaf_frame L R w <=>
    !(budget:num) st cw (ns:nstate) (used:num) (k:num) (pay:num) ns' (used':num).
      rc_step_in R w st /\ (!n. n <= 6 ==> cw n = n) /\
      L budget st cw ns used k pay ns' used'
      ==> rc_grows w ns ns'`;;

let PROCEDURE_RECIPE_FRAME = prove
 (`!R w.
   (!call_tag L P budget cap depth plan i cw (ns:nstate) used r.
      procedure_exec call_tag L P budget cap depth plan i cw ns used r
      ==> call_tag = 32 /\ rc_closed P R w /\ procedure_recipe_leaf_frame L R w /\
          ALL (rc_step_in R w) plan /\ (!n. n <= 6 ==> cw n = n)
      ==> rc_grows w ns (FST(SND(SND(SND r)))) /\
          (!n. n <= 6 ==> (FST(SND(SND r))) n = n)) /\
   (!call_tag L P budget cap depth clauses args (ns:nstate) used r.
      procedure_choose call_tag L P budget cap depth clauses args ns used r
      ==> call_tag = 32 /\ rc_closed P R w /\ procedure_recipe_leaf_frame L R w /\
          ALL (ALL (rc_step_in R w)) clauses
      ==> rc_grows w ns (FST(SND(SND r)))) /\
   (!call_tag L P budget cap depth pid args (ns:nstate) used r.
      procedure_call call_tag L P budget cap depth pid args ns used r
      ==> call_tag = 32 /\ rc_closed P R w /\ procedure_recipe_leaf_frame L R w /\ R pid
      ==> rc_grows w ns (FST(SND(SND r))))`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC (INST_TYPE [`:nstate`,`:A`] procedure_INDUCT) THEN
  REWRITE_TAC[FST;SND;ALL;PROCEDURE_RECIPE_FIELDS;procedure_recipe_leaf_frame] THEN
  let cases = REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
              DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) in
  let low = ASM_MESON_TAC[RC_LOW_SET] in
  let retained_controls =
    SUBGOAL_THEN `!n. n <= 6 ==> pl_set cw (val(EL 17 (st:int64 list))) pay n = n` ASSUME_TAC THENL
     [low;ALL_TAC] in
  let target = prove
    (`!R w st. rc_step_in R w st /\ val(EL 0 st) = 32 ==> R(val(EL 1 st))`,
     REWRITE_TAC[FORALL_PAIR_THM;rc_step_in] THEN MESON_TAC[]) in
  let closed_call =
    SUBGOAL_THEN `(R:num->bool)(val(EL 1 (st:int64 list)))` ASSUME_TAC THENL
     [ASM_MESON_TAC[target];ALL_TAC] in
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[RC_GROWS_REFL];
    cases THEN
    SUBGOAL_THEN `rc_grows w (s:nstate) s1` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    retained_controls THEN
    ASM_MESON_TAC[RC_GROWS_TRANS];
    cases THEN CONJ_TAC THENL [ASM_MESON_TAC[];low];
    cases THEN closed_call THEN
    SUBGOAL_THEN `rc_grows w (s:nstate) s1` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    retained_controls THEN
    ASM_MESON_TAC[RC_GROWS_TRANS];
    cases THEN closed_call THEN CONJ_TAC THENL [ASM_MESON_TAC[];low];
    SIMP_TAC[RC_GROWS_REFL];
    SIMP_TAC[RC_GROWS_REFL];
    cases THEN ASM_MESON_TAC[RC_GROWS_TRANS;PROCEDURE_FRAME_CONSTANTS];
    cases THEN ASM_MESON_TAC[PROCEDURE_FRAME_CONSTANTS];
    REWRITE_TAC[RC_GROWS_REFL];
    REWRITE_TAC[RC_GROWS_REFL];
    REWRITE_TAC[RC_GROWS_REFL];
    REWRITE_TAC[RC_GROWS_REFL];
    cases THEN
    FIRST_ASSUM(MP_TAC o SPEC `pid:num` o REWRITE_RULE[rc_closed] o
      check (is_const_app "rc_closed" o concl)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN ASM_MESON_TAC[]]]);;
