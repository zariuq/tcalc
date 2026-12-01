(* TYAPP builds its argument list before interning and publishing the type. *)
needs "native/hol/tables_kinds.ml";;
needs "native/hol/plan_tyapp.ml";;

let pl_TY_LIST = 11 and pl_TY_LIST_BIND = [0;2;4;24;26;28;40;42];;
let pl_FLAGS = [36;50];;

pl_begin();;
let _ = let _ = pl_emit pl_LIVE pl_NLIVE pl_OP0 0 [] in
        let name = pl_emit pl_ROWW pl_NMAP pl_OP0 0 [1] in
        let flags = pl_emit pl_ROWW pl_FLAGS name 0 [2] in
        let arity = pl_emit pl_PACK [] pl_NL 1 [] in
        let _ = pl_eqw_c flags arity in
        let args = pl_emit pl_TY_LIST pl_TY_LIST_BIND pl_LS pl_NL [] in
        let ty = pl_ity 1 name args in
        pl_emit pl_APPEND pl_YMAP ty 0 [1];;
let pl_plan_tyapp = new_definition
 (mk_eq(`pl_plan_tyapp:(int64 list)list`,pl_plan()));;

let TYAPP_PLAN_CALL = prove
 (`EL 5 pl_plan_tyapp =
      MAP (word:num->int64) [11;0;2;4;24;26;28;40;42;56;13;12;0;0;0;0;0;29]`,
  REWRITE_TAC[pl_plan_tyapp;MAP] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN REFL_TAC);;

let TYAPP_PLAN_PUBLISH = prove
 (`LENGTH pl_plan_tyapp = 9 /\
   EL 8 pl_plan_tyapp =
      MAP (word:num->int64) [6;24;26;56;56;56;56;56;56;56;31;0;1;0;0;0;0;32] /\
   (!i. i < 8 ==> ~(val(EL 0 (EL i pl_plan_tyapp)) = 6))`,
  REWRITE_TAC[pl_plan_tyapp;LENGTH;MAP] THEN REPEAT CONJ_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV;
    CONV_TAC(DEPTH_CONV EL_CONV) THEN REFL_TAC;
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC STEP_EL_CONV2]);;

let pl_tyapp_checks,pl_tyapp_finish =
  let steps = dest_list(rhs(concl pl_plan_tyapp)) in
  let part name steps = new_definition
    (mk_eq(mk_var(name,`:(int64 list)list`),mk_list(steps,`:int64 list`))) in
  part "pl_tyapp_checks" (List.filteri (fun i _ -> i < 5) steps),
  part "pl_tyapp_finish" (List.filteri (fun i _ -> 6 <= i) steps);;

let TYAPP_PLAN_PARTS = prove
 (`pl_plan_tyapp = APPEND pl_tyapp_checks (CONS (EL 5 pl_plan_tyapp) pl_tyapp_finish)`,
  REWRITE_TAC[pl_plan_tyapp;pl_tyapp_checks;pl_tyapp_finish;APPEND] THEN CONV_TAC STEP_EL_CONV2);;

let PL_TYAPP_FINISH_DATA = prove
 (`!inp cw ctx nms tys ntms dbs ths nmap ymap drops pol stk i0 i cw' ns' stk'.
     (!j. j <= 6 ==> cw j = j) /\ cw 25 < 2 EXP 60 /\
     (!j. j < LENGTH tys ==> FST(EL j tys) < 8) /\
     tab_run hol_tables inp pl_tyapp_finish i0
       (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) (1,i,(cw',ns',stk'))
     ==> ?y more. pl_interned tys (1,cw 25,cw 29) y more /\
                  ns' = (ctx,nms,APPEND tys more,ntms,dbs,ths,nmap,APPEND ymap [y],drops,pol) /\
                  stk' = stk /\ (!j. j <= 29 ==> cw' j = cw j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `cw 0 = 0 /\ cw 1 = 1` STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH];ALL_TAC] THEN
  REWRITE_TAC[pl_tyapp_finish] THEN TAB_RUN_TAC THEN
  REWRITE_TAC[ARITH_EQ] THEN ASM_REWRITE_TAC[] THEN
  TRY(UNDISCH_TAC `1 = 2` THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN NO_TAC) THEN
  TRY(FIRST_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `1` && is_var(rhs(concl th)))) THEN ASM_MESON_TAC[] THEN NO_TAC) THEN
  PL_WITNESS_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN PL_SET_LOW_TAC);;

let PL_TYAPP_FINISH_STOP = prove
 (`!inp cw ctx nms tys ntms dbs ths nmap ymap drops pol stk i0 k i cw' ns' stk'.
     (!j. j <= 6 ==> cw j = j) /\ cw 25 < 2 EXP 60 /\
     (!j. j < LENGTH tys ==> FST(EL j tys) < 8) /\ ~(k = 1) /\
     tab_run hol_tables inp pl_tyapp_finish i0
       (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) (k,i,(cw',ns',stk'))
     ==> ~(k = 0) /\ stk' = stk /\ (!j. j <= 29 ==> cw' j = cw j) /\
         ?more. ns' = (ctx,nms,APPEND tys more,ntms,dbs,ths,nmap,ymap,drops,pol)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  POP_ASSUM MP_TAC THEN
  SUBGOAL_THEN `cw 0 = 0 /\ cw 1 = 1` STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH];ALL_TAC] THEN
  REWRITE_TAC[pl_tyapp_finish] THEN TAB_RUN_TAC THEN
  REWRITE_TAC[ARITH_EQ] THEN ASM_REWRITE_TAC[] THEN
  TRY(UNDISCH_TAC `~(1 = 1)` THEN REWRITE_TAC[] THEN NO_TAC) THEN
  REPEAT CONJ_TAC THEN TRY(PL_SET_LOW_TAC THEN NO_TAC) THEN
  FIRST [EXISTS_TAC `[]:(num#num#num)list` THEN ASM_REWRITE_TAC[APPEND_NIL] THEN NO_TAC;
         EXISTS_TAC `md:(num#num#num)list` THEN ASM_REWRITE_TAC[]]);;

let PL_TYAPP_FIRED = prove
   (`!cw ctx nms tys ntms dbs ths nmap ymap drops pol stk cw' n ys l mt more y.
     pl_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     n < LENGTH nmap /\ hlookup (htype_list ctx) (EL (EL n nmap) nms) = SOME (LENGTH ys) /\
     ALL (\i. holr_live 1 i (LENGTH ymap) drops) ys /\
     pl_tyids (APPEND tys mt) l (MAP (\i. EL i ymap) ys) /\
     pl_ty_cells_new (LENGTH tys) (APPEND tys mt) (\a. MEM a (MAP (\i. EL i ymap) ys)) /\
     keys_distinct (APPEND tys mt) /\ LENGTH(APPEND tys mt) < 2 EXP 60 /\
     pl_interned (APPEND tys mt) (1,EL n nmap,l) y more /\
     (!m. m <= 6 ==> cw' m = cw m)
     ==> nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) (RTyApp n ys)
                  (ctx,nms,APPEND tys (APPEND mt more),ntms,dbs,ths,nmap,APPEND ymap [y],drops,pol) /\
         pl_inv (cw',(ctx,nms,APPEND tys (APPEND mt more),ntms,dbs,ths,nmap,APPEND ymap [y],drops,pol),stk)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  PL_INV_ASM(fun inv -> STRIP_ASSUME_TAC(MATCH_MP PL_INV_NAT inv) THEN
    ASSUME_TAC(MATCH_MP PL_NAMES_INJ inv) THEN ASSUME_TAC(MATCH_MP PL_TABS_OK inv)) THEN
  MP_TAC(SPECL (pl_ns_vars @ [`n:num`;`ys:num list`;`l:num`;`mt:(num#num#num)list`;
    `more:(num#num#num)list`;`y:num`]) PL_TYAPP_NATIVE_STEP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (STRIP_ASSUME_TAC o REWRITE_RULE[pl_tabs_ok])) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL ([`cw:num->num`] @ pl_ns_vars @ [`stk:num list`;`cw':num->num`;`RTyApp n ys`;
                `ctx:hupdate list`;`[]:string list`;`APPEND mt more:(num#num#num)list`;
                `[]:(num#num#num#num#num)list`;`[]:(num#num#num)list`;`[]:(num#num)list`;
                `nmap:num list`;`APPEND (ymap:num list) [y]`;`drops:(num#num)list`;`pol:num`]) PL_INV_GROW) THEN
  REWRITE_TAC[APPEND_NIL;LENGTH;ADD_CLAUSES;CONJUNCT1 LT] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[GSYM LENGTH_APPEND] THEN PL_INV_FACTS_TAC THEN ASM_REWRITE_TAC[]);;
