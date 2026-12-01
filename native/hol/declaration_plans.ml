(* Declarations publish their flag only after all liveness and freshness checks. *)
needs "native/hol/tables_decl_flags.ml";;
needs "native/hol/kernel_table_kind_basis_load.ml";;
needs "native/hol/tables_old.ml";;

let pl_declaration_plan constant =
  pl_begin();
  let field = if constant then 1 else 0 in
  let _ = pl_emit pl_LIVE pl_NLIVE pl_OP0 0 [] in
  let _ = if constant then ignore(pl_emit pl_LIVE pl_YLIVE pl_OP1 0 []) in
  let name = pl_emit pl_ROWW pl_NMAP pl_OP0 0 [1] in
  let value = if constant then pl_emit pl_ROWW pl_YMAP pl_OP1 0 [1] else pl_OP1 in
  let old = pl_emit pl_ROWW [36;50] name field [2] in
  let _ = pl_emit pl_EQW [] old 0 [] in
  let flag = pl_emit pl_PACK [] value 1 [] in
  let _ = pl_emit 9 [36;50] name flag [2;field] in
  pl_plan();;

let pl_plan_new_type = new_definition
 (mk_eq(`pl_plan_new_type:(int64 list)list`,pl_declaration_plan false));;

let pl_plan_new_constant = new_definition
 (mk_eq(`pl_plan_new_constant:(int64 list)list`,pl_declaration_plan true));;

let DECLARATION_FLAG_LAST = prove
 (`LENGTH pl_plan_new_type = 6 /\ LENGTH pl_plan_new_constant = 8 /\
   (!i. i < 5 ==> ~(val(EL 0 (EL i pl_plan_new_type)) = 9)) /\
   (!i. i < 7 ==> ~(val(EL 0 (EL i pl_plan_new_constant)) = 9)) /\
   val(EL 0 (EL 5 pl_plan_new_type)) = 9 /\ val(EL 0 (EL 7 pl_plan_new_constant)) = 9`,
  REWRITE_TAC[pl_plan_new_type;pl_plan_new_constant;LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `i < 5 <=> i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4`;
              ARITH_RULE `i < 7 <=> i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6`] THEN
  CONV_TAC STEP_EL_CONV2 THEN REWRITE_TAC[] THEN
  CONJ_TAC THEN GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC STEP_EL_CONV2);;

let pl_new_type_inputs = new_definition
 (mk_eq(`pl_new_type_inputs:(int64 list)list`,
        mk_list(fst(chop_list 2 (dest_list(rhs(concl pl_plan_new_type)))),`:int64 list`)));;

let pl_new_constant_inputs = new_definition
 (mk_eq(`pl_new_constant_inputs:(int64 list)list`,
        mk_list(fst(chop_list 4 (dest_list(rhs(concl pl_plan_new_constant)))),`:int64 list`)));;

let PL_NEW_TYPE_INPUTS = prove
 (`!inp cw ctx nms tys ntms dbs ths nmap ymap drops pol stk i k j cw' ns' stk'.
     cw 0 = 0 /\ cw 1 = 1 /\
     tab_run hol_tables inp pl_new_type_inputs i (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk)
       (k,j,(cw',ns',stk'))
     ==> k = (if holr_live 0 (cw 8) (LENGTH nmap) drops then 1 else 0) /\
         ns' = (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) /\ stk' = stk /\
         (!p. p <= 23 ==> cw' p = cw p) /\ (k = 1 ==> cw' 25 = EL (cw 8) nmap)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 2 DISCH_TAC THEN
  REWRITE_TAC[pl_new_type_inputs] THEN TAB_RUN_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[holr_live]) THEN
  ASM_REWRITE_TAC[holr_live;pl_set;ARITH_EQ] THEN PL_SET_LOW_TAC);;

let PL_NEW_CONSTANT_INPUTS = prove
 (`!inp cw ctx nms tys ntms dbs ths nmap ymap drops pol stk i k j cw' ns' stk'.
     cw 0 = 0 /\ cw 1 = 1 /\
     tab_run hol_tables inp pl_new_constant_inputs i (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk)
       (k,j,(cw',ns',stk'))
     ==> k = (if holr_live 0 (cw 8) (LENGTH nmap) drops /\
                 holr_live 1 (cw 9) (LENGTH ymap) drops then 1 else 0) /\
         ns' = (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) /\ stk' = stk /\
         (!p. p <= 23 ==> cw' p = cw p) /\
         (k = 1 ==> cw' 26 = EL (cw 8) nmap /\ cw' 27 = EL (cw 9) ymap)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 2 DISCH_TAC THEN
  REWRITE_TAC[pl_new_constant_inputs] THEN TAB_RUN_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[holr_live]) THEN
  ASM_REWRITE_TAC[holr_live;pl_set;ARITH_EQ] THEN PL_SET_LOW_TAC);;

let PL_DECLARATION_INV = prove
 (`!cw ctx nms tys ntms dbs ths nmap ymap drops pol stk cw' r ctx'.
     pl_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) r
              (ctx',nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) /\
     (!p. p <= 6 ==> cw' p = cw p)
     ==> pl_inv (cw',(ctx',nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL ([`cw:num->num`;`ctx:hupdate list`;`nms:string list`;`tys:(num#num#num)list`;
    `ntms:(num#num#num#num#num)list`;`dbs:(num#num#num)list`;`ths:(num#num)list`;
    `nmap:num list`;`ymap:num list`;`drops:(num#num)list`;`pol:num`;`stk:num list`;
    `cw':num->num`;`r:holr_record`;`ctx':hupdate list`;`[]:string list`;`[]:(num#num#num)list`;
    `[]:(num#num#num#num#num)list`;`[]:(num#num#num)list`;`[]:(num#num)list`;
    `nmap:num list`;`ymap:num list`;`drops:(num#num)list`;`pol:num`]) PL_INV_GROW) THEN
  REWRITE_TAC[APPEND_NIL;LENGTH;ADD_CLAUSES;ARITH_RULE `~(h < 0)`] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN PL_INV_FACTS_TAC THEN ASM_REWRITE_TAC[]);;

let PL_NEW_CONSTANT_STEP = prove
 (`!cw ctx nms tys ntms dbs ths nmap ymap drops pol stk n y.
     pl_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\ n < LENGTH nmap /\
     holr_live 1 y (LENGTH ymap) drops /\ hlookup (hconst_list ctx) (EL (EL n nmap) nms) = NONE
     ==> ?ty. fdty nms tys (EL y ymap) ty /\ EL y ymap < 2 EXP 60 /\
              nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) (RNewConstant n y)
                (CONS (HNewConst (EL (EL n nmap) nms) ty) ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  PL_INV_ASM(MP_TAC o SPEC `y:num` o CONJUNCT2 o MATCH_MP TAB_HOL_MAPS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[holr_live];ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `ty:holtype` ASSUME_TAC))) THEN
  EXISTS_TAC `ty:holtype` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(find (fun th -> tab_has_const "RNewConstant" (concl th)) (CONJUNCTS nat_step_RULES)) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[nat_ops_live;holr_operands;ALL;FST;SND] THEN ASM_REWRITE_TAC[]);;

(* These fragments use only the ordinary table interface. The declaration
   flag is read between them and written after they both return FIRED. *)
let pl_new_type_guard = new_definition
 (mk_eq(`pl_new_type_guard:(int64 list)list`,
        mk_list(fst(chop_list 2 (snd(chop_list 3 (dest_list(rhs(concl pl_plan_new_type)))))),`:int64 list`)));;

let pl_new_constant_guard = new_definition
 (mk_eq(`pl_new_constant_guard:(int64 list)list`,
        mk_list(fst(chop_list 2 (snd(chop_list 5 (dest_list(rhs(concl pl_plan_new_constant)))))),`:int64 list`)));;

let pl_new_guard_contract plan old value flag =
  subst [plan,`P:(int64 list)list`;old,`old:num`;value,`value:num`;flag,`flag:num`]
   `!inp cw (s:nstate) stk i k j cw' s' stk'.
      cw 0 = 0 /\ cw 1 = 1 /\ tab_run hol_tables inp P i (cw,s,stk) (k,j,(cw',s',stk'))
      ==> k = (if cw old = 0 then if cw value < 2 EXP 60 then 1 else 2 else 0) /\
          s' = s /\ stk' = stk /\ (!p. p < old + 1 ==> cw' p = cw p) /\
          (k = 1 ==> cw' flag = 1 + 8 * cw value)`;;

let PL_NEW_GUARD_TAC def =
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 2 DISCH_TAC THEN
  REWRITE_TAC[def] THEN TAB_RUN_TAC THEN
  ASM_REWRITE_TAC[ARITH_EQ;pl_set] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[] THEN PL_SET_LOW_TAC;;

let PL_NEW_TYPE_GUARD = prove
 (pl_new_guard_contract `pl_new_type_guard` `26` `9` `28`,PL_NEW_GUARD_TAC pl_new_type_guard);;

let PL_NEW_CONSTANT_GUARD = prove
 (pl_new_guard_contract `pl_new_constant_guard` `28` `27` `30`,PL_NEW_GUARD_TAC pl_new_constant_guard);;

let DECLARATION_FRAGMENT_IMPL def =
  let plan = lhs(concl def) in
  let goal = subst [plan,`P:(int64 list)list`]
   `!inp progs bw ctl nctl budget cfr.
      pl_progs_ok progs /\ pl_cw_range nctl P
      ==> !st. MEM st P ==>
          tab_impl (tab_rel hol_tables hol_layout inp bw ctl nctl cfr) hol_tables inp progs bw ctl budget cfr st` in
  prove(goal, TAB_PLAN_IMPL_TAC def);;

let DECLARATION_FRAGMENT_SAFE def =
  let plan = lhs(concl def) in
  let goal = subst [plan,`P:(int64 list)list`]
   `!inp cw (s:nstate) stk. (!p. p <= 6 ==> cw p = p) ==> tab_safe hol_tables inp P (cw,s,stk)` in
  prove(goal,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TAB_SAFE_CONST THEN
    ASM_REWRITE_TAC[hol_tables;FST;SND] THEN REWRITE_TAC[def;MEM] THEN GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC TAB_REDUCE_CONV);;

let TAB_NEW_TYPE_INPUTS = DECLARATION_FRAGMENT_IMPL pl_new_type_inputs
and TAB_SAFE_NEW_TYPE_INPUTS = DECLARATION_FRAGMENT_SAFE pl_new_type_inputs;;

let TAB_NEW_CONSTANT_INPUTS = DECLARATION_FRAGMENT_IMPL pl_new_constant_inputs
and TAB_SAFE_NEW_CONSTANT_INPUTS = DECLARATION_FRAGMENT_SAFE pl_new_constant_inputs;;

let TAB_NEW_TYPE_GUARD = DECLARATION_FRAGMENT_IMPL pl_new_type_guard
and TAB_SAFE_NEW_TYPE_GUARD = DECLARATION_FRAGMENT_SAFE pl_new_type_guard;;

let TAB_NEW_CONSTANT_GUARD = DECLARATION_FRAGMENT_IMPL pl_new_constant_guard
and TAB_SAFE_NEW_CONSTANT_GUARD = DECLARATION_FRAGMENT_SAFE pl_new_constant_guard;;
