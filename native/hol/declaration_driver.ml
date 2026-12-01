(* Driver effects of the declaration fragments, including the final flag store. *)
needs "native/hol/declaration_plans.ml";;
needs "native/hol/tables_tyapp_record.ml";;

let PL_NEW_TYPE_SPLIT = prove
 (`pl_plan_new_type = APPEND pl_new_type_inputs
    (CONS (EL 2 pl_plan_new_type) (APPEND pl_new_type_guard [EL 5 pl_plan_new_type]))`,
  REWRITE_TAC[pl_plan_new_type;pl_new_type_inputs;pl_new_type_guard;APPEND] THEN
  CONV_TAC STEP_EL_CONV2 THEN REFL_TAC);;

let PL_NEW_CONSTANT_SPLIT = prove
 (`pl_plan_new_constant = APPEND pl_new_constant_inputs
    (CONS (EL 4 pl_plan_new_constant) (APPEND pl_new_constant_guard [EL 7 pl_plan_new_constant]))`,
  REWRITE_TAC[pl_plan_new_constant;pl_new_constant_inputs;pl_new_constant_guard;APPEND] THEN
  CONV_TAC STEP_EL_CONV2 THEN REFL_TAC);;

let DECLARATION_DRIVER_PROFILE def =
  let plan = lhs(concl def) in
  let goal = subst [plan,`P:(int64 list)list`]
   `!progs nctl. pl_progs_ok progs /\ progs 9 = put_word /\ 31 < nctl
      ==> pl_cw_range nctl P /\ tab_rd_plan_ok hol_flag_layout progs nctl P /\
          (!st r. MEM st P /\ tisa_rw (tisa_decls (progs(val(EL 0 st)))) r
                  ==> val(EL 0 st) = 9 /\ val(EL (1 + r) st) = 36)` in
  let members =
    REWRITE_TAC[def;MEM] THEN
    REPEAT(DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC MP_TAC)) THEN TRY(DISCH_THEN SUBST1_TAC) in
  let writes = PL_LEAVES_WF @ PL_LEAVES_RW @ [PUT_WORD_LEAF_WF;PUT_WORD_RW] in
  prove(goal,
    REPEAT GEN_TAC THEN REWRITE_TAC[pl_progs_ok] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[pl_cw_range] THEN MAP_EVERY X_GEN_TAC [`st:int64 list`;`f:num`] THEN ONCE_REWRITE_TAC[IMP_CONJ] THEN
      members THEN REWRITE_TAC[ARITH_RULE `10 <= f /\ f < 18 <=>
        f = 10 \/ f = 11 \/ f = 12 \/ f = 13 \/ f = 14 \/ f = 15 \/ f = 16 \/ f = 17`] THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC STEP_EL_CONV2 THEN ASM_ARITH_TAC;
      REWRITE_TAC[tab_rd_plan_ok] THEN X_GEN_TAC `st:int64 list` THEN members THEN
      CONV_TAC STEP_EL_CONV2 THEN ASM_REWRITE_TAC writes THEN
      REWRITE_TAC[FORALL_UNWIND_THM2] THEN CONV_TAC STEP_EL_CONV2 THEN
      ASM_SIMP_TAC[HOL_FLAG_LAYOUT_SLOTS;ARITH_RULE `31 < n ==> 24 < n /\ 25 < n /\ 26 < n /\
        27 < n /\ 28 < n /\ 29 < n /\ 30 < n`] THEN CONV_TAC NUM_REDUCE_CONV;
      MAP_EVERY X_GEN_TAC [`st:int64 list`;`r:num`] THEN REWRITE_TAC[IMP_CONJ] THEN members THEN
      CONV_TAC STEP_EL_CONV2 THEN ASM_REWRITE_TAC writes THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC STEP_EL_CONV2]);;

let NEW_TYPE_DRIVER_PROFILE = DECLARATION_DRIVER_PROFILE pl_plan_new_type;;
let NEW_CONSTANT_DRIVER_PROFILE = DECLARATION_DRIVER_PROFILE pl_plan_new_constant;;

let DECLARATION_INPUTS_DRIVER plan sem impl safe =
  let term = concl sem in
  let decision = rand(hd(conjuncts(rand(snd(strip_forall term))))) in
  let names = [pl_cw_var] @ pl_ns_vars @ [pl_stk_var] in
  let table = `(cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk):pstate` in
  let p = `post:pstate` in
  let payload = rand(last(conjuncts(rand(snd(strip_forall term))))) in
  let vs, body = strip_forall
   `!inp progs bw ctl nctl budget cfr i m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk.
      pl_progs_ok progs /\ pl_cw_range nctl P /\ ~(val budget < val used) /\
      tab_rel hol_tables hol_layout inp bw ctl nctl cfr m
        (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
      drv_sem progs bw ctl budget cfr P i m used res
      ==> ?cw'. tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res)))
            (cw',(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
          val(SND(SND(SND res))) <= val budget /\ (!p. p <= 23 ==> cw' p = cw p) /\
          FST res = word decision /\ (FST res = word 1 ==> payload)` in
  let pair = prove(`!x:pstate. ?c ns st. x = (c,ns,st)`,REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]) in
  let pre, post = dest_imp body in
  let out, result = dest_exists post in
  let goal = list_mk_forall(vs,mk_imp(subst [plan,`P:(int64 list)list`] pre,
    mk_exists(out,subst [decision,`decision:num`;payload,`payload:bool`] result))) in
  if frees goal <> [] then failwith "declaration input statement has free variables" else
  prove(goal,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tab_rel] o check (is_const_app "tab_rel" o concl)) THEN
    MP_TAC(ISPECL [`tab_rel hol_tables hol_layout inp bw ctl nctl cfr`;`hol_tables`;
      `inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
      plan;`i:num`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`;table] TAB_DRV_BRIDGE) THEN
    ASM_SIMP_TAC[impl;safe] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN p
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
    MP_TAC(SPEC p pair) THEN DISCH_THEN(X_CHOOSE_THEN `cw':num->num` (X_CHOOSE_THEN `ns':nstate`
      (X_CHOOSE_THEN `stk':num list` SUBST_ALL_TAC))) THEN
    MP_TAC(SPECL (`inp:num list` :: names @ [`i:num`;`k:num`;`j:num`;`cw':num->num`;`ns':nstate`;`stk':num list`]) sem) THEN
    ASM_SIMP_TAC[ARITH_RULE `0 <= 6 /\ 1 <= 6`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST_ALL_TAC
      (CONJUNCTS_THEN2 SUBST_ALL_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
    EXISTS_TAC `cw':num->num` THEN ASM_REWRITE_TAC[GSYM NOT_LT] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[WORD_SMALL_NE] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) && lhand(concl th) = `k:num = 1`)) THEN
    ASM_REWRITE_TAC[]);;

let TAB_NEW_TYPE_INPUTS_DRIVER = DECLARATION_INPUTS_DRIVER `pl_new_type_inputs`
  PL_NEW_TYPE_INPUTS TAB_NEW_TYPE_INPUTS TAB_SAFE_NEW_TYPE_INPUTS;;

let TAB_NEW_CONSTANT_INPUTS_DRIVER = DECLARATION_INPUTS_DRIVER `pl_new_constant_inputs`
  PL_NEW_CONSTANT_INPUTS TAB_NEW_CONSTANT_INPUTS TAB_SAFE_NEW_CONSTANT_INPUTS;;

let DECLARATION_GUARD_DRIVER plan sem impl safe =
  let post = conjuncts(rand(snd(strip_forall(concl sem)))) in
  let decision = rand(hd post) and keeps = el 3 post and payload = rand(last post) in
  let vars, body = strip_forall
   `!inp progs bw ctl nctl budget cfr i m used res cw (s:nstate) stk.
      pl_progs_ok progs /\ pl_cw_range nctl P /\ ~(val budget < val used) /\
      tab_rel hol_tables hol_layout inp bw ctl nctl cfr m (cw,s,stk) /\
      drv_sem progs bw ctl budget cfr P i m used res
      ==> ?cw'. tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res))) (cw',s,stk) /\
          val(SND(SND(SND res))) <= val budget /\ kept /\ FST res = word decision /\
          (FST res = word 1 ==> payload)` in
  let pre, post = dest_imp body in
  let out, result = dest_exists post in
  let goal = list_mk_forall(vars,mk_imp(subst [plan,`P:(int64 list)list`] pre,
    mk_exists(out,subst [keeps,`kept:bool`;decision,`decision:num`;payload,`payload:bool`] result))) in
  let pair = prove(`!x:pstate. ?c ns st. x = (c,ns,st)`,REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]) in
  if frees goal <> [] then failwith "declaration guard statement has free variables" else
  prove(goal,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tab_rel] o check (is_const_app "tab_rel" o concl)) THEN
    MP_TAC(ISPECL [`tab_rel hol_tables hol_layout inp bw ctl nctl cfr`;`hol_tables`;
      `inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
      plan;`i:num`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`;`(cw,s,stk):pstate`] TAB_DRV_BRIDGE) THEN
    ASM_SIMP_TAC[impl;safe] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `post:pstate`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
    MP_TAC(SPEC `post:pstate` pair) THEN DISCH_THEN(X_CHOOSE_THEN `cw':num->num` (X_CHOOSE_THEN `s':nstate`
      (X_CHOOSE_THEN `stk':num list` SUBST_ALL_TAC))) THEN
    MP_TAC(SPECL [`inp:num list`;`cw:num->num`;`s:nstate`;`stk:num list`;`i:num`;`k:num`;`j:num`;
      `cw':num->num`;`s':nstate`;`stk':num list`] sem) THEN
    ASM_SIMP_TAC[ARITH_RULE `0 <= 6 /\ 1 <= 6`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST_ALL_TAC
      (CONJUNCTS_THEN2 SUBST_ALL_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
    EXISTS_TAC `cw':num->num` THEN ASM_REWRITE_TAC[GSYM NOT_LT] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[WORD_SMALL_NE] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) && lhand(concl th) = `k:num = 1`)) THEN
    ASM_REWRITE_TAC[]);;

let TAB_NEW_TYPE_GUARD_DRIVER = DECLARATION_GUARD_DRIVER `pl_new_type_guard`
  PL_NEW_TYPE_GUARD TAB_NEW_TYPE_GUARD TAB_SAFE_NEW_TYPE_GUARD;;

let TAB_NEW_CONSTANT_GUARD_DRIVER = DECLARATION_GUARD_DRIVER `pl_new_constant_guard`
  PL_NEW_CONSTANT_GUARD TAB_NEW_CONSTANT_GUARD TAB_SAFE_NEW_CONSTANT_GUARD;;

let TAB_DECLARE_KEEP_FLAGS = prove
 (`!progs bw ctl nctl budget cfr P i m used res ctx nms tys.
     tab_layout hol_flag_layout bw ctl nctl cfr /\ hol_flag_storage bw m ctx nms tys /\
     drv_sem progs bw ctl budget cfr P i m used res /\
     (!st. MEM st P ==> tisa_leaf_wf (progs(val(EL 0 st))) /\ val(EL 17 st) < nctl /\
                            (!r. ~tisa_rw (tisa_decls (progs(val(EL 0 st)))) r))
     ==> hol_flag_storage bw (FST(SND(SND res))) ctx nms tys`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`hol_flag_layout:tabdesc list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;
    `nctl:num`;`budget:int64`;`cfr:int64`;`P:(int64 list)list`;`i:num`;`m:int64->byte`;`used:int64`;
    `res:int64#num#(int64->byte)#int64`;`[]:num list`] TAB_PLAN_KEEPS_FLAG_WORDS) THEN
  ASM_REWRITE_TAC[HOL_FLAG_LAYOUT_SLOTS;MEM] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC(REWRITE_RULE[APPEND_NIL] (SPECL [`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;
    `m:int64->byte`;`FST(SND(SND(res:int64#num#(int64->byte)#int64)))`;`ctx:hupdate list`;`nms:string list`;
    `tys:(num#num#num)list`;`[]:(num#num#num)list`] HOL_FLAG_STORAGE_EXTEND_TYPES)) THEN
  ASM_REWRITE_TAC[]);;

let TAB_NEW_TYPE_STORE = prove
 (`!inp progs bw ctl nctl budget cfr i m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk.
    progs 9 = put_word /\ 29 < nctl /\ ~(val budget < val used) /\
    tab_layout hol_flag_layout bw ctl nctl cfr /\ hol_flag_storage bw m ctx nms tys /\
    tab_rel hol_tables hol_layout inp bw ctl nctl cfr m
      (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
    hol_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
    cw 8 < LENGTH nmap /\ cw 25 = EL (cw 8) nmap /\ cw 28 = 1 + 8 * cw 9 /\
    hlookup (htype_list ctx) (EL (EL (cw 8) nmap) nms) = NONE /\
    drv_sem progs bw ctl budget cfr [EL 5 pl_plan_new_type] i m used res
    ==> FST res = word 1 /\ SND(SND(SND res)) = used /\
        ?cw' ctx'. tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res)))
              (cw',(ctx',nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
            hol_flag_storage bw (FST(SND(SND res))) ctx' nms tys /\
            hol_inv (cw',(ctx',nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
            (!j. j <= 23 ==> cw' j = cw j) /\
            nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) (RNewType (cw 8) (cw 9))
                     (ctx',nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HOL_INV] o check (is_const_app "hol_inv" o concl)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TAB_REL_FRAME o check (is_const_app "tab_rel" o concl)) THEN
  PL_INV_ASM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o MATCH_MP PL_INV_NAT) THEN
  PL_INV_ASM(MP_TAC o SPEC `(cw:num->num) 8` o CONJUNCT1 o MATCH_MP TAB_HOL_MAPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  let s = `EL 5 pl_plan_new_type:int64 list` in
  let mem = `FST(SND(SND(res:int64#num#(int64->byte)#int64)))` in
  let row = `EL (cw 8) (nmap:num list)` in
  let context = `CONS (HNewType (EL (EL (cw 8) nmap) nms) (cw 9)) ctx` in
  MP_TAC(SPECL ([`inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;
    `budget:int64`;s;`i:num`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`;
    `cw:num->num`] @ pl_ns_vars @ [`stk:num list`]) TAB_DECLARATION_PUT_DRV) THEN
  let word = prove(`EL 5 pl_plan_new_type =
      MAP (word:num->int64) [9;36;50;56;56;56;56;56;56;56;25;28;2;0;0;0;0;29]`,
    REWRITE_TAC[pl_plan_new_type;MAP] THEN CONV_TAC STEP_EL_CONV2 THEN REFL_TAC) in
  let fixes = [ARITH_RULE `0 <= 6 /\ 2 <= 6`;ARITH_RULE `6 < 29 /\ 0 < 2`] in
  RULE_ASSUM_TAC(REWRITE_RULE[word;MAP]) THEN
  REWRITE_TAC[word;MAP] THEN CONV_TAC STEP_EL_CONV2 THEN ASM_SIMP_TAC fixes THEN
  ANTS_TAC THENL [STEP_RANGE_TAC;DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
  SUBGOAL_THEN `nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) (RNewType (cw 8) (cw 9))
          (CONS (HNewType (EL (EL (cw 8) nmap) nms) (cw 9)) ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC(NAT_STEP_OF `RNewType`) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  let cw' = `pl_set cw 29 (1 + 8 * cw 9)` in
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [cw';context] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(fst(EQ_IMP_RULE(SPECL ([`hol_layout:tabdesc list`;`inp:num list`;`bw:num->int64`;`ctl:int64`;
      `nctl:num`;`cfr:int64`;mem;cw';`ctx:hupdate list`;context] @ tl pl_ns_vars @ [`stk:num list`]) TAB_DECLARATION_REL_CONTEXT))) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`bw:num->int64`;`m:int64->byte`;mem;`ctx:hupdate list`;`nms:string list`;
      `tys:(num#num#num)list`;`dbs:(num#num#num)list`;row;`(cw:num->num) 9`] HOL_FLAG_STORAGE_WRITE_TYPE) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];
    REWRITE_TAC[HOL_INV] THEN ASM_SIMP_TAC[pl_set;ARITH_EQ] THEN
    MATCH_MP_TAC PL_DECLARATION_INV THEN
    MAP_EVERY EXISTS_TAC [`cw:num->num`;`ctx:hupdate list`;`RNewType (cw 8) (cw 9)`] THEN
    ASM_SIMP_TAC[pl_set;ARITH_RULE `j <= 6 ==> ~(j = 29)`];
    SIMP_TAC[pl_set;ARITH_RULE `j <= 23 ==> ~(j = 29)`]]);;

let TAB_NEW_CONSTANT_STORE = prove
 (`!inp progs bw ctl nctl budget cfr i m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk.
    progs 9 = put_word /\ 31 < nctl /\ ~(val budget < val used) /\
    tab_layout hol_flag_layout bw ctl nctl cfr /\ hol_flag_storage bw m ctx nms tys /\
    tab_rel hol_tables hol_layout inp bw ctl nctl cfr m
      (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
    hol_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
    cw 8 < LENGTH nmap /\ cw 26 = EL (cw 8) nmap /\ cw 30 = 1 + 8 * EL (cw 9) ymap /\
    holr_live 1 (cw 9) (LENGTH ymap) drops /\ hlookup (hconst_list ctx) (EL (EL (cw 8) nmap) nms) = NONE /\
    drv_sem progs bw ctl budget cfr [EL 7 pl_plan_new_constant] i m used res
    ==> FST res = word 1 /\ SND(SND(SND res)) = used /\
        ?cw' ctx'. tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res)))
              (cw',(ctx',nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
            hol_flag_storage bw (FST(SND(SND res))) ctx' nms tys /\
            hol_inv (cw',(ctx',nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
            (!j. j <= 23 ==> cw' j = cw j) /\
            nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) (RNewConstant (cw 8) (cw 9))
                     (ctx',nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HOL_INV] o check (is_const_app "hol_inv" o concl)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TAB_REL_FRAME o check (is_const_app "tab_rel" o concl)) THEN
  PL_INV_ASM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o MATCH_MP PL_INV_NAT) THEN
  PL_INV_ASM(MP_TAC o SPEC `(cw:num->num) 8` o CONJUNCT1 o MATCH_MP TAB_HOL_MAPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL ([`cw:num->num`] @ pl_ns_vars @ [`stk:num list`;`(cw:num->num) 8`;
    `(cw:num->num) 9`]) PL_NEW_CONSTANT_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ty:holtype` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  let s = `EL 7 pl_plan_new_constant:int64 list` in
  let mem = `FST(SND(SND(res:int64#num#(int64->byte)#int64)))` in
  let row = `EL (cw 8) (nmap:num list)` in
  let context = `CONS (HNewConst (EL (EL (cw 8) nmap) nms) ty) ctx` in
  MP_TAC(SPECL ([`inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;
    `budget:int64`;s;`i:num`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`;
    `cw:num->num`] @ pl_ns_vars @ [`stk:num list`]) TAB_DECLARATION_PUT_DRV) THEN
  let word = prove(`EL 7 pl_plan_new_constant =
      MAP (word:num->int64) [9;36;50;56;56;56;56;56;56;56;26;30;2;1;0;0;0;31]`,
    REWRITE_TAC[pl_plan_new_constant;MAP] THEN CONV_TAC STEP_EL_CONV2 THEN REFL_TAC) in
  let fixes = [ARITH_RULE `1 <= 6 /\ 2 <= 6`;ARITH_RULE `6 < 31 /\ 1 < 2`] in
  RULE_ASSUM_TAC(REWRITE_RULE[word;MAP]) THEN
  REWRITE_TAC[word;MAP] THEN CONV_TAC STEP_EL_CONV2 THEN ASM_SIMP_TAC fixes THEN
  ANTS_TAC THENL [STEP_RANGE_TAC;DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
  let cw' = `pl_set cw 31 (1 + 8 * EL (cw 9) ymap)` in
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [cw';context] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(fst(EQ_IMP_RULE(SPECL ([`hol_layout:tabdesc list`;`inp:num list`;`bw:num->int64`;`ctl:int64`;
      `nctl:num`;`cfr:int64`;mem;cw';`ctx:hupdate list`;context] @ tl pl_ns_vars @ [`stk:num list`]) TAB_DECLARATION_REL_CONTEXT))) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`bw:num->int64`;`m:int64->byte`;mem;`ctx:hupdate list`;`nms:string list`;
      `tys:(num#num#num)list`;`dbs:(num#num#num)list`;row;`EL (cw 9) (ymap:num list)`;`ty:holtype`] HOL_FLAG_STORAGE_WRITE_CONSTANT) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];
    REWRITE_TAC[HOL_INV] THEN ASM_SIMP_TAC[pl_set;ARITH_EQ] THEN
    MATCH_MP_TAC PL_DECLARATION_INV THEN
    MAP_EVERY EXISTS_TAC [`cw:num->num`;`ctx:hupdate list`;`RNewConstant (cw 8) (cw 9)`] THEN
    ASM_SIMP_TAC[pl_set;ARITH_RULE `j <= 6 ==> ~(j = 31)`];
    SIMP_TAC[pl_set;ARITH_RULE `j <= 23 ==> ~(j = 31)`]]);;

(* The declaration plan up to its physical publication step. *)
let DECLARATION_RO_PROFILE def =
  let plan = lhs(concl def) in
  let goal = subst [plan,`P:(int64 list)list`]
   `!progs nctl. pl_progs_ok progs /\ progs 9 = put_word /\ 31 < nctl
       ==> pl_cw_range nctl P /\
           (!st. MEM st P ==> tisa_leaf_wf (progs(val(EL 0 st))) /\ val(EL 17 st) < nctl /\
                              (!r. ~tisa_rw (tisa_decls (progs(val(EL 0 st)))) r))` in
  prove(goal,
    REPEAT GEN_TAC THEN REWRITE_TAC[def;pl_progs_ok] THEN STRIP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[pl_cw_range;MEM] THEN MAP_EVERY X_GEN_TAC [`st:int64 list`;`f:num`] THEN
      ONCE_REWRITE_TAC[IMP_CONJ] THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      REWRITE_TAC[ARITH_RULE `10 <= f /\ f < 18 <=>
        f = 10 \/ f = 11 \/ f = 12 \/ f = 13 \/ f = 14 \/ f = 15 \/ f = 16 \/ f = 17`] THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC STEP_EL_CONV2 THEN ASM_ARITH_TAC;
      X_GEN_TAC `st:int64 list` THEN REWRITE_TAC[MEM] THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      CONV_TAC STEP_EL_CONV2 THEN ASM_REWRITE_TAC(PL_LEAVES_WF @ PL_LEAVES_RW) THEN ASM_ARITH_TAC]);;

let DECLARATION_PREPARE_TAIL constant =
  let plan,read_index,readback,guard,guard_def,guard_driver,decl_name_slot,decl_value_slot,decl_old_slot,decl_flag_slot,field,decl =
    if constant then
      `pl_plan_new_constant`,4,pl_plan_new_constant,`pl_new_constant_guard`,pl_new_constant_guard,
      TAB_NEW_CONSTANT_GUARD_DRIVER,`26`,`27`,`28`,`30`,`1`,`hlookup (hconst_list ctx) (EL (cw 26) nms) = NONE`
    else
      `pl_plan_new_type`,2,pl_plan_new_type,`pl_new_type_guard`,pl_new_type_guard,
      TAB_NEW_TYPE_GUARD_DRIVER,`25`,`9`,`26`,`28`,`0`,`hlookup (htype_list ctx) (EL (cw 25) nms) = NONE` in
  let read = list_mk_comb(`EL:num->(int64 list)list->int64 list`,[mk_small_numeral read_index;plan]) in
  let reads = mk_list([read],`:int64 list`) in
  let prep = list_mk_comb(`APPEND:(int64 list)list->(int64 list)list->(int64 list)list`,[reads;guard]) in
  let state = `(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol):nstate` in
  let result = `res:int64#num#(int64->byte)#int64` and p = `p:int64#num#(int64->byte)#int64` in
  let mem of_result = subst [of_result,result] `FST(SND(SND(res:int64#num#(int64->byte)#int64)))` in
  let actual = prove(mk_eq(read, el read_index (dest_list(rhs(concl readback)))),
                    REWRITE_TAC[readback] THEN CONV_TAC STEP_EL_CONV2 THEN REFL_TAC) in
  let rd_profile = DECLARATION_RO_PROFILE (AP_TERM `\st:int64 list. [st]` actual |> BETA_RULE) in
  let guard_profile = DECLARATION_RO_PROFILE guard_def in
  let vars,template = strip_forall
   `!inp progs bw ctl nctl budget cfr i m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk.
       pl_progs_ok progs /\ progs 9 = put_word /\ 31 < nctl /\ ~(val budget < val used) /\
       tab_layout hol_flag_layout bw ctl nctl cfr /\ hol_flag_storage bw m ctx nms tys /\
       tab_rel hol_tables hol_layout inp bw ctl nctl cfr m
         (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
       cw decl_name_slot < LENGTH nms /\ drv_sem progs bw ctl budget cfr prep i m used res
       ==> ?cw'. tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res)))
                  (cw',(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
               hol_flag_storage bw (FST(SND(SND res))) ctx nms tys /\
               val(SND(SND(SND res))) <= val budget /\
               (!j. j < decl_old_slot ==> cw' j = cw j) /\
               FST res = word (if decl then if cw decl_value_slot < 2 EXP 60 then 1 else 2 else 0) /\
               (FST res = word 1 ==> cw' decl_flag_slot = 1 + 8 * cw decl_value_slot)` in
  let params = [decl_name_slot,`decl_name_slot:num`;decl_value_slot,`decl_value_slot:num`;decl_old_slot,`decl_old_slot:num`;
    decl_flag_slot,`decl_flag_slot:num`;decl,`decl:bool`;prep,`prep:(int64 list)list`] in
  let goal = list_mk_forall(vars,subst params template) in
  if frees goal <> [] then failwith "declaration tail has free variables" else
  prove(goal,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    let admitted = end_itlist CONJ [ASSUME `pl_progs_ok progs`;ASSUME `progs 9 = put_word`;ASSUME `31 < nctl`] in
    MAP_EVERY ASSUME_TAC (CONJUNCTS(MATCH_MP (SPECL [`progs:num->tisa_prog`;`nctl:num`] rd_profile) admitted)) THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS(MATCH_MP (SPECL [`progs:num->tisa_prog`;`nctl:num`] guard_profile) admitted)) THEN
    let pre = [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`] in
    let driver = fst(chop_list 3 pre) in
    let room = [`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`] in
    MP_TAC(SPECL (pre @ [reads;guard;`i:num`;`m:int64->byte`;`used:int64`;result]) DRV_SEM_APPEND) THEN
    ASM_REWRITE_TAC[LENGTH;ARITH_RULE `SUC 0 = 1`] THEN
    DISCH_THEN(X_CHOOSE_THEN p (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "read-then-guard"))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TAB_REL_FRAME o check (is_const_app "tab_rel" o concl)) THEN
    ASSUME_TAC(el 4(CONJUNCTS(REWRITE_RULE[pl_progs_ok] (ASSUME `pl_progs_ok progs`)))) THEN
    MP_TAC(SPECL ([`inp:num list`] @ driver @ [`nctl:num`;`cfr:int64`;`budget:int64`;read;`i:num`;
         `m:int64->byte`;`used:int64`;p;`cw:num->num`] @ pl_ns_vars @ [`stk:num list`]) TAB_DECLARATION_READ_DRV) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[actual]) THEN
    REWRITE_TAC[actual;pl_progs_ok] THEN CONV_TAC STEP_EL_CONV2 THEN
    ASM_SIMP_TAC[ARITH_RULE `0 <= 6 /\ 1 <= 6 /\ 2 <= 6 /\ 0 < 2 /\ 1 < 2 /\ 6 < 26 /\ 6 < 28`] THEN
    ANTS_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN STEP_RANGE_TAC;
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
    USE_THEN "read-then-guard" (ASSUME_TAC o REWRITE_RULE[ASSUME(mk_eq(mk_icomb(`FST:A#B->A`,p),`word 1:int64`));
      ASSUME(mk_eq(mk_icomb(`SND:A#B->B`,mk_icomb(`SND:A#B->B`,mk_icomb(`SND:A#B->B`,p))),`used:int64`))]) THEN
    let value = list_mk_comb(`pl_mw`,[`m:int64->byte`;`bw 36:int64`;
      subst [decl_name_slot,`ns:num`;field,`field:num`] `2 * (cw:num->num) ns + field`]) in
    let cw1 = list_mk_comb(`pl_set`,[`cw:num->num`;decl_old_slot;value]) in
    let keep P i m r = MP_TAC(SPECL ([hd pre] @ room @ [P;i;m;`used:int64`;r;`ctx:hupdate list`;
      `nms:string list`;`tys:(num#num#num)list`]) TAB_DECLARE_KEEP_FLAGS) in
    keep (rand(concl(AP_TERM `\st:int64 list. [st]` actual |> BETA_RULE))) `i:num` `m:int64->byte` p THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    keep guard `i + 1` (mem p) result THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL ([`inp:num list`] @ driver @ [`nctl:num`;`budget:int64`;`cfr:int64`;`i + 1`;mem p;
      `used:int64`;result;cw1;state;`stk:num list`]) guard_driver) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    DISCH_THEN(X_CHOOSE_THEN `cw':num->num` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    let low = subst [decl_old_slot,`decl_old_slot:num`]
      `!j. j < decl_old_slot ==> (cw':num->num) j = cw j` in
    SUBGOAL_THEN low ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `j:num` o
        check (fun th -> is_forall(concl th) && tab_has_const "pl_set" (concl th))) THEN
      ASM_SIMP_TAC[pl_set;ARITH_RULE `j < 26 ==> j < 26 + 1 /\ ~(j = 26)`;
                         ARITH_RULE `j < 28 ==> j < 28 + 1 /\ ~(j = 28)`];
      ALL_TAC] THEN
    EXISTS_TAC `cw':num->num` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`bw:num->int64`;`m:int64->byte`;`ctx:hupdate list`;`nms:string list`;
      `tys:(num#num#num)list`;mk_comb(`cw:num->num`,decl_name_slot)] HOL_DECLARATION_FRESH_WORDS) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN(fun both ->
      let fresh = if constant then CONJUNCT2 both else CONJUNCT1 both in
      let normalize = [fresh;ADD_CLAUSES;pl_set;ARITH_EQ;ARITH_RULE `2 EXP 60 = 1152921504606846976`] in
      RULE_ASSUM_TAC(REWRITE_RULE normalize) THEN
      FIRST_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) = `FST(res:int64#num#(int64->byte)#int64)`
        then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th else failwith "declaration decision") THEN
      ASM_REWRITE_TAC normalize));;

let TAB_NEW_TYPE_TEST = DECLARATION_PREPARE_TAIL false;;
let TAB_NEW_CONSTANT_TEST = DECLARATION_PREPARE_TAIL true;;
