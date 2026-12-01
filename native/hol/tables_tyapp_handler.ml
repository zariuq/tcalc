(* Operand decoding and declaration lookup for TYAPP. *)
needs "native/hol/tables_tyapp_driver.ml";;
needs "native/hol/boot_decl_flags.ml";;
needs "native/hol/reader_ids_tab.ml";;

let pl_tyapp_start = new_definition
 (mk_eq(`pl_tyapp_start:int64 list`, pl_step 3 [] 0 0 [] pl_LS));;

let pl_tyapp_prefix = new_definition
 `pl_tyapp_prefix = APPEND pl_prefix_op0 [pl_ids_next_step; pl_tyapp_start]`;;

let pl_handler_tyapp = new_definition
 `pl_handler_tyapp = APPEND pl_tyapp_prefix (APPEND pl_plan_tyapp pl_inc_cnt)`;;

let TYAPP_FLAGS_CALL = prove
 (`EL 2 pl_plan_tyapp =
      MAP (word:num->int64) [4;36;50;56;56;56;56;56;56;56;25;0;2;0;0;0;0;26]`,
  REWRITE_TAC[pl_plan_tyapp;MAP] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN REFL_TAC);;

let TYAPP_FLAGS_CONTROL_RANGE = prove
 (`!nctl f. 26 < nctl /\ 10 <= f /\ f < 18 ==> val(EL f (EL 2 pl_plan_tyapp)) < nctl`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `f = 10 \/ f = 11 \/ f = 12 \/ f = 13 \/ f = 14 \/ f = 15 \/ f = 16 \/ f = 17` MP_TAC THENL
   [ASM_ARITH_TAC;
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[TYAPP_FLAGS_CALL;MAP] THEN CONV_TAC STEP_EL_CONV2 THEN ASM_ARITH_TAC]);;

let TAB_TYAPP_READ_ARITY = prove
 (`!L bw ctl nctl budget cfr m used cw ctx nms fw t k u.
     tab_layout L bw ctl nctl cfr /\ MEM 36 (tab_slots L) /\ MEM 50 (tab_slots L) /\
     pl_rtab bw 36 50 2 m fw (LENGTH nms) /\ 8 <= val(bw 51) /\ cw 25 < LENGTH nms /\
     (!i. i < LENGTH nms ==> fw i 0 = hol_type_flag (hlookup (htype_list ctx) (EL i nms))) /\
     pl_cwords ctl nctl m cw /\ cw 0 = 0 /\ cw 2 = 2 /\ 26 < nctl /\
     drv_child bw ctl budget cfr (EL 2 pl_plan_tyapp) m used t /\
     tisa_entry_ok row_word t /\ tisa_run row_word t = TStop k u
     ==> k = 1 /\
         val(tisa_fword u 19) = hol_type_flag (hlookup (htype_list ctx) (EL (cw 25) nms))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;
    `EL 2 pl_plan_tyapp:int64 list`;`m:int64->byte`;`used:int64`;`t:tisa_state`;`k:num`;`u:tisa_state`;
    `cw:num->num`;`36`;`50`;`2`;`fw:num->num->num`;`LENGTH(nms:string list)`] TAB_SEM_ROWW) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TYAPP_FLAGS_CONTROL_RANGE] THEN REWRITE_TAC[TYAPP_FLAGS_CALL;MAP] THEN
    CONV_TAC STEP_EL_CONV2 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[TYAPP_FLAGS_CALL;MAP] THEN CONV_TAC STEP_EL_CONV2 THEN
    ASM_SIMP_TAC[pl_roww;ARITH_RULE `0 < 2`]]);;

let TAB_TYAPP_ARITY_FROM_STORAGE = prove
 (`!L bw ctl nctl budget cfr m used cw ctx nms tys t k u.
     tab_layout L bw ctl nctl cfr /\ MEM 36 (tab_slots L) /\ MEM 50 (tab_slots L) /\
     hol_flag_storage bw m ctx nms tys /\ cw 25 < LENGTH nms /\
     pl_cwords ctl nctl m cw /\ cw 0 = 0 /\ cw 2 = 2 /\ 26 < nctl /\
     drv_child bw ctl budget cfr (EL 2 pl_plan_tyapp) m used t /\
     tisa_entry_ok row_word t /\ tisa_run row_word t = TStop k u
     ==> k = 1 /\
         val(tisa_fword u 19) = hol_type_flag (hlookup (htype_list ctx) (EL (cw 25) nms))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let flags = ASSUME `hol_flag_storage bw m ctx nms tys` in
  ASSUME_TAC(MATCH_MP HOL_FLAG_STORAGE_ROWTAB flags) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[hol_flag_storage;hol_decl_flags] flags) THEN
  MP_TAC(SPECL [`L:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;
    `m:int64->byte`;`used:int64`;`cw:num->num`;`ctx:hupdate list`;`nms:string list`;
    `\i w. pl_mw m (bw 36) (2 * i + w)`;`t:tisa_state`;`k:num`;`u:tisa_state`] TAB_TYAPP_READ_ARITY) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];SIMP_TAC[]]);;

let TAB_TYAPP_ARITY_STEP = prove
 (`!inp progs bw ctl nctl budget cfr i m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk.
     progs 4 = row_word /\ 26 < nctl /\ ~(val budget < val used) /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m
       (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     tab_layout hol_flag_layout bw ctl nctl cfr /\ hol_flag_storage bw m ctx nms tys /\ cw 25 < LENGTH nms /\
     drv_sem progs bw ctl budget cfr [EL 2 pl_plan_tyapp] i m used res
     ==> FST res = word 1 /\ FST(SND res) = i + 1 /\ SND(SND(SND res)) = used /\
         tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res)))
           (pl_set cw 26 (hol_type_flag (hlookup (htype_list ctx) (EL (cw 25) nms))),
            (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tab_rel] o check (is_const_app "tab_rel" o concl)) THEN
  STRIP_ASSUME_TAC HOL_FLAG_LAYOUT_SLOTS THEN
  let op = prove(`val(EL 0 (EL 2 pl_plan_tyapp)) = 4`,
    REWRITE_TAC[TYAPP_FLAGS_CALL;MAP] THEN CONV_TAC STEP_EL_CONV2) in
  let pay = prove(`val(EL 17 (EL 2 pl_plan_tyapp)) = 26`,
    REWRITE_TAC[TYAPP_FLAGS_CALL;MAP] THEN CONV_TAC STEP_EL_CONV2) in
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[drv_sem;op] o check (is_const_app "drv_sem" o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:tisa_state` (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "arity-return"))))))) THEN
  SUBGOAL_THEN `cw 0 = 0 /\ cw 2 = 2` STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH];ALL_TAC] THEN
  MP_TAC(SPECL [`hol_flag_layout:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;
    `cfr:int64`;`m:int64->byte`;`used:int64`;`cw:num->num`;`ctx:hupdate list`;`nms:string list`;
    `tys:(num#num#num)list`;`t:tisa_state`;`k:num`;`u:tisa_state`] TAB_TYAPP_ARITY_FROM_STORAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;`EL 2 pl_plan_tyapp:int64 list`;
    `m:int64->byte`;`used:int64`;`t:tisa_state`;`cw:num->num`] PL_CHILD_ARGS) THEN
  ASM_SIMP_TAC[TYAPP_FLAGS_CONTROL_RANGE] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t:tisa_state`;`1`;`u:tisa_state`] PL_ROW_WORD_STATUS) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 < 8`] THEN STRIP_TAC THEN
  USE_THEN "arity-return" (MP_TAC o REWRITE_RULE[ASSUME `tisa_fword u 18 = word 1`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FST;SND] THEN
  let ro = prove(`!r. ~tisa_rw (tisa_decls row_word) r`,
    MATCH_MP_TAC PL_DECLS_RO THEN REWRITE_TAC[ROW_WORD_DECLS;ALL;FST]) in
  MP_TAC(ISPECL [`hol_tables`;`hol_layout:tabdesc list`;`inp:num list`;`bw:num->int64`;`ctl:int64`;
    `nctl:num`;`budget:int64`;`cfr:int64`;`EL 2 pl_plan_tyapp:int64 list`;`m:int64->byte`;`used:int64`;
    `t:tisa_state`;`row_word:tisa_prog`;`1`;`u:tisa_state`;`cw:num->num`;
    `(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol):nstate`;`stk:num list`] TAB_REL_RO_STEP) THEN
  ASM_REWRITE_TAC[ROW_WORD_LEAF_WF;ro;pay;ARITH_RULE `6 < 26`]);;

let pl_tyapp_test_arity =
  let steps = dest_list(rhs(concl pl_plan_tyapp)) in
  new_definition(mk_eq(`pl_tyapp_test_arity:(int64 list)list`,
    mk_list([el 3 steps;el 4 steps],`:int64 list`)));;

let TYAPP_TEST_ARITY_STEPS = prove
 (`pl_tyapp_test_arity = [EL 3 pl_plan_tyapp;EL 4 pl_plan_tyapp]`,
  REWRITE_TAC[pl_tyapp_test_arity;pl_plan_tyapp] THEN CONV_TAC STEP_EL_CONV2);;

let PL_TYAPP_ARITY_GUARD = prove
 (`!inp cw (s:nstate) stk decl i k j cw' s' stk'.
     cw 1 = 1 /\ cw 12 = LENGTH stk /\ cw 26 = hol_type_flag decl /\
     tab_run hol_tables inp pl_tyapp_test_arity i (cw,s,stk) (k,j,(cw',s',stk'))
     ==> k = (if LENGTH stk < 2 EXP 60 then if decl = SOME (LENGTH stk) then 1 else 0 else 2) /\
         s' = s /\ stk' = stk /\ (!p. p <= 26 ==> cw' p = cw p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 3 DISCH_TAC THEN
  REWRITE_TAC[pl_tyapp_test_arity] THEN TAB_RUN_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HOL_TYPE_FLAG_MATCH]) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[HOL_TYPE_FLAG_MATCH] THEN PL_SET_LOW_TAC);;

let TAB_IMPL_TYAPP_TEST_ARITY = prove
 (`!inp progs bw ctl nctl budget cfr.
     pl_progs_ok progs /\ pl_cw_range nctl pl_tyapp_test_arity
     ==> !st. MEM st pl_tyapp_test_arity ==>
         tab_impl (tab_rel hol_tables hol_layout inp bw ctl nctl cfr)
             hol_tables inp progs bw ctl budget cfr st`,
  TAB_PLAN_IMPL_TAC2 pl_tyapp_test_arity);;

let TAB_SAFE_TYAPP_TEST_ARITY = prove
 (`!inp cw (s:nstate) stk. (!j. j <= 6 ==> cw j = j)
     ==> tab_safe hol_tables inp pl_tyapp_test_arity (cw,s,stk)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TAB_SAFE_CONST THEN
  ASM_REWRITE_TAC[hol_tables;FST;SND] THEN
  REWRITE_TAC[pl_tyapp_test_arity;MEM] THEN GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC TAB_REDUCE_CONV);;

let TAB_TYAPP_ARITY_DECISION = prove
 (`!inp progs bw ctl nctl budget cfr i m used res cw (s:nstate) stk decl.
     pl_progs_ok progs /\ pl_cw_range nctl pl_tyapp_test_arity /\ ~(val budget < val used) /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m (cw,s,stk) /\
     cw 12 = LENGTH stk /\ cw 26 = hol_type_flag decl /\
     drv_sem progs bw ctl budget cfr pl_tyapp_test_arity i m used res
     ==> ?cw'. tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res))) (cw',s,stk) /\
         val(SND(SND(SND res))) <= val budget /\ (!p. p <= 26 ==> cw' p = cw p) /\
         FST res = word (if LENGTH stk < 2 EXP 60 then if decl = SOME (LENGTH stk) then 1 else 0 else 2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tab_rel] o check (is_const_app "tab_rel" o concl)) THEN
  MP_TAC(ISPECL [`tab_rel hol_tables hol_layout inp bw ctl nctl cfr`;`hol_tables`;
    `inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `pl_tyapp_test_arity`;`i:num`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`;
    `(cw,s,stk):pstate`] TAB_DRV_BRIDGE) THEN
  ASM_SIMP_TAC[TAB_IMPL_TYAPP_TEST_ARITY;TAB_SAFE_TYAPP_TEST_ARITY] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `post:pstate`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
  MP_TAC(SPEC `post:pstate`
    (prove(`!p:pstate. ?c ns st. p = (c,ns,st)`,REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]))) THEN
  DISCH_THEN(X_CHOOSE_THEN `cw':num->num` (X_CHOOSE_THEN `s':nstate`
    (X_CHOOSE_THEN `stk':num list` SUBST_ALL_TAC))) THEN
  MP_TAC(SPECL [`inp:num list`;`cw:num->num`;`s:nstate`;`stk:num list`;`decl:num option`;`i:num`;
                `k:num`;`j:num`;`cw':num->num`;`s':nstate`;`stk':num list`] PL_TYAPP_ARITY_GUARD) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= 6`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST_ALL_TAC
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
  EXISTS_TAC `cw':num->num` THEN ASM_REWRITE_TAC[GSYM NOT_LT]);;

let pl_tyapp_check_arity = new_definition
 `pl_tyapp_check_arity = CONS (EL 2 pl_plan_tyapp) pl_tyapp_test_arity`;;

let TAB_TYAPP_CHECK_ARITY = prove
 (`!inp progs bw ctl nctl budget cfr i m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk.
     pl_progs_ok progs /\ pl_cw_range nctl pl_tyapp_test_arity /\ 26 < nctl /\ ~(val budget < val used) /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m
       (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     tab_layout hol_flag_layout bw ctl nctl cfr /\ hol_flag_storage bw m ctx nms tys /\
     cw 25 < LENGTH nms /\ cw 12 = LENGTH stk /\
     drv_sem progs bw ctl budget cfr pl_tyapp_check_arity i m used res
     ==> ?cw'. tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res)))
           (cw',(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
         val(SND(SND(SND res))) <= val budget /\ (!p. p <= 25 ==> cw' p = cw p) /\
         FST res = word (if LENGTH stk < 2 EXP 60 then
           if hlookup (htype_list ctx) (EL (cw 25) nms) = SOME (LENGTH stk) then 1 else 0 else 2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[pl_progs_ok] o check (is_const_app "pl_progs_ok" o concl)) THEN
  let args = [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`] in
  let driver = [`i:num`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`] in
  MP_TAC(REWRITE_RULE[APPEND;GSYM pl_tyapp_check_arity;LENGTH;ADD1;ADD_CLAUSES]
    (SPECL (args @ [`[EL 2 pl_plan_tyapp]`;`pl_tyapp_test_arity`] @ driver) DRV_SEM_APPEND)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int64#num#(int64->byte)#int64`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "arity-check"))) THEN
  MP_TAC(SPECL ([`inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;
    `budget:int64`;`cfr:int64`;`i:num`;`m:int64->byte`;`used:int64`;`r:int64#num#(int64->byte)#int64`;
    `cw:num->num`] @ pl_ns_vars @ [`stk:num list`]) TAB_TYAPP_ARITY_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  USE_THEN "arity-check" (ASSUME_TAC o REWRITE_RULE[ASSUME `FST(r:int64#num#(int64->byte)#int64) = word 1`;
    ASSUME `SND(SND(SND(r:int64#num#(int64->byte)#int64))) = used`]) THEN
  let fields = prove(`!cw v. pl_set cw 26 v 12 = cw 12 /\ pl_set cw 26 v 26 = v /\
       (!p. p <= 25 ==> pl_set cw 26 v p = cw p)`,
    SIMP_TAC[pl_set;ARITH_RULE `~(12 = 26) /\ (p <= 25 ==> ~(p = 26))`]) in
  MP_TAC(SPECL [`inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;
    `budget:int64`;`cfr:int64`;`i + 1`;`FST(SND(SND(r:int64#num#(int64->byte)#int64)))`;
    `used:int64`;`res:int64#num#(int64->byte)#int64`;
    `pl_set cw 26 (hol_type_flag (hlookup (htype_list ctx) (EL (cw 25) nms)))`;
    `(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol):nstate`;`stk:num list`;
    `hlookup (htype_list ctx) (EL (cw 25) nms):num option`] TAB_TYAPP_ARITY_DECISION) THEN
  ASM_REWRITE_TAC[fields] THEN
  DISCH_THEN(X_CHOOSE_THEN `cw':num->num` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  EXISTS_TAC `cw':num->num` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[fields;ARITH_RULE `p <= 25 ==> p <= 26`]);;

let pl_tyapp_after_name = new_definition
 `pl_tyapp_after_name = APPEND pl_tyapp_check_arity (CONS (EL 5 pl_plan_tyapp) pl_tyapp_finish)`;;

let TAB_TYAPP_AFTER_NAME = prove
 (`!inp progs bw ctl nctl budget cfr i m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk.
     pl_progs_ok progs /\ progs 11 = ty_list /\ pl_cw_range nctl pl_tyapp_test_arity /\
     pl_cw_range nctl pl_tyapp_finish /\ 29 < nctl /\ ~(val budget < val used) /\
     pl_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m
       (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     tab_layout hol_flag_layout bw ctl nctl cfr /\ hol_flag_storage bw m ctx nms tys /\
     cw 8 < LENGTH nmap /\ cw 25 = EL (cw 8) nmap /\ cw 12 = LENGTH stk /\ cw 13 = 0 /\
     drv_sem progs bw ctl budget cfr pl_tyapp_after_name i m used res
     ==> ?cw' ns'.
          tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res))) (cw',ns',stk) /\
          pl_grows (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) ns' /\
          val(SND(SND(SND res))) <= val budget /\ (!j. j <= 6 ==> cw' j = cw j) /\
          (FST res = word 0 <=> LENGTH stk < 2 EXP 60 /\
             (~(hlookup (htype_list ctx) (EL (cw 25) nms) = SOME (LENGTH stk)) \/
              ~ALL (\y. holr_live 1 y (LENGTH ymap) drops) stk)) /\
          (FST res = word 1 ==> nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol)
              (RTyApp (cw 8) stk) ns' /\ pl_inv (cw',ns',stk))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  PL_INV_ASM(fun inv ->
    let bounds = CONJUNCT1(MATCH_MP TAB_HOL_MAPS inv) in
    let live = ASSUME `(cw:num->num) 8 < LENGTH(nmap:num list)` in
    ASSUME_TAC(REWRITE_RULE[GSYM (ASSUME `(cw:num->num) 25 = EL (cw 8) (nmap:num list)`)]
      (CONJUNCT1(MP (SPEC `(cw:num->num) 8` bounds) live)))) THEN
  SUBGOAL_THEN `26 < nctl` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  let check_len = prove(`LENGTH pl_tyapp_check_arity = 3`,
    REWRITE_TAC[pl_tyapp_check_arity;pl_tyapp_test_arity;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV) in
  MP_TAC(SPECL [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `pl_tyapp_check_arity`;`CONS (EL 5 pl_plan_tyapp) pl_tyapp_finish`;`i:num`;`m:int64->byte`;
    `used:int64`;`res:int64#num#(int64->byte)#int64`] DRV_SEM_APPEND) THEN
  ASM_REWRITE_TAC[GSYM pl_tyapp_after_name;check_len] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int64#num#(int64->byte)#int64`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "apply-or-stop"))) THEN
  MP_TAC(SPECL ([`inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;
    `budget:int64`;`cfr:int64`;`i:num`;`m:int64->byte`;`used:int64`;`r:int64#num#(int64->byte)#int64`;
    `cw:num->num`] @ pl_ns_vars @ [`stk:num list`]) TAB_TYAPP_CHECK_ARITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `checked:num->num`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  let fields = ASSUME `!p. p <= 25 ==> (checked:num->num) p = cw p` in
  let preserves p = ASSUME_TAC(MP (SPEC p fields) (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<=):num->num->bool` p `25`)))) in
  MAP_EVERY preserves [`8`;`12`;`13`;`25`] THEN
  SUBGOAL_THEN `!j. j <= 6 ==> (checked:num->num) j = cw j` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `j <= 6 ==> j <= 25`];ALL_TAC] THEN
  let status = ASSUME
   `FST(r:int64#num#(int64->byte)#int64) = word (if LENGTH(stk:num list) < 2 EXP 60 then
      if hlookup (htype_list ctx) (EL (EL ((cw:num->num) 8) nmap) nms) = SOME (LENGTH stk) then 1 else 0 else 2)` in
  let follow = USE_THEN "apply-or-stop" (MP_TAC o REWRITE_RULE[status]) in
  let stopped = prove(`~(word 0:int64 = word 1)`,CONV_TAC WORD_REDUCE_CONV) in
  ASM_CASES_TAC `LENGTH(stk:num list) < 2 EXP 60` THENL
   [ALL_TAC;
    follow THEN
    ASM_REWRITE_TAC[WORD_SMALL_NE] THEN DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC [`checked:num->num`;`(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol):nstate`] THEN
    ASM_REWRITE_TAC[PL_GROWS_REFL;WORD_SMALL_NE]] THEN
  ASM_CASES_TAC `hlookup (htype_list ctx) (EL (EL ((cw:num->num) 8) nmap) nms) = SOME (LENGTH (stk:num list))` THENL
   [ALL_TAC;
    follow THEN
    ASM_REWRITE_TAC[stopped] THEN DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC [`checked:num->num`;`(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol):nstate`] THEN
    ASM_REWRITE_TAC[PL_GROWS_REFL;stopped]] THEN
  follow THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `pl_inv (checked,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk)` ASSUME_TAC THENL
   [MATCH_MP_TAC PL_INV_CW THEN EXISTS_TAC `cw:num->num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL ([`inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;
    `budget:int64`;`cfr:int64`;`i + 3`;`FST(SND(SND(r:int64#num#(int64->byte)#int64)))`;
    `SND(SND(SND(r:int64#num#(int64->byte)#int64)))`;`res:int64#num#(int64->byte)#int64`;
    `checked:num->num`] @ pl_ns_vars @ [`stk:num list`]) TAB_TYAPP_TAIL_DRIVER) THEN
  ASM_REWRITE_TAC[NOT_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `cw':num->num` (X_CHOOSE_THEN `ns':nstate`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`cw':num->num`;`ns':nstate`] THEN ASM_SIMP_TAC[]);;

let pl_tyapp_lookup_name =
  let steps = dest_list(rhs(concl pl_plan_tyapp)) in
  new_definition(mk_eq(`pl_tyapp_lookup_name:(int64 list)list`,
    mk_list([el 0 steps;el 1 steps],`:int64 list`)));;

let TYAPP_PLAN_NAME_AND_APPLY = prove
 (`pl_plan_tyapp = APPEND pl_tyapp_lookup_name pl_tyapp_after_name`,
  REWRITE_TAC[pl_plan_tyapp;pl_tyapp_lookup_name;pl_tyapp_after_name;
              pl_tyapp_check_arity;pl_tyapp_test_arity;pl_tyapp_finish;APPEND] THEN
  CONV_TAC STEP_EL_CONV2);;

let PL_TYAPP_NAME_LOOKUP = prove
 (`!inp cw ctx nms tys ntms dbs ths nmap ymap drops pol stk i k j cw' ns' stk'.
     cw 0 = 0 /\ cw 1 = 1 /\
     tab_run hol_tables inp pl_tyapp_lookup_name i (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk)
       (k,j,(cw',ns',stk'))
     ==> k = (if holr_live 0 (cw 8) (LENGTH nmap) drops then 1 else 0) /\
         ns' = (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) /\ stk' = stk /\
         (!p. p <= 23 ==> cw' p = cw p) /\
         (k = 1 ==> cw' 25 = EL (cw 8) nmap)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 2 DISCH_TAC THEN
  REWRITE_TAC[pl_tyapp_lookup_name] THEN TAB_RUN_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[holr_live]) THEN
  ASM_REWRITE_TAC[holr_live;pl_set;ARITH_EQ] THEN PL_SET_LOW_TAC);;

let TAB_IMPL_TYAPP_NAME_LOOKUP = prove
 (`!inp progs bw ctl nctl budget cfr.
     pl_progs_ok progs /\ pl_cw_range nctl pl_tyapp_lookup_name
     ==> !st. MEM st pl_tyapp_lookup_name ==>
         tab_impl (tab_rel hol_tables hol_layout inp bw ctl nctl cfr)
             hol_tables inp progs bw ctl budget cfr st`,
  TAB_PLAN_IMPL_TAC2 pl_tyapp_lookup_name);;

let TAB_SAFE_TYAPP_NAME_LOOKUP = prove
 (`!inp cw (s:nstate) stk. (!j. j <= 6 ==> cw j = j)
     ==> tab_safe hol_tables inp pl_tyapp_lookup_name (cw,s,stk)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TAB_SAFE_CONST THEN
  ASM_REWRITE_TAC[hol_tables;FST;SND] THEN
  REWRITE_TAC[pl_tyapp_lookup_name;MEM] THEN GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC TAB_REDUCE_CONV);;

let TAB_TYAPP_NAME_DRIVER = prove
 (`!inp progs bw ctl nctl budget cfr i m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk.
     pl_progs_ok progs /\ pl_cw_range nctl pl_tyapp_lookup_name /\ ~(val budget < val used) /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m
       (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     drv_sem progs bw ctl budget cfr pl_tyapp_lookup_name i m used res
     ==> ?cw'. tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res)))
           (cw',(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
         val(SND(SND(SND res))) <= val budget /\ (!p. p <= 23 ==> cw' p = cw p) /\
         FST res = word (if holr_live 0 (cw 8) (LENGTH nmap) drops then 1 else 0) /\
         (FST res = word 1 ==> cw' 25 = EL (cw 8) nmap)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tab_rel] o check (is_const_app "tab_rel" o concl)) THEN
  MP_TAC(ISPECL [`tab_rel hol_tables hol_layout inp bw ctl nctl cfr`;`hol_tables`;
    `inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `pl_tyapp_lookup_name`;`i:num`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`;
    `(cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk):pstate`] TAB_DRV_BRIDGE) THEN
  ASM_SIMP_TAC[TAB_IMPL_TYAPP_NAME_LOOKUP;TAB_SAFE_TYAPP_NAME_LOOKUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `post:pstate`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
  MP_TAC(SPEC `post:pstate`
    (prove(`!p:pstate. ?c ns st. p = (c,ns,st)`,REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]))) THEN
  DISCH_THEN(X_CHOOSE_THEN `cw':num->num` (X_CHOOSE_THEN `ns':nstate`
    (X_CHOOSE_THEN `stk':num list` SUBST_ALL_TAC))) THEN
  MP_TAC(SPECL ([`inp:num list`;`cw:num->num`] @ pl_ns_vars @ [`stk:num list`;`i:num`;`k:num`;`j:num`;
    `cw':num->num`;`ns':nstate`;`stk':num list`]) PL_TYAPP_NAME_LOOKUP) THEN
  ASM_SIMP_TAC[ARITH_RULE `0 <= 6 /\ 1 <= 6`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST_ALL_TAC
    (CONJUNCTS_THEN2 SUBST_ALL_TAC (CONJUNCTS_THEN ASSUME_TAC)))) THEN
  let live = `holr_live 0 ((cw:num->num) 8) (LENGTH(nmap:num list)) drops` in
  let code = ASSUME `k = (if holr_live 0 ((cw:num->num) 8) (LENGTH(nmap:num list)) drops then 1 else 0)` in
  let stopped = prove(`~(word 0:int64 = word 1)`,CONV_TAC WORD_REDUCE_CONV) in
  ASM_CASES_TAC live THENL
   [SUBST_ALL_TAC(REWRITE_RULE[ASSUME live] code);
    SUBST_ALL_TAC(REWRITE_RULE[ASSUME(mk_neg live)] code)] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_EQ]) THEN EXISTS_TAC `cw':num->num` THEN
  ASM_REWRITE_TAC[GSYM NOT_LT;stopped]);;

(* Lift the driver frame to a described slot excluded by every writable binding. *)
let TAB_PLAN_KEEPS_SLOT = prove
 (`!L progs bw ctl nctl budget cfr plan i m used res j.
     tab_layout L bw ctl nctl cfr /\ MEM j (tab_slots L) /\
     drv_sem progs bw ctl budget cfr plan i m used res /\
     (!st. MEM st plan ==> tisa_leaf_wf (progs (val(EL 0 st))) /\ val(EL 17 st) < nctl) /\
     (!st r. MEM st plan /\ tisa_rw (tisa_decls (progs (val(EL 0 st)))) r ==>
            MEM (val(EL (1 + r) st)) (tab_slots L) /\ ~(val(EL (1 + r) st) = j))
     ==> !a. drv_in a (bw j) (val(bw(j + 1))) ==> FST(SND(SND res)) a = m a`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let layout = ASSUME `tab_layout L bw ctl nctl cfr` in
  STRIP_ASSUME_TAC(REWRITE_RULE[tab_layout] layout) THEN
  X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;
    `plan:(int64 list)list`;`i:num`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`] DRV_SEM_KEEPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o SPEC `a:int64`) THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC DRV_IN_NOT_STACK THEN
    MAP_EVERY EXISTS_TAC [`bw(j:num):int64`;`val(bw(j + 1):int64)`] THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`st:int64 list`;`r:num`] THEN
    DISCH_THEN(fun enabled -> FIRST_ASSUM(fun th ->
      let statement = concl th in
      if is_forall statement && tab_has_const "tisa_rw" statement && tab_has_const "tab_slots" statement
      then STRIP_ASSUME_TAC(MP (SPECL [`st:int64 list`;`r:num`] th) enabled)
      else failwith "writable bindings")) THEN REWRITE_TAC[drv_base;drv_len] THEN
    ASSUME_TAC(ONCE_REWRITE_RULE[EQ_SYM_EQ] (ASSUME `~(val(EL (1 + r) (st:int64 list)) = j)`)) THEN
    MATCH_MP_TAC DRV_APART_IN THEN
    MAP_EVERY EXISTS_TAC [`bw(j:num):int64`;`val(bw(j + 1):int64)`] THEN ASM_REWRITE_TAC[] THEN
    DISJ1_TAC THEN FIRST_ASSUM(fun th ->
      let statement = concl th in
      if length(fst(strip_forall statement)) = 2 && tab_has_const "drv_apart" statement then
        ACCEPT_TAC(MP (SPECL [`j:num`;`val(EL (1 + r) (st:int64 list))`] th)
          (CONJ (ASSUME `MEM j (tab_slots L)`)
            (CONJ (ASSUME `MEM (val(EL (1 + r) (st:int64 list))) (tab_slots L)`)
                  (ASSUME `~(j = val(EL (1 + r) (st:int64 list)))`))))
      else failwith "apart table slots");
    X_GEN_TAC `st:int64 list` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`L:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;`j:num`;
       `val(EL 17 (st:int64 list))`;`a:int64`] TAB_SLOT_ADDR) THEN ASM_SIMP_TAC[]]);;

let TYAPP_NAME_EXECUTION = prove
 (`!progs nctl st. pl_progs_ok progs /\ pl_cw_range nctl pl_tyapp_lookup_name /\
     MEM st pl_tyapp_lookup_name
     ==> tisa_leaf_wf (progs(val(EL 0 st))) /\ val(EL 17 st) < nctl /\
         (!r. ~tisa_rw (tisa_decls (progs(val(EL 0 st)))) r)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[pl_progs_ok] o check (is_const_app "pl_progs_ok" o concl)) THEN
  let limits = REWRITE_RULE[pl_cw_range] (ASSUME `pl_cw_range nctl pl_tyapp_lookup_name`) in
  let member = ASSUME `MEM (st:int64 list) pl_tyapp_lookup_name` in
  ASSUME_TAC(MP (SPECL [`st:int64 list`;`17`] limits)
    (CONJ member (ARITH_RULE `10 <= 17 /\ 17 < 18`))) THEN
  MP_TAC(REWRITE_RULE[pl_tyapp_lookup_name;MEM] member) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  CONV_TAC STEP_EL_CONV2 THEN
  RULE_ASSUM_TAC(CONV_RULE STEP_EL_CONV2) THEN
  ASM_REWRITE_TAC[LIVE_LEAF_WF;ROW_WORD_LEAF_WF] THEN MATCH_MP_TAC PL_DECLS_RO THEN
  REWRITE_TAC[LIVE_DECLS;ROW_WORD_DECLS;ALL;FST]);;

let TAB_TYAPP_NAME_FLAGS = prove
 (`!progs bw ctl nctl budget cfr i m used res ctx nms tys.
     pl_progs_ok progs /\ pl_cw_range nctl pl_tyapp_lookup_name /\ tab_layout hol_flag_layout bw ctl nctl cfr /\
     hol_flag_storage bw m ctx nms tys /\ drv_sem progs bw ctl budget cfr pl_tyapp_lookup_name i m used res
     ==> hol_flag_storage bw (FST(SND(SND res))) ctx nms tys`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STRIP_ASSUME_TAC HOL_FLAG_LAYOUT_SLOTS THEN
  let profile = MP (SPECL [`progs:num->tisa_prog`;`nctl:num`;`st:int64 list`] TYAPP_NAME_EXECUTION)
    (CONJ (ASSUME `pl_progs_ok progs`)
      (CONJ (ASSUME `pl_cw_range nctl pl_tyapp_lookup_name`) (ASSUME `MEM (st:int64 list) pl_tyapp_lookup_name`))) in
  let keep j =
    MP_TAC(CONV_RULE NUM_REDUCE_CONV (SPECL [`hol_flag_layout:tabdesc list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;
      `nctl:num`;`budget:int64`;`cfr:int64`;`pl_tyapp_lookup_name`;`i:num`;`m:int64->byte`;
      `used:int64`;`res:int64#num#(int64->byte)#int64`;j] TAB_PLAN_KEEPS_SLOT)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `st:int64 list` THEN DISCH_TAC THEN
        ACCEPT_TAC(CONJ (CONJUNCT1 profile) (CONJUNCT1(CONJUNCT2 profile)));
        MAP_EVERY X_GEN_TAC [`st:int64 list`;`r:num`] THEN STRIP_TAC THEN
        let no_write = SPEC `r:num` (CONJUNCT2(CONJUNCT2 profile)) in
        CONTR_TAC(MP (NOT_ELIM no_write) (ASSUME `tisa_rw (tisa_decls (progs(val(EL 0 (st:int64 list))))) r`))];
      DISCH_THEN ACCEPT_TAC] in
  MP_TAC(REWRITE_RULE[APPEND_NIL] (SPECL [`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;`m:int64->byte`;
    `FST(SND(SND(res:int64#num#(int64->byte)#int64)))`;`ctx:hupdate list`;`nms:string list`;
    `tys:(num#num#num)list`;`[]:(num#num#num)list`] HOL_FLAG_STORAGE_EXTEND_TYPES)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [keep `36`;keep `50`];
    DISCH_THEN ACCEPT_TAC]);;

let TAB_TYAPP_PLAN_DRIVER = prove
 (`!inp progs bw ctl nctl budget cfr i m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk.
     pl_progs_ok progs /\ progs 11 = ty_list /\ pl_cw_range nctl pl_tyapp_lookup_name /\
     pl_cw_range nctl pl_tyapp_test_arity /\ pl_cw_range nctl pl_tyapp_finish /\
     29 < nctl /\ ~(val budget < val used) /\ cw 12 = LENGTH stk /\ cw 13 = 0 /\
     pl_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m
       (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     tab_layout hol_flag_layout bw ctl nctl cfr /\ hol_flag_storage bw m ctx nms tys /\
     drv_sem progs bw ctl budget cfr pl_plan_tyapp i m used res
     ==> ?cw' ns'.
          tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res))) (cw',ns',stk) /\
          pl_grows (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) ns' /\
          val(SND(SND(SND res))) <= val budget /\ (!j. j <= 6 ==> cw' j = cw j) /\
          (FST res = word 0 <=> ~holr_live 0 (cw 8) (LENGTH nmap) drops \/
             LENGTH stk < 2 EXP 60 /\
             (~(hlookup (htype_list ctx) (EL (EL (cw 8) nmap) nms) = SOME (LENGTH stk)) \/
              ~ALL (\y. holr_live 1 y (LENGTH ymap) drops) stk)) /\
          (FST res = word 1 ==> nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol)
              (RTyApp (cw 8) stk) ns' /\ pl_inv (cw',ns',stk))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let lookup_len = prove(`LENGTH pl_tyapp_lookup_name = 2`,
    REWRITE_TAC[pl_tyapp_lookup_name;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV) in
  MP_TAC(SPECL [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `pl_tyapp_lookup_name`;`pl_tyapp_after_name`;`i:num`;`m:int64->byte`;
    `used:int64`;`res:int64#num#(int64->byte)#int64`] DRV_SEM_APPEND) THEN
  ASM_REWRITE_TAC[GSYM TYAPP_PLAN_NAME_AND_APPLY;lookup_len] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int64#num#(int64->byte)#int64`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "name-or-stop"))) THEN
  let name_call = [`inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;
    `budget:int64`;`cfr:int64`;`i:num`;`m:int64->byte`;`used:int64`;`r:int64#num#(int64->byte)#int64`] in
  MP_TAC(SPECL (name_call @ [`cw:num->num`] @ pl_ns_vars @ [`stk:num list`]) TAB_TYAPP_NAME_DRIVER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `named:num->num`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  let fields = ASSUME `!p. p <= 23 ==> (named:num->num) p = cw p` in
  let preserves p = ASSUME_TAC(MP (SPEC p fields) (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<=):num->num->bool` p `23`)))) in
  MAP_EVERY preserves [`8`;`12`;`13`] THEN
  SUBGOAL_THEN `!j. j <= 6 ==> (named:num->num) j = cw j` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `j <= 6 ==> j <= 23`];ALL_TAC] THEN
  let live = `holr_live 0 ((cw:num->num) 8) (LENGTH(nmap:num list)) drops` in
  let status = ASSUME `FST(r:int64#num#(int64->byte)#int64) = word
    (if holr_live 0 ((cw:num->num) 8) (LENGTH(nmap:num list)) drops then 1 else 0)` in
  let follow = USE_THEN "name-or-stop" (MP_TAC o REWRITE_RULE[status]) in
  let stopped = prove(`~(word 0:int64 = word 1)`,CONV_TAC WORD_REDUCE_CONV) in
  ASM_CASES_TAC live THENL
   [ALL_TAC;
    follow THEN ASM_REWRITE_TAC[stopped] THEN DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC [`named:num->num`;`(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol):nstate`] THEN
    ASM_REWRITE_TAC[PL_GROWS_REFL;stopped]] THEN
  follow THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL (tl name_call @ [`ctx:hupdate list`;`nms:string list`;`tys:(num#num#num)list`]) TAB_TYAPP_NAME_FLAGS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `pl_inv (named,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk)` ASSUME_TAC THENL
   [MATCH_MP_TAC PL_INV_CW THEN EXISTS_TAC `cw:num->num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `named 25 = EL ((cw:num->num) 8) (nmap:num list) /\ cw 8 < LENGTH nmap` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN MP_TAC(ASSUME live) THEN SIMP_TAC[holr_live];ALL_TAC] THEN
  MP_TAC(SPECL ([`inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;
    `budget:int64`;`cfr:int64`;`i + 2`;`FST(SND(SND(r:int64#num#(int64->byte)#int64)))`;
    `SND(SND(SND(r:int64#num#(int64->byte)#int64)))`;`res:int64#num#(int64->byte)#int64`;
    `named:num->num`] @ pl_ns_vars @ [`stk:num list`]) TAB_TYAPP_AFTER_NAME) THEN
  ASM_REWRITE_TAC[NOT_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `cw':num->num` (X_CHOOSE_THEN `ns':nstate`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`cw':num->num`;`ns':nstate`] THEN ASM_SIMP_TAC[]);;
