needs "native/hol/declaration_records.ml";;

let DECLARATION_HANDLER constant =
  let name,plan,body,profile,plan_def,record =
    if constant then "pl_handler_new_constant",`pl_plan_new_constant`,TAB_NEW_CONSTANT_BODY,
      NEW_CONSTANT_DRIVER_PROFILE,pl_plan_new_constant,`RNewConstant:num->num->holr_record`
    else "pl_handler_new_type",`pl_plan_new_type`,TAB_NEW_TYPE_BODY,
      NEW_TYPE_DRIVER_PROFILE,pl_plan_new_type,`RNewType:num->num->holr_record` in
  let append p q = list_mk_comb(`APPEND:(int64 list)list->(int64 list)list->(int64 list)list`,[p;q]) in
  let count = `pl_inc_cnt:(int64 list)list` and prefix = `pl_prefix_op01:(int64 list)list` in
  let code = append prefix (append plan count) in
  let handler = mk_var(name,`: (int64 list)list`) in
  let def = new_definition(mk_eq(handler,code)) in
  let handler = lhs(concl def) in
  let vars, template = strip_forall
   `!inp progs bw ctl nctl budget cfr m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk c.
      pl_progs_ok progs /\ rd_progs_ok progs /\ progs 9 = put_word /\ progs 32 = inc /\
      31 < nctl /\ ~(val budget < val used) /\
      tab_layout hol_flag_layout bw ctl nctl cfr /\ rd_tab_apart hol_flag_layout bw /\
      hol_flag_storage bw m ctx nms tys /\ rd_rel bw ctl nctl cfr m inp c /\
      tab_rel hol_tables hol_layout inp bw ctl nctl cfr m (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
      hol_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
      drv_sem progs bw ctl budget cfr decl_handler 0 m used res
      ==> ?cw' ctx'. tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res)))
                     (cw',(ctx',nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
           hol_flag_storage bw (FST(SND(SND res))) ctx' nms tys /\
           hol_inv (cw',(ctx',nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
           val(SND(SND(SND res))) <= val budget /\
           (ctx' = ctx \/ cw 20 = 1 /\ ?n a rest.
              rd_from inp c = APPEND (APPEND (leb_enc n) (leb_enc a)) rest /\
              nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) (decl_record n a)
                (ctx',nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol)) /\
           (FST res = word 1 ==> cw 20 = 1 /\ cw' 17 = cw 17 + 1 /\
             (!j. 18 <= j /\ j < 24 ==> cw' j = cw j) /\ ?n a rest.
              rd_from inp c = APPEND (APPEND (leb_enc n) (leb_enc a)) rest /\
              rd_rel bw ctl nctl cfr (FST(SND(SND res))) inp (c + LENGTH(APPEND (leb_enc n) (leb_enc a))) /\
              nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) (decl_record n a)
                (ctx',nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol))` in
  let target = list_mk_forall(vars,subst [handler,`decl_handler:(int64 list)list`;
    record,`decl_record:num->num->holr_record`] template) in
  let result = `res:int64#num#(int64->byte)#int64` and p = `p:int64#num#(int64->byte)#int64`
  and q = `q:int64#num#(int64->byte)#int64` in
  let mem r = subst [r,result] `FST(SND(SND(res:int64#num#(int64->byte)#int64)))`
  and receipt r = subst [r,result] `SND(SND(SND(res:int64#num#(int64->byte)#int64)))`
  and fired r = subst [r,result] `FST(res:int64#num#(int64->byte)#int64) = word 1` in
  let base = [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`] in
  let host = `inp:num list` :: base in
  let drv = filter (fun t -> t <> `nctl:num`) base in
  let state' = `(ctx',nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol):nstate` in
  let body_length = prove(mk_eq(mk_comb(`LENGTH:(int64 list)list->num`,plan),mk_small_numeral(if constant then 8 else 6)),
    REWRITE_TAC[plan_def;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV) in
  if frees target <> [] then failwith "declaration handler has free variables" else
  let theorem = prove(target,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASSUME_TAC(el 3(CONJUNCTS(REWRITE_RULE[pl_progs_ok] (ASSUME `pl_progs_ok progs`)))) THEN
    ASSUME_TAC(MATCH_MP (ARITH_RULE `31 < n ==> 24 < n`) (ASSUME `31 < nctl`)) THEN
    ASSUME_TAC(MATCH_MP (ARITH_RULE `31 < n ==> 17 < n`) (ASSUME `31 < nctl`)) THEN
    let len = prove(`LENGTH pl_prefix_op01 = 3`,
      REWRITE_TAC[pl_prefix_op01;pl_prefix_op0;APPEND;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV) in
    MP_TAC(SPECL (drv @ [prefix;append plan count;`0`;`m:int64->byte`;`used:int64`;result]) DRV_SEM_APPEND) THEN
    ASM_REWRITE_TAC[GSYM def;len;ADD_CLAUSES] THEN
    DISCH_THEN(X_CHOOSE_THEN p (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "after-decoding"))) THEN
    MP_TAC(SPECL (host @ [`0`;`m:int64->byte`;`used:int64`;p;`cw:num->num`] @ pl_ns_vars @ [`stk:num list`;`c:num`]) TAB_DECLARE_PREFIX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `cw1:num->num` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "decoded")))))) THEN
    ASM_CASES_TAC (fired p) THENL
     [ALL_TAC;
      USE_THEN "after-decoding" (SUBST1_TAC o REWRITE_RULE[ASSUME(mk_neg(fired p))]) THEN
      MAP_EVERY EXISTS_TAC [`cw1:num->num`;`ctx:hupdate list`] THEN ASM_REWRITE_TAC[GSYM NOT_LT]] THEN
    USE_THEN "after-decoding" (ASSUME_TAC o REWRITE_RULE[ASSUME(fired p);
      ASSUME(mk_eq(receipt p,`used:int64`))]) THEN
    USE_THEN "decoded" (fun th -> let ok = MP th (ASSUME(fired p)) in
      ASSUME_TAC(CONJUNCT1 ok) THEN X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `a:num`
        (X_CHOOSE_THEN `rest:num list` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) (CONJUNCT2 ok)) THEN
    let cursor = `c + LENGTH(APPEND (leb_enc n) (leb_enc a))` in
    MP_TAC(SPECL (drv @ [plan;count;`3`;mem p;`used:int64`;result]) DRV_SEM_APPEND) THEN
    ASM_REWRITE_TAC[body_length] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN DISCH_THEN(X_CHOOSE_THEN q
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "after-body"))) THEN
    MP_TAC(SPECL (host @ [`3`;mem p;`used:int64`;q;`cw1:num->num`] @ pl_ns_vars @ [`stk:num list`]) body) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `cw2:num->num` (X_CHOOSE_THEN `ctx':hupdate list`
       (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
    ASM_CASES_TAC (fired q) THENL
     [ALL_TAC;
      USE_THEN "after-body" (SUBST1_TAC o REWRITE_RULE[ASSUME(mk_neg(fired q))]) THEN
      FIRST_ASSUM(ASSUME_TAC o C MATCH_MP (ASSUME(mk_neg(fired q))) o
        check (fun th -> is_imp(concl th) && lhand(concl th) = mk_neg(fired q))) THEN
      MAP_EVERY EXISTS_TAC [`cw2:num->num`;`ctx':hupdate list`] THEN
      ONCE_REWRITE_TAC[ASSUME(mk_neg(fired q))] THEN ASM_REWRITE_TAC[]] THEN
    USE_THEN "after-body" (ASSUME_TAC o REWRITE_RULE[ASSUME(fired q)]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME(fired q)) o
      check (fun th -> is_imp(concl th) && lhand(concl th) = fired q)) THEN
    MP_TAC(SPECL [`progs:num->tisa_prog`;`nctl:num`] profile) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(SPECL ([`hol_flag_layout:tabdesc list`] @ base @ [plan;`3`;mem p;`used:int64`;q;`inp:num list`;cursor]) TAB_PLAN_KEEPS_RD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    let index = rhs(concl(NUM_REDUCE_CONV(mk_binop `(+):num->num->num` `3` (rhs(concl body_length))))) in
    MP_TAC(SPECL (base @ [index;mem q;receipt q;result;`ctx':hupdate list`;`nms:string list`;
       `tys:(num#num#num)list`]) TAB_DECLARE_COUNT_FLAGS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL (host @ [index;mem q;receipt q;result;`cw2:num->num`;state';`stk:num list`;cursor]) TAB_INC_COUNT_DRV) THEN
    ASM_SIMP_TAC[NOT_LT] THEN DISCH_THEN(X_CHOOSE_THEN `cw3:num->num`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    SUBGOAL_THEN `hol_inv (cw3,(ctx',nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk)` ASSUME_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HOL_INV] o check (fun th -> is_const_app "hol_inv" (concl th) &&
        can(find_term ((=) `cw2:num->num`)) (concl th))) THEN
      REWRITE_TAC[HOL_INV] THEN MP_TAC(SPECL [`cw2:num->num`;`cw3:num->num`;state';`stk:num list`] PL_INV_CW) THEN
      ASM_SIMP_TAC[ARITH_RULE `j <= 6 ==> ~(j = 17)`;ARITH_EQ];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`cw3:num->num`;`ctx':hupdate list`] THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL
     [DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`n:num`;`a:num`;`rest:num list`] THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      SUBGOAL_THEN `cw3 17 = cw 17 + 1` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o check (is_cond o concl)) THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[WORD_SMALL_NE;ARITH_RULE `17 <= 23`];
        ALL_TAC] THEN
      ASM_SIMP_TAC[ARITH_RULE `18 <= j /\ j < 24 ==> ~(j = 17) /\ j <= 23`] THEN
      MAP_EVERY EXISTS_TAC [`n:num`;`a:num`;`rest:num list`] THEN ASM_REWRITE_TAC[]]) in
  def,theorem;;

let pl_handler_new_type,HANDLER_NEW_TYPE_TAB = DECLARATION_HANDLER false;;
let pl_handler_new_constant,HANDLER_NEW_CONSTANT_TAB = DECLARATION_HANDLER true;;
