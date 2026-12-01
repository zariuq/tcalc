(* Declaration record effects under each driver outcome. *)
needs "native/hol/declaration_driver.ml";;

let DECLARATION_BODY_DRIVER constant =
  let plan,read_index,put_index,map_def,meval,map_driver,test_driver,store_driver,split,
      live,fresh,value,name_slot,value_slot,old_slot,flag_slot,record =
    if constant then
      `pl_plan_new_constant`,4,7,pl_new_constant_inputs,4,TAB_NEW_CONSTANT_INPUTS_DRIVER,
      TAB_NEW_CONSTANT_TEST,TAB_NEW_CONSTANT_STORE,PL_NEW_CONSTANT_SPLIT,
      `holr_live 0 ((cw:num->num) 8) (LENGTH(nmap:num list)) drops /\
       holr_live 1 (cw 9) (LENGTH(ymap:num list)) drops`,
      `hlookup (hconst_list ctx) (EL (EL (cw 8) nmap) nms) = NONE`,
      `EL (cw 9) (ymap:num list)`,`26`,`27`,`28`,`30`,`RNewConstant (cw 8) (cw 9)`
    else
      `pl_plan_new_type`,2,5,pl_new_type_inputs,2,TAB_NEW_TYPE_INPUTS_DRIVER,
      TAB_NEW_TYPE_TEST,TAB_NEW_TYPE_STORE,PL_NEW_TYPE_SPLIT,
      `holr_live 0 ((cw:num->num) 8) (LENGTH(nmap:num list)) drops`,
      `hlookup (htype_list ctx) (EL (EL (cw 8) nmap) nms) = NONE`,
      `(cw:num->num) 9`,`25`,`9`,`26`,`28`,`RNewType (cw 8) (cw 9)` in
  let inputs = lhs(concl map_def) in
  let guard = if constant then `pl_new_constant_guard` else `pl_new_type_guard` in
  let step i = list_mk_comb(`EL:num->(int64 list)list->int64 list`,[mk_small_numeral i;plan]) in
  let tail = list_mk_comb(`APPEND:(int64 list)list->(int64 list)list->(int64 list)list`,
    [mk_list([step read_index],`:int64 list`);guard]) in
  let store = mk_list([step put_index],`:int64 list`) in
  let append p q = list_mk_comb(`APPEND:(int64 list)list->(int64 list)list->(int64 list)list`,[p;q]) in
  let cut = prove(mk_eq(rhs(concl split),append inputs (append tail store)),
    REWRITE_TAC[APPEND]) in
  let split = TRANS split cut in
  let map_profile = DECLARATION_RO_PROFILE map_def in
  let inv = `(cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk):pstate` in
  let state = lhand(rand inv) in
  let n = `EL (cw 8) (nmap:num list)` in
  let rfired = `FST(res:int64#num#(int64->byte)#int64) = word 1` in
  let nctl = `nctl:num` in
  let drive = [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`] in
  let host = [`inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;nctl;`budget:int64`;`cfr:int64`] in
  let base = [`m:int64->byte`;`used:int64`] in
  let result = `res:int64#num#(int64->byte)#int64` and p = `p:int64#num#(int64->byte)#int64`
  and q = `q:int64#num#(int64->byte)#int64` in
  let mem r = subst [r,result] `FST(SND(SND(res:int64#num#(int64->byte)#int64)))`
  and receipt r = subst [r,result] `SND(SND(SND(res:int64#num#(int64->byte)#int64)))`
  and fired r = subst [r,result] rfired in
  let vars, template = strip_forall
   `!inp progs bw ctl nctl budget cfr i m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk.
      pl_progs_ok progs /\ progs 9 = put_word /\ 31 < nctl /\ ~(val budget < val used) /\
      tab_layout hol_flag_layout bw ctl nctl cfr /\ hol_flag_storage bw m ctx nms tys /\
      tab_rel hol_tables hol_layout inp bw ctl nctl cfr m (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
      hol_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
      drv_sem progs bw ctl budget cfr decl_body i m used res
      ==> ?cw' ctx'. tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res)))
                (cw',(ctx',nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
            hol_flag_storage bw (FST(SND(SND res))) ctx' nms tys /\
            hol_inv (cw',(ctx',nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
            val(SND(SND(SND res))) <= val budget /\ (!j. j <= 23 ==> cw' j = cw j) /\
            FST res = word (if decl_live then if decl_fresh then
                       if decl_value < 2 EXP 60 then 1 else 2 else 0 else 0) /\
            (FST res = word 1 ==> nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) decl_record
                     (ctx',nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol)) /\
            (~(FST res = word 1) ==> ctx' = ctx)` in
  let goal = list_mk_forall(vars,subst [plan,`decl_body:(int64 list)list`;live,`decl_live:bool`;
    fresh,`decl_fresh:bool`;value,`decl_value:num`;record,`decl_record:holr_record`] template) in
  let input_length = prove(mk_eq(mk_comb(`LENGTH:(int64 list)list->num`,inputs),mk_small_numeral meval),
    REWRITE_TAC[map_def;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV) in
  let cutoff = mk_small_numeral meval in
  let prefix_index = mk_binop `(+):num->num->num` `i:num` cutoff in
  let preserved_inv current =
    REWRITE_TAC[HOL_INV] THEN
    MP_TAC(SPECL [`cw:num->num`;current;state;`stk:num list`] PL_INV_CW) THEN
    ASM_SIMP_TAC[ARITH_RULE `j <= 6 ==> j <= 23`;
                 ARITH_RULE `7 <= 23 /\ 22 <= 23 /\ 7 < 26 /\ 22 < 26 /\ 7 < 28 /\ 22 < 28`] in
  if frees goal <> [] then failwith "declaration body has free variables" else
  prove(goal,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HOL_INV] o check (is_const_app "hol_inv" o concl)) THEN
    let admitted = end_itlist CONJ [ASSUME `pl_progs_ok progs`;ASSUME `progs 9 = put_word`;ASSUME `31 < nctl`] in
    MAP_EVERY ASSUME_TAC (CONJUNCTS(MATCH_MP (SPECL [`progs:num->tisa_prog`;nctl] map_profile) admitted)) THEN
    MP_TAC(SPECL (drive @ [inputs;append tail store;`i:num`] @ base @ [result]) DRV_SEM_APPEND) THEN
    REWRITE_TAC[GSYM split;input_length] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN p (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "after-inputs"))) THEN
    MP_TAC(SPECL (host @ [`i:num`] @ base @ [p;`cw:num->num`] @ pl_ns_vars @ [`stk:num list`]) map_driver) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `cw1:num->num` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    MP_TAC(SPECL ([hd drive;el 1 drive;el 2 drive;nctl;el 3 drive;el 4 drive;inputs;`i:num`] @ base @ [p;
      `ctx:hupdate list`;`nms:string list`;`tys:(num#num#num)list`]) TAB_DECLARE_KEEP_FLAGS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `hol_inv (cw1,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk)` ASSUME_TAC THENL
     [preserved_inv `cw1:num->num`;ALL_TAC] THEN
    ASM_CASES_TAC live THENL
     [SUBGOAL_THEN (fired p) ASSUME_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC];
      SUBGOAL_THEN (mk_neg(fired p)) ASSUME_TAC THENL [ASM_REWRITE_TAC[WORD_SMALL_NE];ALL_TAC] THEN
      USE_THEN "after-inputs" (SUBST1_TAC o REWRITE_RULE[ASSUME(mk_neg(fired p))]) THEN
      MAP_EVERY EXISTS_TAC [`cw1:num->num`;`ctx:hupdate list`] THEN ASM_REWRITE_TAC[WORD_SMALL_NE]] THEN
    USE_THEN "after-inputs" (ASSUME_TAC o REWRITE_RULE[ASSUME(fired p)]) THEN
    FIRST_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o C MATCH_MP (ASSUME(fired p)) o
        check (fun th -> is_imp(concl th) && lhand(concl th) = fired p)) THEN
    SUBGOAL_THEN `cw 8 < LENGTH(nmap:num list)` ASSUME_TAC THENL
     [ASM_MESON_TAC[holr_live];ALL_TAC] THEN
    PL_INV_ASM(MP_TAC o SPEC `(cw:num->num) 8` o CONJUNCT1 o MATCH_MP TAB_HOL_MAPS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(SPECL (drive @ [tail;store;prefix_index;mem p;receipt p;result]) DRV_SEM_APPEND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN q (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "after-test"))) THEN
    MP_TAC(SPECL (host @ [prefix_index;mem p;receipt p;q;`cw1:num->num`] @ pl_ns_vars @ [`stk:num list`]) test_driver) THEN
    ASM_SIMP_TAC[NOT_LT] THEN
    DISCH_THEN(X_CHOOSE_THEN `cw2:num->num` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    let low = `!j. j <= 23 ==> (cw2:num->num) j = (cw:num->num) j` in
    SUBGOAL_THEN low ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(cw1:num->num) j` THEN
      ASM_SIMP_TAC[ARITH_RULE `j <= 23 ==> j < 26 /\ j < 28`];ALL_TAC] THEN
    SUBGOAL_THEN `hol_inv (cw2,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk)` ASSUME_TAC THENL
     [preserved_inv `cw2:num->num`;ALL_TAC] THEN
    let cw2_name = mk_eq(mk_comb(`cw2:num->num`,name_slot),n) in
    SUBGOAL_THEN cw2_name ASSUME_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE `25 < 26 /\ 26 < 28`];ALL_TAC] THEN
    let capacity = mk_binop `(<):num->num->bool` value `2 EXP 60` in
    let decision = mk_comb(`word:num->int64`,mk_cond(fresh,mk_cond(capacity,`1`,`2`),`0`)) in
    let status = mk_eq(mk_icomb(`FST:A#B->A`,q),decision) in
    SUBGOAL_THEN status ASSUME_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE `9 <= 23`];ALL_TAC] THEN
    let enabled = mk_iff(fired q,mk_conj(fresh,capacity)) in
    SUBGOAL_THEN enabled ASSUME_TAC THENL
     [REWRITE_TAC[ASSUME status] THEN ASM_CASES_TAC fresh THEN ASM_CASES_TAC capacity THEN
      ASM_REWRITE_TAC[WORD_SMALL_NE];
      ALL_TAC] THEN
    ASM_CASES_TAC (fired q) THENL
     [ALL_TAC;
      USE_THEN "after-test" (SUBST1_TAC o REWRITE_RULE[ASSUME(mk_neg(fired q))]) THEN
      MAP_EVERY EXISTS_TAC [`cw2:num->num`;`ctx:hupdate list`] THEN
      ONCE_REWRITE_TAC[ASSUME(mk_neg(fired q))] THEN REWRITE_TAC[ASSUME status] THEN ASM_REWRITE_TAC[]] THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS(MP (fst(EQ_IMP_RULE(ASSUME enabled))) (ASSUME(fired q)))) THEN
    USE_THEN "after-test" (ASSUME_TAC o REWRITE_RULE[ASSUME(fired q)]) THEN
    FIRST_ASSUM(ASSUME_TAC o C MATCH_MP (ASSUME(fired q)) o
      check (fun th -> is_imp(concl th) && lhand(concl th) = fired q)) THEN
    let final_index = mk_binop `(+):num->num->num` prefix_index (mk_comb(`LENGTH:(int64 list)list->num`,tail)) in
    MP_TAC(SPECL (host @ [final_index;mem q;receipt q;result;`cw2:num->num`] @ pl_ns_vars @ [`stk:num list`]) store_driver) THEN
    ASM_SIMP_TAC[NOT_LT;ARITH_RULE `31 < n ==> 29 < n`;ARITH_RULE `8 <= 23 /\ 9 <= 23`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `cw3:num->num` (X_CHOOSE_THEN `ctx':hupdate list`
          (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
    MAP_EVERY EXISTS_TAC [`cw3:num->num`;`ctx':hupdate list`] THEN ASM_SIMP_TAC[WORD_SMALL_NE]);;

let TAB_NEW_TYPE_BODY = DECLARATION_BODY_DRIVER false;;
let TAB_NEW_CONSTANT_BODY = DECLARATION_BODY_DRIVER true;;

let TAB_DECLARE_PREFIX_FLAGS = prove
 (`!progs bw ctl nctl budget cfr i m used res ctx nms tys.
     progs 3 = eqw /\ rd_progs_ok progs /\ 24 < nctl /\
     tab_layout hol_flag_layout bw ctl nctl cfr /\ rd_layout bw ctl nctl cfr /\ rd_tab_apart hol_flag_layout bw /\
     hol_flag_storage bw m ctx nms tys /\
     drv_sem progs bw ctl budget cfr pl_prefix_op01 i m used res
     ==> hol_flag_storage bw (FST(SND(SND res))) ctx nms tys`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`progs:num->tisa_prog`;`nctl:num`] RD_ONLY58_PREFIX_OP01) THEN
  ASM_REWRITE_TAC[rd_only58_ok] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`CONS (InTab 58) hol_flag_layout`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;
    `nctl:num`;`budget:int64`;`cfr:int64`;`pl_prefix_op01`;`i:num`;`m:int64->byte`;`used:int64`;
    `res:int64#num#(int64->byte)#int64`;`[58]`] TAB_PLAN_KEEPS_FLAG_WORDS) THEN
  ASM_SIMP_TAC[TAB_LAYOUT_READER;TAB_SLOTS_CLAUSES;tab_dslots;APPEND;MEM;HOL_FLAG_LAYOUT_SLOTS;ARITH_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC(REWRITE_RULE[APPEND_NIL] (SPECL [`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;
    `m:int64->byte`;`FST(SND(SND(res:int64#num#(int64->byte)#int64)))`;`ctx:hupdate list`;`nms:string list`;
    `tys:(num#num#num)list`;`[]:(num#num#num)list`] HOL_FLAG_STORAGE_EXTEND_TYPES)) THEN
  ASM_REWRITE_TAC[]);;

let TAB_DECLARE_COUNT_FLAGS = prove
 (`!progs bw ctl nctl budget cfr i m used res ctx nms tys.
     progs 32 = inc /\ 17 < nctl /\ tab_layout hol_flag_layout bw ctl nctl cfr /\
     hol_flag_storage bw m ctx nms tys /\ drv_sem progs bw ctl budget cfr pl_inc_cnt i m used res
     ==> hol_flag_storage bw (FST(SND(SND res))) ctx nms tys`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC (SPECL [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;
    `cfr:int64`;`pl_inc_cnt`;`i:num`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`;
    `ctx:hupdate list`;`nms:string list`;`tys:(num#num#num)list`] TAB_DECLARE_KEEP_FLAGS) THEN
  ASM_REWRITE_TAC[pl_inc_cnt;MEM;FORALL_UNWIND_THM2] THEN CONV_TAC STEP_EL_CONV2 THEN
  ASM_REWRITE_TAC[INC_LEAF_WF;INC_RW]);;

let TAB_DECLARE_PREFIX = prove
 (`!inp progs bw ctl nctl budget cfr i m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk c.
     progs 3 = eqw /\ rd_progs_ok progs /\ 24 < nctl /\ ~(val budget < val used) /\
     tab_layout hol_flag_layout bw ctl nctl cfr /\ rd_tab_apart hol_flag_layout bw /\
     hol_flag_storage bw m ctx nms tys /\ rd_rel bw ctl nctl cfr m inp c /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     hol_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     drv_sem progs bw ctl budget cfr pl_prefix_op01 i m used res
     ==> SND(SND(SND res)) = used /\
         hol_flag_storage bw (FST(SND(SND res))) ctx nms tys /\
         ?cw'. tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res)))
                 (cw',(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
               hol_inv (cw',(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
               (FST res = word 1 ==> cw 20 = 1 /\ ?n a rest.
                  rd_from inp c = APPEND (APPEND (leb_enc n) (leb_enc a)) rest /\
                  rd_rel bw ctl nctl cfr (FST(SND(SND res))) inp (c + LENGTH(APPEND (leb_enc n) (leb_enc a))) /\
                  cw' 8 = n /\ cw' 9 = a /\ cw' 17 = cw 17 /\
                  (!j. 18 <= j /\ j < 24 ==> cw' j = cw j))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let state = `(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol):nstate` in
  let res = `res:int64#num#(int64->byte)#int64` in
  let base = [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`] in
  let run = [`i:num`;`m:int64->byte`;`used:int64`;res] in
  let decoded = ISPECL [`hol_tables`;`hol_layout`;`\p:num->tisa_prog. T`] TAB_ENC_READS_OP01 in
  let decoded = CONV_RULE(TOP_DEPTH_CONV GEN_BETA_CONV) (REWRITE_RULE[tab_enc_reads;tab_prefix_rd] decoded) in
  ASSUME_TAC(MATCH_MP HOL_FLAG_READER_APART (ASSUME `rd_tab_apart hol_flag_layout bw`)) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[rd_rel] o check (is_const_app "rd_rel" o concl)) THEN
  MP_TAC(SPECL (base @ run @ [`ctx:hupdate list`;`nms:string list`;`tys:(num#num#num)list`]) TAB_DECLARE_PREFIX_FLAGS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL (`inp:num list` :: base @ run @ [`cw:num->num`; state;`stk:num list`;`c:num`]) decoded) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[ASSUME `SND(SND(SND(res:int64#num#(int64->byte)#int64))) = used`;
    ASSUME `hol_flag_storage bw (FST(SND(SND(res:int64#num#(int64->byte)#int64)))) ctx nms tys`] THEN
  ASM_CASES_TAC `FST(res:int64#num#(int64->byte)#int64) = word 1` THENL
   [(let fired = `FST(res:int64#num#(int64->byte)#int64) = word 1` in
    SUBGOAL_THEN `cw 20 = 1` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME fired) o fst o EQ_IMP_RULE o
       check (fun th -> is_iff(concl th) && lhand(concl th) = fired)) THEN SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME fired) o
      check (fun th -> is_imp(concl th) && lhand(concl th) = fired)) THEN
    REWRITE_TAC[EXISTS_PAIR_THM;enc_snoc;ok_snoc;tab_w_snoc;FST;SND] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `a:num` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
    FIRST_ASSUM(X_CHOOSE_THEN `rest:num list` ASSUME_TAC o check (is_exists o concl)) THEN
    SUBGOAL_THEN `hol_inv (pl_set (pl_set (pl_set cw 24 1) 8 n) 9 a,
      (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk)` ASSUME_TAC THENL
     [REPEAT(MATCH_MP_TAC HOL_INV_SET THEN CONJ_TAC THENL [ALL_TAC;ARITH_TAC]) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `pl_set (pl_set (pl_set cw 24 1) 8 n) 9 a` THEN
    RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV GEN_BETA_CONV)) THEN
    ONCE_REWRITE_TAC[ASSUME fired] THEN ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`n:num`;`a:num`;`rest:num list`] THEN
    ASM_SIMP_TAC[pl_set;ARITH_EQ;ARITH_RULE `18 <= j /\ j < 24 ==> ~(j = 24) /\ ~(j = 8) /\ ~(j = 9)`]);
    ONCE_REWRITE_TAC[ASSUME `~(FST(res:int64#num#(int64->byte)#int64) = word 1)`] THEN
    MP_TAC(ISPECL ([`hol_tables`;`hol_layout:tabdesc list`;`inp:num list`] @ base @
      [`pl_prefix_op01`] @ run @ [`cw:num->num`;state;`stk:num list`]) TAB_RD_ONLY_KEEPS) THEN
    ASM_SIMP_TAC[RD_ONLY58_PREFIX_OP01] THEN
    DISCH_THEN(X_CHOOSE_THEN `cw':num->num` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    EXISTS_TAC `cw':num->num` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!j. j <= 6 \/ j = 7 \/ j = 22 ==> (cw':num->num) j = (cw:num->num) j` ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[pl_prefix_op01;pl_prefix_op0;APPEND;MEM] THEN GEN_TAC THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC STEP_EL_CONV2 THEN ASM_ARITH_TAC;
      FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HOL_INV] o check (is_const_app "hol_inv" o concl)) THEN
      REWRITE_TAC[HOL_INV] THEN MP_TAC(SPECL [`cw:num->num`;`cw':num->num`;state;`stk:num list`] PL_INV_CW) THEN
      ASM_SIMP_TAC[]]]);;
