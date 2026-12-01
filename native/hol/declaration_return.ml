needs "native/hol/declaration_handlers.ml";;
needs "native/hol/tables_tyapp_readback.ml";;

(* The declaration flags and their borrowed count follow the semantic result
   across the driver's descriptor writeback. The same agreement preserves the
   ordinary table relation and any reader position established by the plan. *)
let DECLARATION_RETURN_FRAME = prove
 (`!inp bw ctl nctl cfr d plan res m'.
     tab_layout hol_flag_layout bw ctl nctl cfr /\ val(d:int64) + 64 <= 2 EXP 64 /\
     (!a. tab_reader_addresses hol_flag_layout bw ctl nctl a ==> ~drv_stack cfr a /\ ~drv_in a d 64) /\
     (!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a)
     ==> (!cw (s:nstate) stk.
           tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res))) (cw,s,stk)
           ==> tab_rel hol_tables hol_layout inp bw ctl nctl cfr m' (cw,s,stk)) /\
         (!ctx nms tys. hol_flag_storage bw (FST(SND(SND res))) ctx nms tys
                      ==> hol_flag_storage bw m' ctx nms tys) /\
         (!c. rd_rel bw ctl nctl cfr (FST(SND(SND res))) inp c ==> rd_rel bw ctl nctl cfr m' inp c)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `!a. tab_reader_addresses hol_flag_layout bw ctl nctl a
                    ==> (m':int64->byte) a = FST(SND(SND(res:int64#num#(int64->byte)#int64))) a`
    (LABEL_TAC "agree") THENL
   [(GEN_TAC THEN DISCH_TAC THEN
    let separated = MP (SPEC `a:int64` (ASSUME
      `!a. tab_reader_addresses hol_flag_layout bw ctl nctl a ==> ~drv_stack cfr a /\ ~drv_in a d 64`))
      (ASSUME `tab_reader_addresses hol_flag_layout bw ctl nctl a`) in
    let actual = MP (SPEC `a:int64` (ASSUME
      `!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a`)) (CONJUNCT1 separated) in
    let logical = MP (SPECL [`d:int64`;`plan:int64`;`res:int64#num#(int64->byte)#int64`;`a:int64`]
      ZINIT_FINAL_BYTE) (CONJ (ASSUME `val(d:int64) + 64 <= 2 EXP 64`) (CONJUNCT2 separated)) in
    ACCEPT_TAC(TRANS actual logical));
    ALL_TAC] THEN
  SUBGOAL_THEN `!j a. MEM j (tab_slots hol_flag_layout) /\ drv_in a (bw j) (val(bw(j + 1)))
                      ==> (m':int64->byte) a = FST(SND(SND(res:int64#num#(int64->byte)#int64))) a`
    (LABEL_TAC "span") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "agree" (MATCH_MP_TAC o SPEC `a:int64`) THEN
    REWRITE_TAC[tab_reader_addresses] THEN DISJ2_TAC THEN DISJ1_TAC THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  let old = `FST(SND(SND(res:int64#num#(int64->byte)#int64)))` in
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TAB_REL_BYTE_AGREE THEN EXISTS_TAC old THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "span" (MATCH_MP_TAC o SPECL [`j:num`;`a:int64`]) THEN
      ASM_REWRITE_TAC[HOL_FLAG_LAYOUT_SLOTS];
      GEN_TAC THEN DISCH_TAC THEN USE_THEN "agree" (MATCH_MP_TAC o SPEC `a:int64`) THEN
      ASM_REWRITE_TAC[tab_reader_addresses]];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;old;`m':int64->byte`;
      `ctx:hupdate list`;`nms:string list`;`tys:(num#num#num)list`;`[]:(num#num#num)list`]
      HOL_FLAG_STORAGE_EXTEND_TYPES) THEN ASM_REWRITE_TAC[APPEND_NIL] THEN
    ANTS_TAC THENL
     [(let field j = GEN_TAC THEN DISCH_TAC THEN
        USE_THEN "span" (MATCH_MP_TAC o CONV_RULE NUM_REDUCE_CONV o SPECL [j;`a:int64`]) THEN
        ASM_REWRITE_TAC[HOL_FLAG_LAYOUT_SLOTS] in
       CONJ_TAC THENL [field `36`;field `50`]);
      SIMP_TAC[]];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RD_REL_AGREE THEN EXISTS_TAC old THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN DISCH_TAC THEN USE_THEN "agree" (MATCH_MP_TAC o SPEC `a:int64`) THEN
    ASM_REWRITE_TAC[tab_reader_addresses]]);;

let DECLARATION_RETURN_READBACK handler =
  let run = SPEC_ALL handler in
  let admit,post = dest_imp(concl run) in
  let res = `res:int64#num#(int64->byte)#int64` in
  let semantic_memory = `FST(SND(SND(res:int64#num#(int64->byte)#int64)))` in
  let actual_memory = `m':int64->byte` in
  let returned = subst [actual_memory,semantic_memory] post in
  let cursor = `rd_rel bw ctl nctl cfr m' inp (pl_mw m' (bw 58) 0)` in
  let final_cw,context = dest_exists returned in
  let final_ctx,outcomes = dest_exists context in
  let returned = list_mk_exists([final_cw;final_ctx],mk_conj(cursor,outcomes)) in
  let frame = `val(d:int64) + 64 <= 2 EXP 64 /\
    (!a. tab_reader_addresses hol_flag_layout bw ctl nctl a ==> ~drv_stack cfr a /\ ~drv_in a d 64) /\
    (!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a)` in
  let bound = `!j:num. tisa_leaf_wf ((progs:num->tisa_prog) j)` in
  let lower = `val(used:int64) <= val(SND(SND(SND(res:int64#num#(int64->byte)#int64))))` in
  let run_args = snd(strip_comb(find (is_const_app "drv_sem") (conjuncts admit))) in
  let goal = mk_imp(list_mk_conj(conjuncts admit @ [bound] @ conjuncts frame),mk_conj(returned,lower)) in
  GEN_ALL(prove(goal,
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN CONJ_TAC THENL
     [MP_TAC run THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `cw':num->num`
        (X_CHOOSE_THEN `ctx':hupdate list` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
      MP_TAC(SPECL [`inp:num list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;
        `d:int64`;`plan:int64`;res;actual_memory] DECLARATION_RETURN_FRAME) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      SUBGOAL_THEN cursor ASSUME_TAC THENL
       [FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[rd_rel] o
          check (is_const_app "rd_rel" o concl)) THEN
        MP_TAC(SPECL [`hol_layout:tabdesc list`;`inp:num list`;`bw:num->int64`;`ctl:int64`;
          `nctl:num`;`cfr:int64`;actual_memory;`cw':num->num`;
          `(ctx',nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol):nstate`;`stk:num list`] TAB_INPUT_READER) THEN
        ASM_SIMP_TAC[last(CONJUNCTS HOL_LAYOUT_MEMS)];
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`cw':num->num`;`ctx':hupdate list`] THEN ASM_SIMP_TAC[] THEN
      DISCH_THEN(fun fired -> FIRST_ASSUM(MP_TAC o C MATCH_MP fired o
        check (fun th -> is_imp(concl th) && lhand(concl th) = concl fired))) THEN
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `rest:num list`
        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) o check (is_exists o concl)) THEN
      MAP_EVERY EXISTS_TAC [`n:num`;`a:num`;`rest:num list`] THEN ASM_SIMP_TAC[];
      MP_TAC(SPECL run_args DRV_SEM_FUEL) THEN ASM_SIMP_TAC[]]));;

let DECLARATION_HANDLER_X86_GENERAL handler readback =
  let code = lhs(concl handler) in
  let len = mk_comb(`LENGTH:(int64 list)list->num`,code) in
  let cfr = `word_sub stackpointer (word 248):int64` in
  let drv = ISPECL [`progs:num->tisa_prog`;`lpc:num->num`;`lmc:num->byte list`;`33`;
    `pc:num`;`stackpointer:int64`;`d:int64`;`plan:int64`;len;
    `ctl:int64`;`nctl:num`;`bind:int64`;`nbw:num`;`leaves:int64`;`bw:num->int64`;code;
    `budget:int64`;`used0:int64`;`m0:int64->byte`;`ret:int64`;`rbxv:int64`;
    `rbpv:int64`;`r12v:int64`;`r13v:int64`;`r14v:int64`;`r15v:int64`] DRV_CORRECT in
  let admitted,ens = dest_imp(concl drv) in
  let h,args = strip_comb ens in
  let model,pre,post,frame = match args with
    | [model;pre;post;frame] -> model,pre,post,frame
    | _ -> failwith "declaration driver ensures" in
  let state,body = dest_abs post in
  let result = find_term (fun tm -> is_exists tm && can (find_term (is_const_app "drv_sem")) tm) body in
  let res,result_body = dest_exists result in
  let result_memory = mk_comb(`read memory:x86state->int64->byte`,state) in
  let ret = INST [cfr,`cfr:int64`;res,`res:int64#num#(int64->byte)#int64`;
      `used0:int64`,`used:int64`;`m0:int64->byte`,`m:int64->byte`;result_memory,`m':int64->byte`]
      (SPEC_ALL readback) in
  let return_pre,return_post = dest_imp(concl ret) in
  let supplied t = is_const_app "drv_sem" t || vfree_in state t || t = `val(d:int64) + 64 <= 2 EXP 64` in
  let physical_pre = list_mk_conj(filter (fun t -> not(supplied t)) (conjuncts return_pre)) in
  let strengthened = mk_abs(state,subst [mk_exists(res,mk_conj(result_body,return_post)),result] body) in
  let goal = mk_imp(mk_conj(admitted,physical_pre),list_mk_comb(h,[model;pre;strengthened;frame])) in
  GEN_ALL(prove(goal,
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "driver") (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC post THEN CONJ_TAC THENL
     [X_GEN_TAC state THEN BETA_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN res (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) o check (is_exists o concl)) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC res THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "driver" (REPEAT_TCL CONJUNCTS_THEN (fun th ->
        if is_const_app "drv_layout" (concl th) then STRIP_ASSUME_TAC(REWRITE_RULE[drv_layout] th)
        else ALL_TAC)) THEN
      MP_TAC ret THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC drv THEN USE_THEN "driver" ACCEPT_TAC]));;

let NEW_TYPE_RETURN_READBACK = DECLARATION_RETURN_READBACK HANDLER_NEW_TYPE_TAB;;
let NEW_CONSTANT_RETURN_READBACK = DECLARATION_RETURN_READBACK HANDLER_NEW_CONSTANT_TAB;;

let NEW_TYPE_HANDLER_X86_GENERAL =
  DECLARATION_HANDLER_X86_GENERAL pl_handler_new_type NEW_TYPE_RETURN_READBACK;;

let NEW_CONSTANT_HANDLER_X86_GENERAL =
  DECLARATION_HANDLER_X86_GENERAL pl_handler_new_constant NEW_CONSTANT_RETURN_READBACK;;
