(* Transport the semantic type-application return to the driver memory. *)
needs "native/hol/tables_tyapp_record.ml";;
needs "native/hol/tables_abs_guard_native.ml";;

let tab_reader_addresses = new_definition
 `tab_reader_addresses L (bw:num->int64) ctl nctl a <=>
    drv_in a ctl (8 * nctl) \/
    (?j. MEM j (tab_slots L) /\ drv_in a (bw j) (val(bw(j + 1)))) \/
    drv_in a (bw 54) (val(bw 55)) \/ drv_in a (bw 58) (val(bw 59))`;;

let TAB_REL_READS_ADDRESSES = prove
 (`!tb L bw ctl nctl cfr.
     tab_rel_reads (tb:(num->S->num->num list)#(num->S->num)#(num->num)#(num->S->num->bool)#
       (num->num->S->num list->S->bool)#(num->num->S->num->num->num->S->bool))
       L bw ctl nctl cfr (tab_reader_addresses L bw ctl nctl)`,
  REWRITE_TAC[tab_rel_reads;tab_reader_addresses;FORALL_PAIR_THM] THEN
  MESON_TAC[TAB_REL_BYTE_AGREE;RD_REL_AGREE]);;

let TAB_DRIVER_READBACK = prove
 (`!tb L bw ctl nctl cfr R d plan (res:int64#num#(int64->byte)#int64) m' inp (s:(num->num)#S#num list) c.
     tab_rel_reads tb L bw ctl nctl cfr R /\
     val(d:int64) + 64 <= 2 EXP 64 /\ (!a. R a ==> ~drv_stack cfr a /\ ~drv_in a d 64) /\
     (!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a) /\
     tab_rel tb L inp bw ctl nctl cfr (FST(SND(SND res))) s /\
     rd_rel bw ctl nctl cfr (FST(SND(SND res))) inp c
     ==> tab_rel tb L inp bw ctl nctl cfr m' s /\ rd_rel bw ctl nctl cfr m' inp c`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let reads = ASSUME `tab_rel_reads (tb:(num->S->num->num list)#(num->S->num)#(num->num)#
     (num->S->num->bool)#(num->num->S->num list->S->bool)#(num->num->S->num->num->num->S->bool))
     L bw ctl nctl cfr R` in
  MP_TAC(SPECL [`FST(SND(SND(res:int64#num#(int64->byte)#int64)))`;`m':int64->byte`]
    (REWRITE_RULE[tab_rel_reads] reads)) THEN
  ANTS_TAC THENL [GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[ZINIT_FINAL_BYTE];
    DISCH_THEN(fun th -> CONJ_TAC THENL [MATCH_MP_TAC(CONJUNCT1 th);MATCH_MP_TAC(CONJUNCT2 th)]) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let TYAPP_RETURN_READBACK_GENERAL = prove
 (`!progs inp bw ctl nctl cfr budget m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk c d plan m'.
     pl_progs_ok progs /\ rd_progs_ok progs /\ progs 11 = ty_list /\ progs 27 = ids_next /\ progs 32 = inc /\
     (!j. tisa_leaf_wf (progs j)) /\ 32 < nctl /\ tab_layout hol_flag_layout bw ctl nctl cfr /\ hol_flag_storage bw m ctx nms tys /\
     rd_tab_apart hol_flag_layout bw /\ ~(val budget < val used) /\
     val(d:int64) + 64 <= 2 EXP 64 /\
     (!a. tab_reader_addresses hol_layout bw ctl nctl a ==> ~drv_stack cfr a /\ ~drv_in a d 64) /\
     (!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a) /\
     drv_sem progs bw ctl budget cfr pl_handler_tyapp 0 m used res /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m
       (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     hol_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\ rd_rel bw ctl nctl cfr m inp c
     ==> (?post c'. tab_rel hol_tables hol_layout inp bw ctl nctl cfr m' post /\
                    rd_rel bw ctl nctl cfr m' inp c' /\ pl_grows (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) (FST(SND post)) /\
        (FST res = word 1 ==> cw 20 = 1 /\ ?r rest.
           holr_rec_enc r = CONS 3 (TL(holr_rec_enc r)) /\
           rd_from inp c = APPEND (TL(holr_rec_enc r)) rest /\ c' = c + LENGTH(TL(holr_rec_enc r)) /\
           nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) r (FST(SND post)) /\
           hol_inv post /\ FST post 17 = cw 17 + 1 /\ (!j. 18 <= j /\ j < 24 ==> FST post j = cw j))) /\
         val used <= val(SND(SND(SND res))) /\ val(SND(SND(SND res))) <= val budget`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let args = [`inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;
      `cfr:int64`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`;`cw:num->num`] in
  MP_TAC(SPECL (args @ pl_ns_vars @ [`stk:num list`;`c:num`]) HANDLER_TYAPP_TAB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cw':num->num` (X_CHOOSE_THEN `ns':nstate` (X_CHOOSE_THEN `stk':num list`
    (X_CHOOSE_THEN `c':num` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
  let post = `(cw',ns',stk'):pstate` in
  MP_TAC(ISPECL [`hol_tables`;`hol_layout:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;
       `tab_reader_addresses hol_layout bw ctl nctl`;`d:int64`;`plan:int64`;`res:int64#num#(int64->byte)#int64`;
       `m':int64->byte`;`inp:num list`;post;`c':num`] TAB_DRIVER_READBACK) THEN
  ASM_REWRITE_TAC[TAB_REL_READS_ADDRESSES] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [post;`c':num`] THEN ASM_REWRITE_TAC[FST;SND] THEN
    DISCH_THEN(fun fired -> FIRST_ASSUM(MP_TAC o C MP fired o check
      (fun th -> is_imp(concl th) && lhand(concl th) = concl fired))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `rest:num list` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`RTyApp n stk'`;`rest:num list`] THEN ASM_REWRITE_TAC[holr_rec_enc;TL];
    MP_TAC(SPECL [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`pl_handler_tyapp`;
        `0`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`] DRV_SEM_FUEL) THEN
    ASM_SIMP_TAC[]]);;


let TYAPP_HANDLER_X86_GENERAL =
  let drv = ISPECL [`progs:num->tisa_prog`;`lpc:num->num`;`lmc:num->byte list`;`33`;
      `pc:num`;`stackpointer:int64`;`d:int64`;`plan:int64`;`LENGTH pl_handler_tyapp`;
      `ctl:int64`;`nctl:num`;`bind:int64`;`nbw:num`;`leaves:int64`;`bw:num->int64`;`pl_handler_tyapp`;
      `budget:int64`;`used0:int64`;`m0:int64->byte`;`ret:int64`;`rbxv:int64`;
      `rbpv:int64`;`r12v:int64`;`r13v:int64`;`r14v:int64`;`r15v:int64`] DRV_CORRECT in
  let admitted,ens = dest_imp(concl drv) in
  let h,args = strip_comb ens in
  let model,pre,post,frame = match args with
    | [model;pre;post;frame] -> model,pre,post,frame
    | _ -> failwith "TYAPP driver ensures" in
  let state,body = dest_abs post in
  let result = find_term (fun tm -> is_exists tm && can (find_term (is_const_app "drv_sem")) tm) body in
  let res,result_body = dest_exists result in
  let cfr = `word_sub stackpointer (word 248):int64` in
  let ret = SPECL ([`progs:num->tisa_prog`;`inp:num list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;cfr;`budget:int64`;`m0:int64->byte`;
      `used0:int64`;res;`cw:num->num`] @ pl_ns_vars @ [`stk:num list`;`c:num`;`d:int64`;`plan:int64`;
      mk_comb(`read memory:x86state->int64->byte`,state)]) TYAPP_RETURN_READBACK_GENERAL in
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
