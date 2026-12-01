(* The declaration flag span borrows the published name count. Its capacity
   covers the name row span, so name interning can expose zeroed flag words
   while preserving the existing declaration rows. *)
needs "native/hol/boot_decl_flags.ml";;
needs "native/hol/decl_flag_transitions.ml";;
needs "native/hol/tables_put.ml";;
needs "native/hol/tables_work_frame.ml";;
needs "native/hol/tables_reader.ml";;

let TAB_HOL_NAME_HEADER = prove
 (`!L inp bw ctl nctl cfr m cw (s:nstate) stk.
     MEM (NameTab 44) L /\ tab_rel hol_tables L inp bw ctl nctl cfr m (cw,s,stk)
     ==> 16 <= val(bw 51) /\ pl_mw m (bw 50) 0 = LENGTH(FST(SND s)) /\
         16 * LENGTH(FST(SND s)) <= val(bw 45)`,
  let count = prove
   (`!s:nstate. hol_tn 50 s = LENGTH(FST(SND s))`,
    REWRITE_TAC[FORALL_PAIR_THM; hol_tn; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV) in
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[tab_rel])) THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `MEM (NameTab 44) L`) o
      SPEC `NameTab 44` o REWRITE_RULE[GSYM ALL_MEM] o
      check (fun th -> is_const_app "ALL" (concl th) && tab_has_const "tab_mem" (concl th))) THEN
  REWRITE_TAC[hol_tables; tab_mem] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[count] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `t:tisa_state` STRIP_ASSUME_TAC)) THEN
  let regions = ASSUME `!r. r < 4 ==> tisa_base t (r + 1) = bw(44 + 2 * r) /\
                                         tisa_len t (r + 1) = bw(44 + 2 * r + 1)` in
  let region r = CONV_RULE NUM_REDUCE_CONV
      (MP (SPEC r regions) (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<):num->num->bool` r `4`)))) in
  let header_base = CONJUNCT1(region `3`) in
  ASSUME_TAC(CONJUNCT2(region `0`)) THEN
  SUBGOAL_THEN `pl_mw m (bw 50) 0 = val(name_count t)` SUBST1_TAC THENL
   [REWRITE_TAC[pl_mw; name_count; tisa_read; header_base; MULT_CLAUSES; WORD_ADD_0] THEN
    REWRITE_TAC[GSYM drv_word] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC DRV_WORD_AREA0 THEN EXISTS_TAC `val(bw 51:int64)` THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `MEM 50 (tab_slots L)` ASSUME_TAC THENL
       [MATCH_MP_TAC TAB_SLOTS_DESC THEN EXISTS_TAC `NameTab 44` THEN
        ASM_REWRITE_TAC[tab_dslots; MEM] THEN CONV_TAC NUM_REDUCE_CONV;
        MP_TAC(SPECL [`L:tabdesc list`; `bw:num->int64`; `ctl:int64`; `nctl:num`; `cfr:int64`; `50`]
                    TAB_LAYOUT_SLOT) THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[LT_IMP_LE]];
      ASM_ARITH_TAC;
      X_GEN_TAC `a:int64` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(MP_TAC o CONV_RULE NUM_REDUCE_CONV o SPECL [`3`; `a:int64`] o
        check (fun th -> is_forall(concl th) && tab_has_const "tmem" (concl th))) THEN
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[name_ok] o check (is_const_app "name_ok" o concl)) THEN
    ASM_SIMP_TAC[LE_RDIV_EQ; ARITH_RULE `~(16 = 0)`]]);;

let HOL_FLAG_STORAGE_APPEND_NAMES = prove
 (`!L inp bw ctl nctl cfr m m' cw ctx nms tys ntms dbs ths nmap ymap drops pol stk extra.
     tab_layout hol_flag_layout bw ctl nctl cfr /\ val(bw 45) <= val(bw 37) /\
     MEM (NameTab 44) L /\
     tab_rel hol_tables L inp bw ctl nctl cfr m'
       (cw,(ctx,APPEND nms extra,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     hol_decl_scope ctx nms /\ hol_flag_storage bw m ctx nms tys /\ nat_new_names nms extra /\
     (!a. drv_in a (bw 36) (val(bw 37)) ==> m' a = m a)
     ==> hol_flag_storage bw m' ctx (APPEND nms extra) tys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:tabdesc list`; `inp:num list`; `bw:num->int64`; `ctl:int64`; `nctl:num`; `cfr:int64`;
     `m':int64->byte`; `cw:num->num`; `(ctx,APPEND nms extra,tys,ntms,dbs,ths,nmap,ymap,drops,pol):nstate`;
     `stk:num list`] TAB_HOL_NAME_HEADER) THEN
  ASM_REWRITE_TAC[FST;SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `16 * LENGTH(APPEND (nms:string list) extra) <= val(bw 37:int64) /\ 8 <= val(bw 51:int64)`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  let old = REWRITE_RULE[hol_flag_storage] (ASSUME `hol_flag_storage bw m ctx nms tys`) in
  MAP_EVERY ASSUME_TAC (CONJUNCTS old) THEN
  let layout = ASSUME `tab_layout hol_flag_layout bw ctl nctl cfr` in
  let flag_region = CONJUNCT1 (CONV_RULE NUM_REDUCE_CONV (MATCH_MP TAB_LAYOUT_SLOT
    (CONJ layout (CONJUNCT1(CONJUNCT2 HOL_FLAG_LAYOUT_SLOTS))))) in
  ASSUME_TAC flag_region THEN
  SUBGOAL_THEN `!i. 8 * i + 8 <= val(bw 37) ==> pl_mw m' (bw 36) i = pl_mw m (bw 36) i` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC PL_MW_REGION THEN EXISTS_TAC `val(bw 37:int64)` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `hol_decl_flags ctx (APPEND nms extra) tys (pl_mw m (bw 36))` ASSUME_TAC THENL
   [MATCH_MP_TAC HOL_DECL_FLAGS_APPEND_NAMES THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[hol_flag_storage] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(REWRITE_RULE[APPEND_NIL] (SPECL [`ctx:hupdate list`; `APPEND nms extra:string list`;
       `tys:(num#num#num)list`; `[]:(num#num#num)list`; `pl_mw m (bw 36)`; `pl_mw m' (bw 36)`]
       HOL_DECL_FLAGS_EXTEND_TYPES)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `2 * LENGTH(APPEND nms (extra:string list)) <= i` THEN
    REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC]);;

(* A last-step store publishes one flag and preserves the zero tail. *)
let HOL_FLAG_STORAGE_WRITE = prove
 (`!bw m m' ctx nms tys ctx' r field value.
     hol_flag_storage bw m ctx nms tys /\ r < LENGTH nms /\ field < 2 /\
     pl_mw m' (bw 50) 0 = pl_mw m (bw 50) 0 /\
     (!i. 8 * i + 8 <= val(bw 37) ==> pl_mw m' (bw 36) i =
          (if i = 2 * r + field then value else pl_mw m (bw 36) i)) /\
     hol_decl_flags ctx' nms tys (\i. if i = 2 * r + field then value else pl_mw m (bw 36) i)
     ==> hol_flag_storage bw m' ctx' nms tys`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[hol_flag_storage] (ASSUME `hol_flag_storage bw m ctx nms tys`)) THEN
  REWRITE_TAC[hol_flag_storage] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(REWRITE_RULE[APPEND_NIL] (SPECL [`ctx':hupdate list`;`nms:string list`;
       `tys:(num#num#num)list`;`[]:(num#num#num)list`;
       `\i. if i = 2 * r + field then value else pl_mw m (bw 36) i`;
       `pl_mw m' (bw 36)`] HOL_DECL_FLAGS_EXTEND_TYPES)) THEN BETA_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    X_GEN_TAC `i:num` THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `~(i = 2 * r + field)` ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]]]);;

let HOL_FLAG_STORAGE_WRITE_TYPE = prove
 (`!bw m m' ctx nms tys dbs r arity.
     hol_flag_storage bw m ctx nms tys /\ nat_canon nms tys dbs /\ r < LENGTH nms /\
     pl_mw m' (bw 50) 0 = pl_mw m (bw 50) 0 /\
     (!i. 8 * i + 8 <= val(bw 37) ==> pl_mw m' (bw 36) i =
          (if i = 2 * r then 1 + 8 * arity else pl_mw m (bw 36) i))
     ==> hol_flag_storage bw m' (CONS (HNewType (EL r nms) arity) ctx) nms tys`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[hol_flag_storage] (ASSUME `hol_flag_storage bw m ctx nms tys`)) THEN
  MATCH_MP_TAC(REWRITE_RULE[ADD_CLAUSES;LT] (SPECL [`bw:num->int64`;`m:int64->byte`;`m':int64->byte`;
    `ctx:hupdate list`;`nms:string list`;`tys:(num#num#num)list`;
    `CONS (HNewType (EL r nms) arity) ctx`;`r:num`;`0`;`1 + 8 * arity`] HOL_FLAG_STORAGE_WRITE)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(SPECL [`ctx:hupdate list`;`nms:string list`;`tys:(num#num#num)list`;`dbs:(num#num#num)list`;
    `pl_mw m (bw 36)`;`\i. if i = 2 * r then 1 + 8 * arity else pl_mw m (bw 36) i`;
    `r:num`;`arity:num`] HOL_DECL_FLAGS_WRITE_TYPE) THEN BETA_TAC THEN ASM_REWRITE_TAC[]);;

let HOL_FLAG_STORAGE_WRITE_CONSTANT = prove
 (`!bw m m' ctx nms tys dbs r row ty.
     hol_flag_storage bw m ctx nms tys /\ nat_canon nms tys dbs /\ r < LENGTH nms /\ fdty nms tys row ty /\
     pl_mw m' (bw 50) 0 = pl_mw m (bw 50) 0 /\
     (!i. 8 * i + 8 <= val(bw 37) ==> pl_mw m' (bw 36) i =
          (if i = 2 * r + 1 then 1 + 8 * row else pl_mw m (bw 36) i))
     ==> hol_flag_storage bw m' (CONS (HNewConst (EL r nms) ty) ctx) nms tys`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[hol_flag_storage] (ASSUME `hol_flag_storage bw m ctx nms tys`)) THEN
  MATCH_MP_TAC(SPECL [`bw:num->int64`;`m:int64->byte`;`m':int64->byte`;`ctx:hupdate list`;`nms:string list`;
    `tys:(num#num#num)list`;`CONS (HNewConst (EL r nms) ty) ctx`;`r:num`;`1`;`1 + 8 * row`]
    HOL_FLAG_STORAGE_WRITE) THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(SPECL [`ctx:hupdate list`;`nms:string list`;`tys:(num#num#num)list`;`dbs:(num#num#num)list`;
    `pl_mw m (bw 36)`;`\i. if i = 2 * r + 1 then 1 + 8 * row else pl_mw m (bw 36) i`;
    `r:num`;`row:num`;`ty:holtype`] HOL_DECL_FLAGS_WRITE_CONSTANT) THEN BETA_TAC THEN ASM_REWRITE_TAC[]);;

let TAB_DECLARATION_MEM_CONTEXT = prove
 (`!d inp bw m ctx ctx' nms tys ntms dbs ths nmap ymap drops pol.
    tab_mem hol_tables inp bw m (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) d <=>
    tab_mem hol_tables inp bw m (ctx',nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) d`,
  let get_word = SPEC_ALL hol_tw in
  let words = ABS (rand(lhand(concl get_word))) get_word in
  let words = GEN_ALL(TRANS (SYM(ETA_CONV(lhand(concl words)))) words) in
  MATCH_MP_TAC tabdesc_INDUCT THEN
  REWRITE_TAC[hol_tables;tab_mem;hol_trow;words;hol_tn;hol_tdrop]);;

let TAB_DECLARATION_REL_CONTEXT = prove
 (`!L inp bw ctl nctl cfr m cw ctx ctx' nms tys ntms dbs ths nmap ymap drops pol stk.
    tab_rel hol_tables L inp bw ctl nctl cfr m
      (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) <=>
    tab_rel hol_tables L inp bw ctl nctl cfr m
      (cw,(ctx',nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tab_rel;GSYM ALL_MEM] THEN
  MESON_TAC[TAB_DECLARATION_MEM_CONTEXT]);;

let HOL_FLAG_SLOT_SEPARATE = prove
 (`!bw ctl nctl cfr j a.
     tab_layout hol_flag_layout bw ctl nctl cfr /\ MEM j (tab_slots hol_layout) /\
     drv_in a (bw j) (val(bw(j + 1)))
     ==> ~drv_in a (bw 36) (val(bw 37))`,
  let outside = prove (`~MEM 36 (tab_slots hol_layout)`,
    REWRITE_TAC[hol_layout;hol_layout_old;tab_slots;ITLIST;tab_dslots;APPEND;MEM] THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[APPEND;MEM] THEN
    CONV_TAC NUM_REDUCE_CONV) in
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC DRV_APART_IN THEN
  MAP_EVERY EXISTS_TAC [`bw(j:num):int64`;`val(bw(j + 1):int64)`] THEN ASM_REWRITE_TAC[] THEN
  DISJ1_TAC THEN MP_TAC(REWRITE_RULE[tab_layout] (ASSUME `tab_layout hol_flag_layout bw ctl nctl cfr`)) THEN
  DISCH_THEN(MP_TAC o SPECL [`j:num`;`36`] o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[HOL_FLAG_LAYOUT_SLOTS;ARITH_RULE `36 + 1 = 37`] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[outside];SIMP_TAC[]]);;

let TAB_DECLARATION_PUBLISH_FRAME = prove
 (`!inp bw ctl nctl cfr budget st m used t k u cw (s:nstate) stk.
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m (cw,s,stk) /\
     tab_layout hol_flag_layout bw ctl nctl cfr /\ val(EL 1 st) = 36 /\
     val(EL 17 st) < nctl /\ 6 < val(EL 17 st) /\
     drv_child bw ctl budget cfr st m used t /\ tisa_entry_ok put_word t /\ tisa_run put_word t = TStop k u
     ==> tab_rel hol_tables hol_layout inp bw ctl nctl cfr (drv_after ctl st u)
           (pl_set cw (val(EL 17 st)) (val(tisa_fword u 19)),s,stk)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let layout = ASSUME `tab_layout hol_flag_layout bw ctl nctl cfr` in
  STRIP_ASSUME_TAC(REWRITE_RULE[tab_layout] layout) THEN
  SUBGOAL_THEN `!a. ~drv_stack cfr a /\ ~drv_in a (bw 36) (val(bw 37)) /\
       ~drv_in a (word_add ctl (word(8 * val(EL 17 (st:int64 list))))) 8
       ==> drv_after ctl st u a = (m:int64->byte) a` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(SPECL [`put_word:tisa_prog`;`[36]`;`bw:num->int64`;`ctl:int64`;`nctl:num`;
      `budget:int64`;`cfr:int64`;`st:int64 list`;`m:int64->byte`;`used:int64`;`t:tisa_state`;
      `k:num`;`u:tisa_state`;`a:int64`] TAB_CALL_KEEPS) THEN
    ASM_REWRITE_TAC[PUT_WORD_LEAF_WF;PUT_WORD_RW;FORALL_UNWIND_THM2;MEM] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`hol_tables`;`hol_layout:tabdesc list`;`inp:num list`;`bw:num->int64`;`ctl:int64`;
     `nctl:num`;`cfr:int64`;`m:int64->byte`;`drv_after ctl st u`;`cw:num->num`;`s:nstate`;`stk:num list`;
     `val(EL 17 (st:int64 list))`;`tisa_fword u 19`] TAB_REL_AGREE) THEN
  ASM_REWRITE_TAC[drv_after;DRV_WORD_WRITE_SAME] THEN REWRITE_TAC[GSYM drv_after] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    MP_TAC(SPECL [`hol_layout:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;`j:num`;
      `val(EL 17 (st:int64 list))`;`a:int64`] TAB_SLOT_ADDR) THEN
    ASM_REWRITE_TAC[MATCH_MP HOL_FLAG_LAYOUT_BASE layout] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;`j:num`;`a:int64`]
      HOL_FLAG_SLOT_SEPARATE) THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(SPECL [`hol_flag_layout:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;
         `cfr:int64`;`a:int64`] TAB_CTL_ADDR) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC DRV_APART_IN THEN
      MAP_EVERY EXISTS_TAC [`ctl:int64`;`8 * nctl`] THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
      MP_TAC(CONJUNCT1(CONJUNCT2 HOL_FLAG_LAYOUT_SLOTS)) THEN DISCH_TAC THEN
      MP_TAC(SPECL [`hol_flag_layout:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;`36`]
        TAB_LAYOUT_SLOT) THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]]]);;

let TAB_DECLARATION_READ_CALL = prove
 (`!inp bw ctl nctl cfr budget st m used t k u cw ctx nms tys ntms dbs ths nmap ymap drops pol stk.
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m
       (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     tab_layout hol_flag_layout bw ctl nctl cfr /\ hol_flag_storage bw m ctx nms tys /\
     val(EL 1 st) = 36 /\ val(EL 2 st) = 50 /\
     (!f. 10 <= f /\ f < 18 ==> val(EL f st) < nctl) /\ 6 < val(EL 17 st) /\
     cw(val(EL 10 st)) < LENGTH nms /\ cw(val(EL 11 st)) < 2 /\ cw(val(EL 12 st)) = 2 /\
     drv_child bw ctl budget cfr st m used t /\ tisa_entry_ok row_word t /\ tisa_run row_word t = TStop k u
     ==> k = 1 /\ tisa_fword u 18 = word 1 /\ tisa_fword u 21 = used /\
         val(tisa_fword u 19) = pl_mw m (bw 36) (2 * cw(val(EL 10 st)) + cw(val(EL 11 st))) /\
         tab_rel hol_tables hol_layout inp bw ctl nctl cfr (drv_after ctl st u)
           (pl_set cw (val(EL 17 st)) (val(tisa_fword u 19)),
            (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let flags = ASSUME `hol_flag_storage bw m ctx nms tys` in
  ASSUME_TAC(MATCH_MP HOL_FLAG_STORAGE_ROWTAB flags) THEN
  ASSUME_TAC(CONJUNCT1(REWRITE_RULE[hol_flag_storage] flags)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tab_rel] o check (is_const_app "tab_rel" o concl)) THEN
  STRIP_ASSUME_TAC(CONJUNCT2 HOL_FLAG_LAYOUT_SLOTS) THEN
  MP_TAC(SPECL [`hol_flag_layout:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;
    `st:int64 list`;`m:int64->byte`;`used:int64`;`t:tisa_state`;`k:num`;`u:tisa_state`;`cw:num->num`;
    `36`;`50`;`2`;`\i w. pl_mw m (bw 36) (2 * i + w)`;`LENGTH(nms:string list)`] TAB_SEM_ROWW) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[pl_roww] THEN BETA_TAC THEN STRIP_TAC THEN
  let ro = prove(`!r. ~tisa_rw (tisa_decls row_word) r`,
    MATCH_MP_TAC PL_DECLS_RO THEN REWRITE_TAC[ROW_WORD_DECLS;ALL;FST]) in
  MP_TAC(SPECL [`t:tisa_state`;`k:num`;`u:tisa_state`] PL_ROW_WORD_STATUS) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 < 8`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `21` o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[drv_child] o
    check (is_const_app "drv_child" o concl)) THEN
  REWRITE_TAC[drv_fw] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASSUME_TAC(MP (SPEC `17`
    (ASSUME `!f. 10 <= f /\ f < 18 ==> val(EL f (st:int64 list)) < nctl`))
    (ARITH_RULE `10 <= 17 /\ 17 < 18`)) THEN
  MP_TAC(ISPECL [`hol_tables`;`hol_layout:tabdesc list`;`inp:num list`;`bw:num->int64`;`ctl:int64`;
    `nctl:num`;`budget:int64`;`cfr:int64`;`st:int64 list`;`m:int64->byte`;`used:int64`;
    `t:tisa_state`;`row_word:tisa_prog`;`k:num`;`u:tisa_state`;`cw:num->num`;
    `(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol):nstate`;`stk:num list`] TAB_REL_RO_STEP) THEN
  ASM_REWRITE_TAC[ROW_WORD_LEAF_WF;ro]);;

let TAB_DECLARATION_PUT_CALL = prove
 (`!inp bw ctl nctl cfr budget st m used t k u cw ctx nms tys ntms dbs ths nmap ymap drops pol stk.
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m
       (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     tab_layout hol_flag_layout bw ctl nctl cfr /\ hol_flag_storage bw m ctx nms tys /\
     val(EL 1 st) = 36 /\ val(EL 2 st) = 50 /\
     (!f. 10 <= f /\ f < 18 ==> val(EL f st) < nctl) /\ 6 < val(EL 17 st) /\
     cw(val(EL 10 st)) < LENGTH nms /\ cw(val(EL 12 st)) = 2 /\ cw(val(EL 13 st)) < 2 /\
     drv_child bw ctl budget cfr st m used t /\ tisa_entry_ok put_word t /\ tisa_run put_word t = TStop k u
     ==> k = 1 /\ tisa_fword u 18 = word 1 /\ tisa_fword u 21 = used /\
         val(tisa_fword u 19) = cw(val(EL 11 st)) /\
         pl_mw (drv_after ctl st u) (bw 50) 0 = pl_mw m (bw 50) 0 /\
         (!i. 8 * i + 8 <= val(bw 37) ==> pl_mw (drv_after ctl st u) (bw 36) i =
             if i = 2 * cw(val(EL 10 st)) + cw(val(EL 13 st))
             then cw(val(EL 11 st)) else pl_mw m (bw 36) i) /\
         tab_rel hol_tables hol_layout inp bw ctl nctl cfr (drv_after ctl st u)
           (pl_set cw (val(EL 17 st)) (val(tisa_fword u 19)),
            (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[hol_flag_storage] (ASSUME `hol_flag_storage bw m ctx nms tys`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tab_rel] o check (is_const_app "tab_rel" o concl)) THEN
  STRIP_ASSUME_TAC(CONJUNCT2 HOL_FLAG_LAYOUT_SLOTS) THEN
  ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV (MP (SPEC `17`
    (ASSUME `!f. 10 <= f /\ f < 18 ==> val(EL f (st:int64 list)) < nctl`))
    (ARITH_RULE `10 <= 17 /\ 17 < 18`))) THEN
  MP_TAC(SPECL [`hol_flag_layout:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;
    `st:int64 list`;`m:int64->byte`;`used:int64`;`cw:num->num`;`t:tisa_state`;`k:num`;`u:tisa_state`;
    `36`;`50`;`LENGTH(nms:string list)`] TAB_PUT_WORD_CALL) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN BETA_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[ARITH_RULE `8 * 2 * x = 16 * x`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`inp:num list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;`budget:int64`;
    `st:int64 list`;`m:int64->byte`;`used:int64`;`t:tisa_state`;`k:num`;`u:tisa_state`;`cw:num->num`;
    `(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol):nstate`;`stk:num list`] TAB_DECLARATION_PUBLISH_FRAME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  let name = prove(`MEM (NameTab 44) hol_layout`,REWRITE_TAC[hol_layout;MEM_APPEND;MEM]) in
  MP_TAC(SPECL [`hol_layout:tabdesc list`;`inp:num list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;
    `cfr:int64`;`drv_after ctl st u`;`pl_set cw (val(EL 17 (st:int64 list))) (val(tisa_fword u 19))`;
    `(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol):nstate`;`stk:num list`] TAB_HOL_NAME_HEADER) THEN
  ASM_REWRITE_TAC[name;FST;SND] THEN SIMP_TAC[]);;

let HOL_DECLARATION_FRESH_WORDS = prove
 (`!bw m ctx nms tys r.
     hol_flag_storage bw m ctx nms tys /\ r < LENGTH nms
     ==> (pl_mw m (bw 36) (2 * r) = 0 <=> hlookup (htype_list ctx) (EL r nms) = NONE) /\
         (pl_mw m (bw 36) (2 * r + 1) = 0 <=> hlookup (hconst_list ctx) (EL r nms) = NONE)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o REWRITE_RULE[hol_flag_storage;hol_decl_flags]) ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `r < LENGTH(nms:string list)`) o SPEC `r:num` o
    check (fun th -> is_forall(concl th) && tab_has_const "hol_const_flag" (concl th))) THEN
  STRUCT_CASES_TAC(ISPEC `hlookup (htype_list ctx) (EL r nms):num option` (cases "option")) THEN
  STRUCT_CASES_TAC(ISPEC `hlookup (hconst_list ctx) (EL r nms):holtype option` (cases "option")) THEN
  REWRITE_TAC[hol_type_flag;hol_const_flag;option_DISTINCT;ARITH_RULE `~(1 + 8 * a = 0)`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `~(1 + 8 * a = 0)`]);;

(* The driver publishes the payload and advances one step on either flag call. *)
let TAB_DECLARATION_READ_DRV = prove
 (`!inp progs bw ctl nctl cfr budget st i m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk.
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m
       (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     tab_layout hol_flag_layout bw ctl nctl cfr /\ hol_flag_storage bw m ctx nms tys /\
     progs(val(EL 0 st)) = row_word /\ val(EL 1 st) = 36 /\ val(EL 2 st) = 50 /\
     (!f. 10 <= f /\ f < 18 ==> val(EL f st) < nctl) /\ 6 < val(EL 17 st) /\
     cw(val(EL 10 st)) < LENGTH nms /\ cw(val(EL 11 st)) < 2 /\ cw(val(EL 12 st)) = 2 /\
     ~(val budget < val used) /\ drv_sem progs bw ctl budget cfr [st] i m used res
     ==> FST res = word 1 /\ FST(SND res) = i + 1 /\ SND(SND(SND res)) = used /\
         tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res)))
           (pl_set cw (val(EL 17 st)) (pl_mw m (bw 36) (2 * cw(val(EL 10 st)) + cw(val(EL 11 st)))),
            (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[drv_sem] o check (is_const_app "drv_sem" o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:tisa_state` (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "read-result"))))))) THEN
  MP_TAC(SPECL ([`inp:num list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;`budget:int64`;
    `st:int64 list`;`m:int64->byte`;`used:int64`;`t:tisa_state`;`k:num`;`u:tisa_state`;`cw:num->num`] @
    pl_ns_vars @ [`stk:num list`]) TAB_DECLARATION_READ_CALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(RULE_ASSUM_TAC o (fun th -> REWRITE_RULE[th]) o
    check (fun th -> is_eq(concl th) && lhand(concl th) = `val(tisa_fword u 19)`)) THEN
  USE_THEN "read-result" (MP_TAC o REWRITE_RULE[ASSUME `tisa_fword u 18 = word 1`]) THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[FST;SND]);;

let TAB_DECLARATION_PUT_DRV = prove
 (`!inp progs bw ctl nctl cfr budget st i m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk.
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m
       (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     tab_layout hol_flag_layout bw ctl nctl cfr /\ hol_flag_storage bw m ctx nms tys /\
     progs(val(EL 0 st)) = put_word /\ val(EL 1 st) = 36 /\ val(EL 2 st) = 50 /\
     (!f. 10 <= f /\ f < 18 ==> val(EL f st) < nctl) /\ 6 < val(EL 17 st) /\
     cw(val(EL 10 st)) < LENGTH nms /\ cw(val(EL 12 st)) = 2 /\ cw(val(EL 13 st)) < 2 /\
     ~(val budget < val used) /\ drv_sem progs bw ctl budget cfr [st] i m used res
     ==> FST res = word 1 /\ FST(SND res) = i + 1 /\ SND(SND(SND res)) = used /\
         pl_mw (FST(SND(SND res))) (bw 50) 0 = pl_mw m (bw 50) 0 /\
         (!j. 8 * j + 8 <= val(bw 37) ==> pl_mw (FST(SND(SND res))) (bw 36) j =
             if j = 2 * cw(val(EL 10 st)) + cw(val(EL 13 st))
             then cw(val(EL 11 st)) else pl_mw m (bw 36) j) /\
         tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res)))
           (pl_set cw (val(EL 17 st)) (cw(val(EL 11 st))),
            (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[drv_sem] o check (is_const_app "drv_sem" o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:tisa_state` (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "put-result"))))))) THEN
  MP_TAC(SPECL ([`inp:num list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;`budget:int64`;
    `st:int64 list`;`m:int64->byte`;`used:int64`;`t:tisa_state`;`k:num`;`u:tisa_state`;`cw:num->num`] @
    pl_ns_vars @ [`stk:num list`]) TAB_DECLARATION_PUT_CALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(RULE_ASSUM_TAC o (fun th -> REWRITE_RULE[th]) o
    check (fun th -> is_eq(concl th) && lhand(concl th) = `val(tisa_fword u 19)`)) THEN
  USE_THEN "put-result" (MP_TAC o REWRITE_RULE[ASSUME `tisa_fword u 18 = word 1`]) THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[FST;SND]);;
