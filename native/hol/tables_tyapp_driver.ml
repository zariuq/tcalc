(* The type-list call borrows the caller's counted operands and Y views. *)
needs "native/hol/tables_tyapp.ml";;
needs "native/hol/kernel_table_frames_load.ml";;
needs "native/leaves/ty_list/ty_list_guard.ml";;
needs "native/hol/tables_work_frame.ml";;

let TAB_CHILD_WORD_PREFIX = prove
 (`!L bw ctl nctl budget cfr st m used t r j n.
     drv_child bw ctl budget cfr st m used t /\ tab_layout L bw ctl nctl cfr /\
     r < 9 /\ val(EL (1 + r) st) = j /\ MEM j (tab_slots L) /\
     8 * n <= val(bw(j + 1))
     ==> 8 * n <= val(tisa_len t r) /\
         (!i. i < n ==> val(pl_w t r i) = pl_mw m (bw j) i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `st:int64 list`;`m:int64->byte`;`used:int64`;`t:tisa_state`;`r:num`;`j:num`] PL_CHILD_REGION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`L:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;
    `st:int64 list`;`m:int64->byte`;`used:int64`;`t:tisa_state`;`r:num`;`j:num`;`i:num`] TAB_CHILD_W) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC;SIMP_TAC[]]);;

let TAB_TYAPP_CHILD_WORDS = prove
 (`!inp bw ctl nctl budget cfr m used cw ctx nms tys ntms dbs ths nmap ymap drops pol stk t.
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m
       (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     drv_child bw ctl budget cfr (EL 5 pl_plan_tyapp) m used t /\ 29 < nctl
     ==> val(tisa_fword t 22) = cw 13 /\ val(tisa_fword t 23) = cw 12 /\
         tisa_fword t 21 = used /\ tisa_fword t 20 = budget /\
         val(pl_w t 4 0) = LENGTH ymap /\
         8 * LENGTH ymap <= val(tisa_len t 3) /\
         8 * LENGTH ymap <= val(tisa_len t 5) /\
         8 * LENGTH stk <= val(tisa_len t 6) /\
         (!y. y < LENGTH ymap
              ==> val(pl_w t 3 y) = EL y ymap /\
                  (val(pl_w t 5 y) = 0 <=> ~MEM (1,y) drops)) /\
         (!i. i < LENGTH stk ==> val(pl_w t 6 i) = EL i stk)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tab_rel] o check (is_const_app "tab_rel" o concl)) THEN
  let table_fact d =
    FIRST_ASSUM(MP_TAC o SPEC d o REWRITE_RULE[GSYM ALL_MEM] o
      check (fun th -> is_const_app "ALL" (concl th) && tab_has_const "tab_mem" (concl th))) in
  table_fact `RowTab 24 26 1` THEN table_fact `MarkTab 28 24 26 1` THEN
  REWRITE_TAC[HOL_LAYOUT_MEMS;hol_tables;tab_mem;hol_twd;hol_trow;hol_tn;hol_tdrop] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[TAB_RTAB_SEQ;hol_tw;ARITH_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;
    `EL 5 pl_plan_tyapp:int64 list`;`m:int64->byte`;`used:int64`;`t:tisa_state`;`cw:num->num`] PL_CHILD_ARGS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `f = 10 \/ f = 11 \/ f = 12 \/ f = 13 \/ f = 14 \/ f = 15 \/ f = 16 \/ f = 17` MP_TAC THENL
     [ASM_ARITH_TAC;DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      REWRITE_TAC[TYAPP_PLAN_CALL;MAP] THEN CONV_TAC STEP_EL_CONV2 THEN ASM_ARITH_TAC];
    REWRITE_TAC[TYAPP_PLAN_CALL;MAP] THEN CONV_TAC STEP_EL_CONV2 THEN STRIP_TAC] THEN
  let slots = prove(`MEM 24 (tab_slots hol_layout) /\ MEM 26 (tab_slots hol_layout) /\
                     MEM 28 (tab_slots hol_layout) /\ MEM 40 (tab_slots hol_layout)`,
     REWRITE_TAC[tab_slots;hol_layout;hol_layout_old;ITLIST;tab_dslots;APPEND] THEN
     CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[APPEND;MEM] THEN CONV_TAC NUM_REDUCE_CONV) in
  let call = [`hol_layout:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;
    `EL 5 pl_plan_tyapp:int64 list`;`m:int64->byte`;`used:int64`;`t:tisa_state`] in
  let borrow theorem args =
    MP_TAC(SPECL (call @ args) theorem) THEN ASM_REWRITE_TAC[slots;TYAPP_PLAN_CALL;MAP] THEN
    CONV_TAC STEP_EL_CONV2 THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN STRIP_TAC in
  RULE_ASSUM_TAC(REWRITE_RULE[pl_rtab;pl_stk;MULT_CLAUSES;ARITH_RULE `24 + 1 = 25`]) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  borrow TAB_CHILD_W [`4`;`26`;`0`] THEN
  MAP_EVERY (borrow TAB_CHILD_WORD_PREFIX)
    [[`3`;`24`;`LENGTH (ymap:num list)`];[`5`;`28`;`LENGTH (ymap:num list)`];
     [`6`;`40`;`LENGTH (stk:num list)`]] THEN
  SUBGOAL_THEN `!y. y < LENGTH ymap ==> pl_mw m (bw 24) y = EL y (ymap:num list)` ASSUME_TAC THENL
   [X_GEN_TAC `y:num` THEN DISCH_TAC THEN
    (let cell = SPECL [`y:num`;`0`] (ASSUME `!i w. i < LENGTH ymap /\ w < 1
         ==> pl_mw m (bw 24) (i + w) = EL i (ymap:num list)`) in
     ACCEPT_TAC(REWRITE_RULE[ADD_CLAUSES]
       (MP cell (CONJ (ASSUME `y < LENGTH (ymap:num list)`) (ARITH_RULE `0 < 1`)))));
    ASM_SIMP_TAC[]]);;

let TAB_TYAPP_OPERAND_SLICE = prove
 (`!t cw stk ymap drops.
      val(tisa_fword t 22) = cw 13 /\ val(tisa_fword t 23) = cw 12 /\
      cw 13 = 0 /\ cw 12 = LENGTH stk /\
      (!y. y < LENGTH ymap ==> val(pl_w t 3 y) = EL y ymap) /\
      (!i. i < LENGTH stk ==> val(pl_w t 6 i) = EL i stk) /\
      ALL (\y. holr_live 1 y (LENGTH ymap) drops) stk
      ==> MAP (\y. val(pl_w t 3 y))
          (list_of_seq (\j. val(pl_w t 6 (val(tisa_fword t 22) + j))) (val(tisa_fword t 23))) =
          MAP (\y. EL y ymap) stk`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  SUBGOAL_THEN `list_of_seq (\i. val(pl_w t 6 i)) (LENGTH stk) = stk` SUBST1_TAC THENL
   [REWRITE_TAC[LIST_EQ;LENGTH_LIST_OF_SEQ] THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ];
    ASM_REWRITE_TAC[ADD_CLAUSES;LIST_EQ;LENGTH_MAP] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EL_MAP] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_EL;holr_live] o
     check (is_const_app "ALL" o concl)) THEN ASM_MESON_TAC[]]);;

let TAB_TYAPP_LIVE_LIST = prove
 (`!t stk (ymap:num list) drops.
     val(tisa_fword t 22) = 0 /\ val(tisa_fword t 23) = LENGTH stk /\
     val(pl_w t 4 0) = LENGTH ymap /\
     (!i. i < LENGTH stk ==> val(pl_w t 6 i) = EL i stk) /\
     (!y. y < LENGTH ymap ==> (val(pl_w t 5 y) = 0 <=> ~MEM (1,y) drops))
     ==> (ty_list_input_live t <=> ALL (\y. holr_live 1 y (LENGTH ymap) drops) stk)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ty_list_input_live;LET_DEF;LET_END_DEF;GSYM ALL_EL;holr_live;GSYM VAL_EQ_0] THEN
  ASM_SIMP_TAC[ADD_CLAUSES] THEN EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `EL i (stk:num list) < LENGTH(ymap:num list)` THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

let TAB_TYAPP_CHILD_TYPES = prove
 (`!inp bw ctl nctl budget cfr m used cw ctx nms tys ntms dbs ths nmap ymap drops pol stk t.
     pl_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m
       (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     drv_child bw ctl budget cfr (EL 5 pl_plan_tyapp) m used t
     ==> intern_ok t /\ val(intern_count t) = LENGTH tys /\
         pl_rows3 t 0 (val(intern_count t)) = tys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN PL_ROWS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tab_rel] o check (is_const_app "tab_rel" o concl)) THEN
  FIRST_ASSUM(MP_TAC o SPEC `KeyTab 0` o REWRITE_RULE[GSYM ALL_MEM] o
    check (fun th -> is_const_app "ALL" (concl th) && tab_has_const "tab_mem" (concl th))) THEN
  ASM_SIMP_TAC[HOL_LAYOUT_MEMS;ITAB_KEY_HOL] THEN
  REWRITE_TAC[hol_tables;tab_mem;hol_trow;hol_twd;hol_tw;hol_tn] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV LIST_OF_SEQ_CONV) THEN REWRITE_TAC[CONS_11;hol_tw;ARITH_EQ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `pl_itab bw 0 m tys` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ITAB_KEY_HOL] THEN EXISTS_TAC `t':tisa_state` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  let slots = REWRITE_RULE[tab_dslots;ALL;ARITH_EQ]
    (MATCH_MP TAB_DESC_SLOTS (el 0 (CONJUNCTS HOL_LAYOUT_MEMS))) in
  MP_TAC(SPECL [`hol_layout:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;
    `EL 5 pl_plan_tyapp:int64 list`;`m:int64->byte`;`used:int64`;`t:tisa_state`;`0`] TAB_I16_CHILD) THEN
  ASM_REWRITE_TAC[slots;TYAPP_PLAN_CALL;MAP;ARITH_EQ] THEN CONV_TAC STEP_EL_CONV2 THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
  MP_TAC(SPECL [`bw:num->int64`;`0`;`m:int64->byte`;`tys:(num#num#num)list`;`t:tisa_state`] PL_ITAB_STATE) THEN
  REWRITE_TAC[ADD_CLAUSES;ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LIST_EQ;pl_rows3;LENGTH_LIST_OF_SEQ] THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ;intern_word;GSYM pl_w]);;

let TAB_TYAPP_CHILD_MAP_OK = prove
 (`!t cw ctx nms tys ntms dbs ths nmap ymap drops pol stk.
     pl_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     val(intern_count t) = LENGTH tys /\ val(pl_w t 4 0) = LENGTH ymap /\
     (!y. y < LENGTH ymap ==> val(pl_w t 3 y) = EL y ymap)
     ==> ty_list_live_map_ok t (val(ty_list_word t 2 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  PL_INV_ASM(fun th -> LABEL_TAC "type-map" (CONJUNCT2(MATCH_MP TAB_HOL_MAPS th))) THEN
  let count = REWRITE_RULE[MULT_CLAUSES] (SPECL [`t:tisa_state`;`4`;`0`] pl_w) in
  REWRITE_TAC[ty_list_live_map_ok;GSYM TY_LIST_INTERN_COUNT_WORD;ty_list_word;GSYM count;GSYM pl_w] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  USE_THEN "type-map" (MP_TAC o SPEC `y:num`) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let TAB_TYAPP_PREPARED_TYPES = prove
 (`!inp bw ctl nctl budget cfr m used cw ctx nms tys ntms dbs ths nmap ymap drops pol stk t k u.
     pl_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m
       (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     drv_child bw ctl budget cfr (EL 5 pl_plan_tyapp) m used t /\ 29 < nctl /\
     cw 13 = 0 /\ cw 12 = LENGTH stk /\
     tisa_entry_ok ty_list t /\ tisa_run ty_list t = TStop k u
     ==> intern_ok u /\ tisa_fword u 18 = word k /\ (k = 0 \/ k = 1 \/ k = 2) /\
         (k = 0 <=> ~ALL (\y. holr_live 1 y (LENGTH ymap) drops) stk) /\
         ?mt. pl_rows3 u 0 (val(intern_count u)) = APPEND tys mt /\
              (~(k = 1) ==> mt = []) /\
              (k = 1 ==> ALL (\y. holr_live 1 y (LENGTH ymap) drops) stk /\
                 pl_tyids (APPEND tys mt) (val(tisa_fword u 19)) (MAP (\y. EL y ymap) stk) /\
                 pl_ty_cells_new (LENGTH tys) (APPEND tys mt) (\a. MEM a (MAP (\y. EL y ymap) stk)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let args = [`inp:num list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;
    `cfr:int64`;`m:int64->byte`;`used:int64`;`cw:num->num`] @ pl_ns_vars @ [`stk:num list`;`t:tisa_state`] in
  let split_pair = TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)` in
  MP_TAC(SPECL args TAB_TYAPP_CHILD_TYPES) THEN
  MP_TAC(SPECL args TAB_TYAPP_CHILD_WORDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN((REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) o REWRITE_RULE[split_pair;FORALL_AND_THM]) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ty_list_live_map_ok t (val(ty_list_word t 2 0))` ASSUME_TAC THENL
   [MP_TAC(SPECL ([`t:tisa_state`;`cw:num->num`] @ pl_ns_vars @ [`stk:num list`]) TAB_TYAPP_CHILD_MAP_OK) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_layout_fits t` ASSUME_TAC THENL
   [(let count = REWRITE_RULE[MULT_CLAUSES] (SPECL [`t:tisa_state`;`4`;`0`] pl_w) in
     REWRITE_TAC[ty_list_layout_fits;ty_list_word;GSYM count] THEN
     ASM_SIMP_TAC[LE_RDIV_EQ;ARITH_EQ;ADD_CLAUSES]);
    ALL_TAC] THEN
  SUBGOAL_THEN `ty_list_input_live t <=> ALL (\y. holr_live 1 y (LENGTH (ymap:num list)) drops) stk` ASSUME_TAC THENL
   [MP_TAC(SPECL [`t:tisa_state`;`stk:num list`;`ymap:num list`;`drops:(num#num)list`] TAB_TYAPP_LIVE_LIST) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t:tisa_state`;`k:num`;`u:tisa_state`] TY_LIST_REFUSED_IFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  let call = SPECL [`t:tisa_state`;`k:num`;`u:tisa_state`] TY_LIST_RETURN_TYPED in
  MP_TAC call THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `mt:(num#num#num)list`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "typed-return"))))))) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `mt:(num#num#num)list` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `ALL (\y. holr_live 1 y (LENGTH (ymap:num list)) drops) stk` ASSUME_TAC THENL
   [MP_TAC(SPECL [`t:tisa_state`;`u:tisa_state`] TY_LIST_FIRED_LIVE) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t:tisa_state`;`cw:num->num`;`stk:num list`;`ymap:num list`;
                `drops:(num#num)list`] TAB_TYAPP_OPERAND_SLICE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "typed-return" (fun th ->
    MP_TAC(CONV_RULE (TOP_DEPTH_CONV BETA_CONV)
      (REWRITE_RULE[LET_DEF;LET_END_DEF] (MP th (REFL `1`))))) THEN
  ASM_REWRITE_TAC[]);;

let TYAPP_WRITE_SLOTS = prove
 (`!r. tisa_rw (tisa_decls ty_list) r
       ==> MEM (val(EL (1 + r) (EL 5 pl_plan_tyapp))) [0;2;4;42]`,
  REWRITE_TAC[TY_LIST_DECLS;TYAPP_PLAN_CALL;tisa_rw;LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP (ARITH_RULE `r < 8 ==> r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/
                                                 r = 4 \/ r = 5 \/ r = 6 \/ r = 7`)
                 (ASSUME `r < 8`)) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE(STEP_EL_CONV2 THENC REWRITE_CONV[FST;ARITH_EQ])) THEN
  REWRITE_TAC[MEM;MAP] THEN CONV_TAC STEP_EL_CONV2 THEN ASM_REWRITE_TAC[]);;

let TAB_TYAPP_TYPES_MEM = prove
 (`!inp bw m ctx nms tys ntms dbs ths nmap ymap drops pol.
     (!i. i < LENGTH tys ==> FST(EL i tys) < 8)
     ==> (tab_mem hol_tables inp bw m (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) (KeyTab 0) <=>
          16 <= val(bw 1) /\ 8 <= val(bw 3) /\ 8 <= val(bw 5) /\ pl_itab bw 0 m tys)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[ITAB_KEY_HOL] THEN
  REWRITE_TAC[hol_tables;tab_mem;hol_trow;hol_twd;hol_tw;hol_tn] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV LIST_OF_SEQ_CONV) THEN REWRITE_TAC[CONS_11;hol_tw;ARITH_EQ]);;

let TAB_TYAPP_TYPES_FRAME = prove
 (`!ctx nms tys tys' ntms dbs ths nmap ymap drops pol.
     tab_frame hol_tables 0 4 (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol)
                              (ctx,nms,tys',ntms,dbs,ths,nmap,ymap,drops,pol)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tab_frame;hol_tables] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;hol_trow] THEN HOL_FRAME_TAC;
    X_GEN_TAC `c:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[hol_tn];
    REWRITE_TAC[FUN_EQ_THM;hol_tdrop]]);;

let TYAPP_ROW_TAGS = prove
 (`!u r n i. i < LENGTH(pl_rows3 u r n) ==> FST(EL i (pl_rows3 u r n)) < 8`,
  REWRITE_TAC[pl_rows3;LENGTH_LIST_OF_SEQ] THEN SIMP_TAC[EL_LIST_OF_SEQ;FST;MOD_LT_EQ;ARITH_EQ]);;

(* The published type rows and the leaf's receipt are visible to later steps. *)
let TAB_TYAPP_UPDATE = prove
 (`!inp bw ctl nctl budget cfr m used cw ctx nms tys ntms dbs ths nmap ymap drops pol stk t k u.
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     29 < nctl /\ drv_child bw ctl budget cfr (EL 5 pl_plan_tyapp) m used t /\
     tisa_entry_ok ty_list t /\ tisa_run ty_list t = TStop k u /\ intern_ok u
     ==> tab_rel hol_tables hol_layout inp bw ctl nctl cfr (drv_after ctl (EL 5 pl_plan_tyapp) u)
          (pl_set cw 29 (val(tisa_fword u 19)),
           (ctx,nms,pl_rows3 u 0 (val(intern_count u)),ntms,dbs,ths,nmap,ymap,drops,pol),stk)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TAB_REL_LAYOUT o check (is_const_app "tab_rel" o concl)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tab_rel] o check (is_const_app "tab_rel" o concl)) THEN
  ASSUME_TAC(el 0 (CONJUNCTS HOL_LAYOUT_MEMS)) THEN TAB_DESC_TAC `KeyTab 0` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONV_RULE NUM_REDUCE_CONV o REWRITE_RULE[hol_tables;tab_mem] o
    check (fun th -> is_const_app "tab_mem" (concl th) && rand(concl th) = `KeyTab 0`)) THEN
  MP_TAC(SPECL [`hol_layout:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;
    `EL 5 pl_plan_tyapp:int64 list`;`m:int64->byte`;`used:int64`;`t:tisa_state`;`k:num`;`u:tisa_state`;
    `0`;`ty_list:tisa_prog`] TAB_KEY_AFTER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[TY_LIST_LEAF_WF;ADD_CLAUSES] THEN
    REWRITE_TAC[TYAPP_PLAN_CALL;MAP] THEN CONV_TAC STEP_EL_CONV2 THEN ASM_REWRITE_TAC[];
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o REWRITE_RULE[ADD_CLAUSES])] THEN
  MATCH_MP_TAC TAB_REL_UPDATE_WORK THEN
  MAP_EVERY EXISTS_TAC [`m:int64->byte`;`(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol):nstate`;
                       `KeyTab 0`;`0`;`4`] THEN
  ASM_REWRITE_TAC[HOL_LAYOUT_WF;TAB_TYAPP_TYPES_FRAME;tab_table;distinctness "tabdesc";
                  ADD_CLAUSES;ARITH_EQ;ARITH_RULE `6 < 29`] THEN
  let payload = prove(`val(EL 17 (EL 5 pl_plan_tyapp)) = 29`,
    REWRITE_TAC[TYAPP_PLAN_CALL;MAP] THEN CONV_TAC STEP_EL_CONV2) in
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TAB_CALL_KEEPS THEN
    MAP_EVERY EXISTS_TAC [`ty_list:tisa_prog`;`[0;2;4;42]:num list`;`bw:num->int64`;`nctl:num`;
      `budget:int64`;`cfr:int64`;`used:int64`;`t:tisa_state`;`k:num`] THEN
    ASM_REWRITE_TAC[TYAPP_WRITE_SLOTS;TY_LIST_LEAF_WF;payload] THEN
    X_GEN_TAC `j:num` THEN REWRITE_TAC[MEM] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    CONV_TAC NUM_REDUCE_CONV THEN TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
    W(fun (asl,w) ->
      let slot = rand(el 1 (snd(strip_comb(dest_neg w)))) in
      let frame = snd(find (fun (_,th) -> is_forall(concl th) &&
        tab_has_const "tab_dslots" (concl th) && tab_has_const "drv_in" (concl th)) asl) in
      MP_TAC(SPEC slot frame)) THEN
    REWRITE_TAC[tab_dslots;MEM] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    REWRITE_TAC[drv_after;payload;DRV_WORD_WRITE_SAME];
    ASM_SIMP_TAC[TAB_TYAPP_TYPES_MEM;TYAPP_ROW_TAGS] THEN
    MATCH_MP_TAC TAB_ITAB_OF_PACKED_ROWS THEN ASM_REWRITE_TAC[ADD_CLAUSES];
    REWRITE_TAC[hol_layout;hol_layout_old;APPEND;MEM;injectivity "tabdesc";distinctness "tabdesc"] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let TAB_TYAPP_LIST_STEP = prove
 (`!inp progs bw ctl nctl budget cfr i m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk.
     progs 11 = ty_list /\ 29 < nctl /\ ~(val budget < val used) /\
     cw 13 = 0 /\ cw 12 = LENGTH stk /\
     pl_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     drv_sem progs bw ctl budget cfr [EL 5 pl_plan_tyapp] i m used res
     ==> ?k pay mt.
           (k = 0 \/ k = 1 \/ k = 2) /\ FST res = word k /\
           FST(SND res) = (if k = 1 then i + 1 else i) /\
           val used <= val(SND(SND(SND res))) /\ val(SND(SND(SND res))) <= val budget /\
           tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res)))
             (pl_set cw 29 pay,(ctx,nms,APPEND tys mt,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
           (!i. i < LENGTH(APPEND tys mt) ==> FST(EL i (APPEND tys mt)) < 8) /\
           keys_distinct (APPEND tys mt) /\ LENGTH(APPEND tys mt) < 2 EXP 60 /\
           (~(k = 1) ==> mt = []) /\ (k = 0 <=> ~ALL (\y. holr_live 1 y (LENGTH ymap) drops) stk) /\
           (k = 1 ==> ALL (\y. holr_live 1 y (LENGTH ymap) drops) stk /\
                     pl_tyids (APPEND tys mt) pay (MAP (\y. EL y ymap) stk) /\
                     pl_ty_cells_new (LENGTH tys) (APPEND tys mt) (\a. MEM a (MAP (\y. EL y ymap) stk)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let opcode = prove(`val(EL 0 (EL 5 pl_plan_tyapp)) = 11`,
    REWRITE_TAC[TYAPP_PLAN_CALL;MAP] THEN CONV_TAC STEP_EL_CONV2) in
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[drv_sem;opcode] o check (is_const_app "drv_sem" o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:tisa_state` (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "list-driver-exit"))))))) THEN
  let args = [`inp:num list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;
    `m:int64->byte`;`used:int64`;`cw:num->num`] @ pl_ns_vars @ [`stk:num list`;`t:tisa_state`] in
  let exits = [`k:num`;`u:tisa_state`] in
  MP_TAC(SPECL (args @ exits) TAB_TYAPP_PREPARED_TYPES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `mt:(num#num#num)list` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))))) THEN
  MP_TAC(SPECL (args @ exits) TAB_TYAPP_UPDATE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL args TAB_TYAPP_CHILD_WORDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL ([`ty_list:tisa_prog`;`t:tisa_state`] @ exits) TISA_RUN_FUEL) THEN
  ASM_REWRITE_TAC[TY_LIST_LEAF_WF] THEN STRIP_TAC THEN
  let rows = ASSUME `pl_rows3 u 0 (val(intern_count u)) = APPEND tys (mt:(num#num#num)list)` in
  let size = REWRITE_RULE[pl_rows3;LENGTH_LIST_OF_SEQ] (AP_TERM `LENGTH:(num#num#num)list->num` rows) in
  ASSUME_TAC(REWRITE_RULE[rows] (SPECL [`u:tisa_state`;`0`;`val(intern_count u)`] TYAPP_ROW_TAGS)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[size] (REWRITE_RULE[rows]
    (MP (SPEC `u:tisa_state` TY_LIST_INTERN_ROWS) (ASSUME `intern_ok u`)))) THEN
  SUBGOAL_THEN `k < 8` ASSUME_TAC THENL
   [UNDISCH_TAC `k = 0 \/ k = 1 \/ k = 2` THEN ARITH_TAC;ALL_TAC] THEN
  let fired = MP (SPECL [`k:num`;`1`] PL_WORD_SMALL_EQ)
    (CONJ (ASSUME `k < 8`) (ARITH_RULE `1 < 8`)) in
  SUBGOAL_THEN `res = (word k:int64, (if k = 1 then i + 1 else i),
                       drv_after ctl (EL 5 pl_plan_tyapp) u, tisa_fword u 21)` SUBST1_TAC THENL
   [ASM_CASES_TAC `k = 1` THEN
    USE_THEN "list-driver-exit" (MP_TAC o REWRITE_RULE[ASSUME `tisa_fword u 18 = word k`;fired]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`k:num`;`val(tisa_fword u 19)`;`mt:(num#num#num)list`] THEN
  ASM_REWRITE_TAC[FST;SND;keys_distinct]);;

let TAB_IMPL_TYAPP_FINISH = prove
 (`!inp progs bw ctl nctl budget cfr.
     pl_progs_ok progs /\ pl_cw_range nctl pl_tyapp_finish
     ==> !st. MEM st pl_tyapp_finish ==>
         tab_impl (tab_rel hol_tables hol_layout inp bw ctl nctl cfr)
             hol_tables inp progs bw ctl budget cfr st`,
  TAB_PLAN_IMPL_TAC2 pl_tyapp_finish);;

let TAB_SAFE_TYAPP_FINISH = prove
 (`!inp cw (s:nstate) stk. (!j. j <= 6 ==> cw j = j)
     ==> tab_safe hol_tables inp pl_tyapp_finish (cw,s,stk)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TAB_SAFE_CONST THEN
  ASM_REWRITE_TAC[hol_tables;FST;SND] THEN
  REWRITE_TAC[pl_tyapp_finish;MEM] THEN GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC TAB_REDUCE_CONV);;

let TAB_TYAPP_FINISH_DRIVER = prove
 (`!inp progs bw ctl nctl budget cfr i0 m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk.
     pl_progs_ok progs /\ pl_cw_range nctl pl_tyapp_finish /\ ~(val budget < val used) /\
     (!j. j <= 6 ==> cw j = j) /\ cw 25 < 2 EXP 60 /\
     (!j. j < LENGTH tys ==> FST(EL j tys) < 8) /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m
       (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     drv_sem progs bw ctl budget cfr pl_tyapp_finish i0 m used res
     ==> ?cw' ns'.
          tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res))) (cw',ns',stk) /\
          val(SND(SND(SND res))) <= val budget /\ ~(FST res = word 0) /\ (!j. j <= 29 ==> cw' j = cw j) /\
          (FST res = word 1 ==> ?y more. pl_interned tys (1,cw 25,cw 29) y more /\
                  ns' = (ctx,nms,APPEND tys more,ntms,dbs,ths,nmap,APPEND ymap [y],drops,pol)) /\
          (~(FST res = word 1) ==> ?more. ns' = (ctx,nms,APPEND tys more,ntms,dbs,ths,nmap,ymap,drops,pol))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`tab_rel hol_tables hol_layout inp bw ctl nctl cfr`;`hol_tables`;
    `inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `pl_tyapp_finish`;`i0:num`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`;
    `(cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk):pstate`] TAB_DRV_BRIDGE) THEN
  ASM_SIMP_TAC[TAB_IMPL_TYAPP_FINISH;TAB_SAFE_TYAPP_FINISH] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `post:pstate`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
  MP_TAC(SPEC `post:pstate`
    (prove(`!p:pstate. ?c ns st. p = (c,ns,st)`,REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]))) THEN
  DISCH_THEN(X_CHOOSE_THEN `cw':num->num` (X_CHOOSE_THEN `ns':nstate`
    (X_CHOOSE_THEN `stk':num list` SUBST_ALL_TAC))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_LT]) THEN
  let args = [`inp:num list`;`cw:num->num`] @ pl_ns_vars @ [`stk:num list`;`i0:num`] in
  let outs = [`i:num`;`cw':num->num`;`ns':nstate`;`stk':num list`] in
  ASM_CASES_TAC `k = 1` THENL
   [SUBST_ALL_TAC(ASSUME `k = 1`) THEN
    MP_TAC(SPECL (args @ outs) PL_TYAPP_FINISH_DATA) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:num` (X_CHOOSE_THEN `more:(num#num#num)list`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
    SUBST_ALL_TAC(ASSUME `stk':num list = stk`) THEN
    MAP_EVERY EXISTS_TAC [`cw':num->num`;`ns':nstate`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    ASM_REWRITE_TAC[WORD_SMALL_NE] THEN
    MAP_EVERY EXISTS_TAC [`y:num`;`more:(num#num#num)list`] THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL (args @ [`k:num`] @ outs) PL_TYAPP_FINISH_STOP) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST_ALL_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `more:(num#num#num)list` ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`cw':num->num`;`ns':nstate`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[PL_WORD_SMALL_EQ;ARITH_RULE `0 < 8 /\ 1 < 8`] THEN
    EXISTS_TAC `more:(num#num#num)list` THEN ASM_REWRITE_TAC[]]);;

(* The counted call may commit private type rows before the external ID
   can be published. The suffix retains those rows on a resource stop. *)
let TAB_TYAPP_TAIL_DRIVER = prove
 (`!inp progs bw ctl nctl budget cfr i0 m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk.
     pl_progs_ok progs /\ progs 11 = ty_list /\ pl_cw_range nctl pl_tyapp_finish /\ 29 < nctl /\
     ~(val budget < val used) /\ cw 13 = 0 /\ cw 12 = LENGTH stk /\
     pl_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     cw 8 < LENGTH nmap /\ cw 25 = EL (cw 8) nmap /\
     hlookup (htype_list ctx) (EL (cw 25) nms) = SOME (LENGTH stk) /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m
       (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     drv_sem progs bw ctl budget cfr (CONS (EL 5 pl_plan_tyapp) pl_tyapp_finish) i0 m used res
     ==> ?cw' ns'.
          tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res))) (cw',ns',stk) /\
          pl_grows (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) ns' /\
          val(SND(SND(SND res))) <= val budget /\ (!j. j <= 6 ==> cw' j = cw j) /\
          (FST res = word 0 <=> ~ALL (\y. holr_live 1 y (LENGTH ymap) drops) stk) /\
          (FST res = word 1 ==> nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol)
              (RTyApp (cw 8) stk) ns' /\ pl_inv (cw',ns',stk))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  PL_INV_ASM(fun inv ->
    ASSUME_TAC(el 2 (CONJUNCTS(REWRITE_RULE[pl_inv] inv))) THEN
    LABEL_TAC "name-map" (CONJUNCT1(MATCH_MP TAB_HOL_MAPS inv))) THEN
  SUBGOAL_THEN `EL ((cw:num->num) 8) (nmap:num list) < 2 EXP 60` ASSUME_TAC THENL
   [USE_THEN "name-map" (fun th -> ACCEPT_TAC(CONJUNCT2(MP (SPEC `(cw:num->num) 8` th)
      (ASSUME `(cw:num->num) 8 < LENGTH(nmap:num list)`))));
    ALL_TAC] THEN
  let plan_args = [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`] in
  let tail_args = [`i0:num`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`] in
  MP_TAC(REWRITE_RULE[APPEND] (SPECL (plan_args @ [`[EL 5 pl_plan_tyapp]`;`pl_tyapp_finish`] @ tail_args)
    DRV_SEM_APPEND)) THEN ASM_REWRITE_TAC[LENGTH;ADD1;ADD_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int64#num#(int64->byte)#int64`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "finish-or-stop"))) THEN
  MP_TAC(SPECL ([`inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;
      `budget:int64`;`cfr:int64`;`i0:num`;`m:int64->byte`;`used:int64`;`r:int64#num#(int64->byte)#int64`;
      `cw:num->num`] @ pl_ns_vars @ [`stk:num list`]) TAB_TYAPP_LIST_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `pay:num`
    (X_CHOOSE_THEN `mt:(num#num#num)list` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
  ABBREV_TAC `cww = pl_set cw 29 pay` THEN
  SUBGOAL_THEN `(cww:num->num) 25 = cw 25 /\ cww 29 = pay /\ (!j. j <= 6 ==> cww j = cw j)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "cww" THEN SIMP_TAC[pl_set;ARITH_RULE `~(25 = 29) /\ (j <= 6 ==> ~(j = 29))`];ALL_TAC] THEN
  SUBGOAL_THEN `k < 8` ASSUME_TAC THENL
   [UNDISCH_TAC `k = 0 \/ k = 1 \/ k = 2` THEN ARITH_TAC;ALL_TAC] THEN
  let decision = `(FST(r:int64#num#(int64->byte)#int64) = word 1 <=> k = 1)` in
  SUBGOAL_THEN decision ASSUME_TAC THENL
   [ASM_SIMP_TAC[PL_WORD_SMALL_EQ;ARITH_RULE `1 < 8`];ALL_TAC] THEN
  ASM_CASES_TAC `k = 1` THENL
   [USE_THEN "finish-or-stop" (ASSUME_TAC o REWRITE_RULE[ASSUME decision;ASSUME `k = 1`]);
    USE_THEN "finish-or-stop" (SUBST1_TAC o REWRITE_RULE[ASSUME decision;ASSUME `~(k = 1)`]) THEN
    SUBGOAL_THEN `mt:(num#num#num)list = []` SUBST_ALL_TAC THENL [ASM_SIMP_TAC[];ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[APPEND_NIL]) THEN
    MAP_EVERY EXISTS_TAC [`cww:num->num`;`(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol):nstate`] THEN
    ASM_SIMP_TAC[PL_GROWS_REFL;PL_WORD_SMALL_EQ;ARITH_RULE `0 < 8 /\ 1 < 8`]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `k = 1`) o
    check (fun th -> is_imp(concl th) && lhand(concl th) = `k = 1` &&
                    tab_has_const "pl_tyids" (concl th))) THEN
  ASSUME_TAC(REWRITE_RULE[ASSUME `(cw:num->num) 25 = EL (cw 8) (nmap:num list)`]
    (ASSUME `hlookup (htype_list ctx) (EL ((cw:num->num) 25) nms) = SOME (LENGTH (stk:num list))`)) THEN
  SUBGOAL_THEN `!j. j <= 6 ==> (cww:num->num) j = j` ASSUME_TAC THENL [ASM_SIMP_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL ([`inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;
    `budget:int64`;`cfr:int64`;`i0 + 1`;`FST(SND(SND(r:int64#num#(int64->byte)#int64)))`;
    `SND(SND(SND(r:int64#num#(int64->byte)#int64)))`;`res:int64#num#(int64->byte)#int64`;`cww:num->num`] @
    map (subst [`APPEND tys mt:(num#num#num)list`,`tys:(num#num#num)list`]) pl_ns_vars @
    [`stk:num list`]) TAB_TYAPP_FINISH_DRIVER) THEN
  ASM_REWRITE_TAC[NOT_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `cw':num->num` (X_CHOOSE_THEN `ns':nstate`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  SUBGOAL_THEN `!j. j <= 6 ==> (cw':num->num) j = cw j` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `j <= 6 ==> j <= 29`];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`cw':num->num`;`ns':nstate`] THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `FST(res:int64#num#(int64->byte)#int64) = word 1` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `FST(res:int64#num#(int64->byte)#int64) = word 1`) o
      check (fun th -> is_imp(concl th) && is_exists(rand(concl th)))) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:num` (X_CHOOSE_THEN `more:(num#num#num)list` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[pl_grows;PL_APPEND_SELF;GSYM APPEND_ASSOC] THEN CONJ_TAC THENL
     [MESON_TAC[];
      MATCH_MP_TAC(SPECL ([`cw:num->num`] @ pl_ns_vars @ [`stk:num list`;`cw':num->num`;
        `(cw:num->num) 8`;`stk:num list`;`pay:num`;`mt:(num#num#num)list`;
        `more:(num#num#num)list`;`y:num`]) PL_TYAPP_FIRED) THEN ASM_REWRITE_TAC[]];
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `~(FST(res:int64#num#(int64->byte)#int64) = word 1)`) o
      check (fun th -> is_imp(concl th) && is_exists(rand(concl th)))) THEN
    DISCH_THEN(X_CHOOSE_THEN `more:(num#num#num)list` ASSUME_TAC) THEN
    ASM_REWRITE_TAC[pl_grows;PL_APPEND_SELF;GSYM APPEND_ASSOC] THEN MESON_TAC[]]);;
