(* TYAPP wire decoding and record-count publication. *)
needs "native/hol/tables_tyapp_handler.ml";;
needs "native/hol/kernel_boot_load.ml";;

(* The reader state joins the physical layout. Its interpretation is rd_rel. *)
let TAB_LAYOUT_READER = prove
 (`!L bw ctl nctl cfr.
     tab_layout L bw ctl nctl cfr /\ rd_layout bw ctl nctl cfr /\ rd_tab_apart L bw
     ==> tab_layout (CONS (InTab 58) L) bw ctl nctl cfr`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[tab_layout] (ASSUME `tab_layout L bw ctl nctl cfr`)) THEN
  let limits = REWRITE_RULE[rd_layout] (ASSUME `rd_layout bw ctl nctl cfr`) in
  STRIP_ASSUME_TAC limits THEN
  let span = MP (SPEC `58` (el 4 (CONJUNCTS limits))) (ARITH_RULE `58 = 54 \/ 58 = 58`) in
  STRIP_ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV span) THEN
  let peers = REWRITE_RULE[rd_tab_apart] (ASSUME `rd_tab_apart L bw`) in
  SUBGOAL_THEN `!j. MEM j (tab_slots L)
       ==> drv_apart (bw 58) (val(bw 59)) (bw j) (val(bw(j + 1)))` ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_CASES_TAC `j = 54` THENL
     [ASM_REWRITE_TAC[ARITH_RULE `54 + 1 = 55`] THEN
      ACCEPT_TAC(ONCE_REWRITE_RULE[DRV_APART_SYM] (el 3 (CONJUNCTS limits)));
      ACCEPT_TAC(CONJUNCT1(MP (SPEC `j:num` peers)
        (CONJ (ASSUME `MEM j (tab_slots L)`) (ASSUME `~(j = 54)`))))];
    ALL_TAC] THEN
  REWRITE_TAC[tab_layout;TAB_SLOTS_CLAUSES;tab_dslots;APPEND;MEM] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    ASM_SIMP_TAC[ARITH_RULE `58 + 1 = 59`];
    MAP_EVERY X_GEN_TAC [`j:num`;`k:num`] THEN REWRITE_TAC[IMP_CONJ] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    ASM_SIMP_TAC[ARITH_RULE `58 + 1 = 59`] THEN
    ONCE_REWRITE_TAC[DRV_APART_SYM] THEN ASM_SIMP_TAC[ARITH_RULE `58 + 1 = 59`]]);;

let TYAPP_START_DRV = prove
 (`!inp progs bw ctl nctl budget cfr i m used res cw (s:nstate) stk c.
     progs 3 = eqw /\ 13 < nctl /\ ~(val budget < val used) /\
     drv_sem progs bw ctl budget cfr [pl_tyapp_start] i m used res /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m (cw,s,stk) /\ rd_rel bw ctl nctl cfr m inp c
     ==> FST res = word 1 /\ SND(SND(SND res)) = used /\
         tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res))) (pl_set cw 13 0,s,stk) /\
         rd_rel bw ctl nctl cfr (FST(SND(SND res))) inp c`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TAB_REL_FRAME o check (is_const_app "tab_rel" o concl)) THEN
  SUBGOAL_THEN `(cw:num->num) 0 = 0` ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `0 <= 6`];ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[drv_sem;pl_tyapp_start] o check (is_const_app "drv_sem" o concl)) THEN
  CONV_TAC STEP_EL_CONV2 THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:tisa_state` (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "start-result"))))))) THEN
  let start = rand(concl pl_tyapp_start) in
  MP_TAC(ISPECL [`hol_tables`;`hol_layout:tabdesc list`;`inp:num list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;
    `budget:int64`;`cfr:int64`;start;`m:int64->byte`;`used:int64`;`t:tisa_state`;`k:num`;`u:tisa_state`;
    `cw:num->num`;`s:nstate`;`stk:num list`;`c:num`] TAB_STEP_EQW) THEN
  CONV_TAC STEP_EL_CONV2 THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [STEP_RANGE_TAC;ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `val(tisa_fword u 19) = 0`]) THEN
  USE_THEN "start-result" (MP_TAC o REWRITE_RULE[ASSUME `tisa_fword u 18 = word 1`]) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FST;SND] THEN ASM_REWRITE_TAC[]);;

let TAB_INC_COUNT_DRV = prove
 (`!inp progs bw ctl nctl budget cfr i m used res cw (s:nstate) stk c.
     progs 32 = inc /\ 17 < nctl /\ ~(val budget < val used) /\
     drv_sem progs bw ctl budget cfr pl_inc_cnt i m used res /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m (cw,s,stk) /\ rd_rel bw ctl nctl cfr m inp c
     ==> ?cw'. SND(SND(SND res)) = used /\
           tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res))) (cw',s,stk) /\
           rd_rel bw ctl nctl cfr (FST(SND(SND res))) inp c /\
           (!j. ~(j = 17) ==> cw' j = cw j) /\
           (if cw 17 + 1 < 2 EXP 62 then FST res = word 1 /\ cw' 17 = cw 17 + 1 else FST res = word 2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TAB_REL_FRAME o check (is_const_app "tab_rel" o concl)) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[pl_inc_cnt;drv_sem] o check (is_const_app "drv_sem" o concl)) THEN
  CONV_TAC STEP_EL_CONV2 THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:tisa_state` (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "count-result"))))))) THEN
  MP_TAC(ISPECL [`hol_tables`;`hol_layout:tabdesc list`;`inp:num list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;
    `budget:int64`;`cfr:int64`;pl_inc_cnt_st;`m:int64->byte`;`used:int64`;`t:tisa_state`;`k:num`;`u:tisa_state`;
    `cw:num->num`;`s:nstate`;`stk:num list`;`c:num`] TAB_STEP_INC) THEN
  CONV_TAC STEP_EL_CONV2 THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [STEP_RANGE_TAC;ALL_TAC] THEN
  ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV (ASSUME `val(ctl:int64) + 8 * nctl <= 2 EXP 64`)) THEN
  MP_TAC(SPECL [`inc:tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;pl_inc_cnt_st;
    `m:int64->byte`;`used:int64`;`t:tisa_state`;`k:num`;`u:tisa_state`;`inp:num list`;`c:num`] RD_STEP_RO0) THEN
  CONV_TAC STEP_EL_CONV2 THEN ASM_REWRITE_TAC[INC_LEAF_WF;INC_RW] THEN DISCH_TAC THEN
  let result status =
    USE_THEN "count-result" (MP_TAC o REWRITE_RULE[ASSUME status;WORD_SMALL_NE]) THEN DISCH_THEN SUBST1_TAC in
  (CONV_TAC NUM_REDUCE_CONV THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THENL
   [result `tisa_fword u 18 = word 1`;
    result `tisa_fword u 18 = word 2`] THEN
  EXISTS_TAC `pl_set cw 17 (val(tisa_fword u 19))` THEN
  REWRITE_TAC[FST;SND] THEN REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE ASM_SIMP_TAC[pl_set]));;

let TYAPP_LIST_RW = prove
 (`!r. tisa_rw (tisa_decls ty_list) r <=> r = 0 \/ r = 1 \/ r = 2 \/ r = 7`,
  GEN_TAC THEN REWRITE_TAC[TY_LIST_DECLS;tisa_rw;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_CASES_TAC `r < 8` THENL
   [FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
      (ARITH_RULE `r < 8 ==> r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/ r = 7`)) THEN
    CONV_TAC STEP_EL_CONV2;
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let TYAPP_PLAN_PROFILE_TAC defs leaves =
  REPEAT GEN_TAC THEN REWRITE_TAC[pl_progs_ok;rd_progs_ok] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o check (is_const_app "MEM" o concl)) THEN
  REWRITE_TAC(defs @ [MEM;MEM_APPEND;GSYM DISJ_ASSOC]) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC STEP_EL_CONV2 THEN ASM_REWRITE_TAC leaves THEN
  REWRITE_TAC[TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;FORALL_AND_THM;FORALL_UNWIND_THM2] THEN
  CONV_TAC STEP_EL_CONV2 THEN REWRITE_TAC[MEM] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;;

let TYAPP_PREFIX_FOOTPRINT = prove
 (`!progs nctl st. rd_progs_ok progs /\ progs 3 = eqw /\ progs 27 = ids_next /\ 24 < nctl /\
     MEM st pl_tyapp_prefix
     ==> tisa_leaf_wf (progs(val(EL 0 st))) /\ val(EL 17 st) < nctl /\
         MEM (val(EL 17 st)) [8;12;13;24] /\
         (!r. tisa_rw (tisa_decls (progs(val(EL 0 st)))) r ==> MEM (val(EL (1 + r) st)) [40;58])`,
  TYAPP_PLAN_PROFILE_TAC [pl_tyapp_prefix;pl_prefix_op0;pl_ids_next_step;pl_tyapp_start]
    [EQW_LEAF_WF;EQW_RW;LEB_NEXT_LEAF_WF;LEB_NEXT_RW;IDS_NEXT_LEAF_WF;IDS_NEXT_RW]);;

let TYAPP_BODY_FOOTPRINT = prove
 (`!progs nctl st. pl_progs_ok progs /\ progs 11 = ty_list /\ 32 < nctl /\ MEM st pl_plan_tyapp
     ==> tisa_leaf_wf (progs(val(EL 0 st))) /\ val(EL 17 st) < nctl /\ 24 <= val(EL 17 st) /\
         (!r. tisa_rw (tisa_decls (progs(val(EL 0 st)))) r
              ==> MEM (val(EL (1 + r) st)) [0;2;4;24;26;42])`,
  TYAPP_PLAN_PROFILE_TAC [pl_plan_tyapp] (PL_LEAVES_WF @ PL_LEAVES_RW @ [TY_LIST_LEAF_WF;TYAPP_LIST_RW]));;

let TYAPP_BODY_FIELDS = prove
 (`!nctl. 32 < nctl ==> pl_cw_range nctl pl_plan_tyapp`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pl_cw_range;pl_plan_tyapp;MEM] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`st:int64 list`;`f:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) STRIP_ASSUME_TAC) THEN
  (let cases = ARITH_RULE `10 <= f /\ f < 18 ==> f = 10 \/ f = 11 \/ f = 12 \/ f = 13 \/
                                                   f = 14 \/ f = 15 \/ f = 16 \/ f = 17` in
   MP_TAC(MP cases (CONJ (ASSUME `10 <= f`) (ASSUME `f < 18`)))) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC STEP_EL_CONV2 THEN ASM_ARITH_TAC);;

let TAB_PLAN_WRITES_ADMITTED = prove
 (`!L progs nctl P writes.
     (!st. MEM st P ==> tisa_leaf_wf (progs(val(EL 0 st))) /\ val(EL 17 st) < nctl /\
       (!r. tisa_rw (tisa_decls (progs(val(EL 0 st)))) r ==> MEM (val(EL (1 + r) st)) writes)) /\
     (!j. MEM j writes ==> MEM j (tab_slots L) /\ ~(j = 54))
     ==> tab_rd_plan_ok L progs nctl P`,
  REWRITE_TAC[tab_rd_plan_ok] THEN MESON_TAC[]);;

let TAB_CONTROL_FROM_FRAME = prove
 (`!tb L L' inp progs bw ctl nctl budget cfr P i m used res cw (s:S) stk cw' s' stk' j.
     drv_sem progs bw ctl budget cfr P i m used res /\ tab_layout L' bw ctl nctl cfr /\ j < nctl /\
     tab_rd_plan_ok L' progs nctl P /\ (!st. MEM st P ==> ~(val(EL 17 st) = j)) /\
     tab_rel tb L inp bw ctl nctl cfr m (cw,s,stk) /\
     tab_rel tb L inp bw ctl nctl cfr (FST(SND(SND res))) (cw',s',stk')
     ==> cw' j = cw j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L':tabdesc list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;
    `cfr:int64`;`P:(int64 list)list`;`i:num`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`;
    `j:num`] TAB_PLAN_CW_KEPT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  let control relation =
    let args = snd(strip_comb(concl relation)) in
    REWRITE_RULE[FST] (MP (ISPECL (args @ [`j:num`]) TAB_REL_CW)
      (CONJ relation (ASSUME `j < nctl`))) in
  let before = control (ASSUME `tab_rel tb L inp bw ctl nctl cfr m (cw,(s:S),stk)`) in
  let after = control (ASSUME `tab_rel tb L inp bw ctl nctl cfr
    (FST(SND(SND(res:int64#num#(int64->byte)#int64)))) (cw',(s':S),stk')`) in
  ACCEPT_TAC(TRANS (SYM after) (TRANS (ASSUME
    `pl_mw (FST(SND(SND(res:int64#num#(int64->byte)#int64)))) ctl j = pl_mw m ctl j`) before)));;

let TAB_INPUT_READER = prove
 (`!L inp bw ctl nctl cfr m cw (s:nstate) stk.
     tab_rel hol_tables L inp bw ctl nctl cfr m (cw,s,stk) /\ rd_layout bw ctl nctl cfr /\ MEM (InTab 54) L
     ==> rd_rel bw ctl nctl cfr m inp (pl_mw m (bw 58) 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let rel = ASSUME `tab_rel hol_tables L inp bw ctl nctl cfr m (cw,(s:nstate),stk)` in
  let tables = el 4 (CONJUNCTS (REWRITE_RULE[tab_rel] rel)) in
  let input = MP (SPEC `InTab 54` (REWRITE_RULE[GSYM ALL_MEM] tables))
    (ASSUME `MEM (InTab 54) L`) in
  STRIP_ASSUME_TAC(REWRITE_RULE[hol_tables;tab_mem;ARITH_RULE `54 + 1 = 55`] input) THEN
  ASM_REWRITE_TAC[rd_rel]);;

let RD_IDS_POST_REFINEMENT = prove
 (`!inp c cap k xs c' pay.
     rd_ids_post inp c cap k xs c' pay
     ==> (k = 0 <=> ~(?ys rest. rd_ids_read inp c ys rest)) /\
         (k = 1 ==> ?rest. rd_ids_read inp c xs rest /\ c' = c + LENGTH(holr_ids xs) /\ val pay = LENGTH xs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rd_ids_post] THEN DISCH_THEN DISJ_CASES_TAC THENL
   [ASM_SIMP_TAC[ARITH_EQ];
    FIRST_X_ASSUM(X_CHOOSE_THEN `ys:num list` (X_CHOOSE_THEN `rest:num list` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `?as0 rest0. rd_ids_read inp c as0 rest0` ASSUME_TAC THENL
     [MAP_EVERY EXISTS_TAC [`ys:num list`;`rest:num list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o check (is_cond o concl)) THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    EXISTS_TAC `rest:num list` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN
    MP_TAC(ASSUME `rd_ids_read inp c (ys:num list) rest`) THEN REWRITE_TAC[rd_ids_read] THEN ARITH_TAC]);;

let TAB_TYAPP_LIST_PREFIX = prove
 (`!inp progs bw ctl nctl budget cfr i m used res cw (s:nstate) stk c.
     progs 27 = ids_next /\ progs 3 = eqw /\ 13 < nctl /\ ~(val budget < val used) /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m (cw,s,stk) /\ rd_rel bw ctl nctl cfr m inp c /\
     rd_tab_apart hol_layout bw /\ drv_sem progs bw ctl budget cfr [pl_ids_next_step;pl_tyapp_start] i m used res
     ==> ?k cw' xs c'. FST res = word k /\ (k = 0 \/ k = 1 \/ k = 2) /\ SND(SND(SND res)) = used /\
           tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res))) (cw',s,xs) /\
           rd_rel bw ctl nctl cfr (FST(SND(SND res))) inp c' /\
           (k = 0 <=> ~(?ys rest. rd_ids_read inp c ys rest)) /\
           (k = 1 ==> cw' = pl_set (pl_set cw 12 (LENGTH xs)) 13 0 /\
               (?rest. rd_ids_read inp c xs rest) /\ c' = c + LENGTH(holr_ids xs))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let lookup = [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`] in
  let run = [`i:num`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`] in
  MP_TAC(REWRITE_RULE[APPEND;LENGTH;ADD1;ADD_CLAUSES]
    (SPECL (lookup @ [`[pl_ids_next_step]`;`[pl_tyapp_start]`] @ run) DRV_SEM_APPEND)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `r:int64#num#(int64->byte)#int64`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "start-or-stop"))) THEN
  let apart_slots = CONJUNCT1(REWRITE_RULE[tab_wf] HOL_LAYOUT_WF) in
  let member = `MEM (d:tabdesc) hol_layout` in
  let nostack = GEN `d:tabdesc` (DISCH member (CONJUNCT1(MP
    (SPECL [`hol_layout:tabdesc list`;`d:tabdesc`] TAB_STK_NOT_DESC)
    (CONJ apart_slots (ASSUME member))))) in
  SUBGOAL_THEN `12 < nctl` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL [`hol_tables`;`hol_layout:tabdesc list`;`inp:num list`;`progs:num->tisa_prog`;
    `bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;`i:num`;`m:int64->byte`;
    `used:int64`;`r:int64#num#(int64->byte)#int64`;`cw:num->num`;`s:nstate`;`stk:num list`;`c:num`] IDS_STEP_DRV) THEN
  ASM_REWRITE_TAC[nostack] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `xs:num list` (X_CHOOSE_THEN `end_c:num`
    (X_CHOOSE_THEN `pay:int64` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
  let post = ASSUME `rd_ids_post inp c (val(bw 41:int64)) k xs end_c pay` in
  STRIP_ASSUME_TAC(MATCH_MP RD_IDS_POST_REFINEMENT post) THEN
  ASSUME_TAC(MATCH_MP RD_IDS_POST_CODE post) THEN
  SUBGOAL_THEN `k < 8` ASSUME_TAC THENL [UNDISCH_TAC `k = 0 \/ k = 1 \/ k = 2` THEN ARITH_TAC;ALL_TAC] THEN
  let fired = MP (SPECL [`k:num`;`1`] PL_WORD_SMALL_EQ)
    (CONJ (ASSUME `k < 8`) (ARITH_RULE `1 < 8`)) in
  let follow = USE_THEN "start-or-stop" (MP_TAC o REWRITE_RULE
    [ASSUME `FST(r:int64#num#(int64->byte)#int64) = word k`;fired]) in
  ASM_CASES_TAC `k = 1` THENL
   [ALL_TAC;
    follow THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC [`k:num`;`pl_set cw 12 (val(pay:int64))`;`xs:num list`;`end_c:num`] THEN ASM_REWRITE_TAC[]] THEN
  follow THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `rest:num list` STRIP_ASSUME_TAC o C MP (ASSUME `k = 1`) o
    check (fun th -> is_imp(concl th) && lhand(concl th) = `k = 1` && is_exists(rand(concl th)))) THEN
  MP_TAC(SPECL [`inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;
    `cfr:int64`;`i + 1`;`FST(SND(SND(r:int64#num#(int64->byte)#int64)))`;`used:int64`;
    `res:int64#num#(int64->byte)#int64`;`pl_set cw 12 (val(pay:int64))`;`s:nstate`;`xs:num list`;`end_c:num`] TYAPP_START_DRV) THEN
  ANTS_TAC THENL [REWRITE_TAC[] THEN ASM_REWRITE_TAC[];DISCH_THEN STRIP_ASSUME_TAC] THEN
  MAP_EVERY EXISTS_TAC [`1`;`pl_set (pl_set cw 12 (LENGTH (xs:num list))) 13 0`;`xs:num list`;`end_c:num`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `val(pay:int64) = LENGTH(xs:num list)`]) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN ASM_MESON_TAC[]);;

let TAB_TYAPP_PREFIX_DRV = prove
 (`!inp progs bw ctl nctl budget cfr i m used res cw (s:nstate) stk c.
     rd_progs_ok progs /\ progs 3 = eqw /\ progs 27 = ids_next /\ 24 < nctl /\
     ~(val budget < val used) /\ rd_tab_apart hol_layout bw /\
     drv_sem progs bw ctl budget cfr pl_tyapp_prefix i m used res /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m (cw,s,stk) /\ rd_rel bw ctl nctl cfr m inp c
     ==> ?cw' xs c'.
          tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res))) (cw',s,xs) /\
          rd_rel bw ctl nctl cfr (FST(SND(SND res))) inp c' /\ SND(SND(SND res)) = used /\
          (FST res = word 0 \/ FST res = word 1 \/ FST res = word 2) /\
          (FST res = word 1 ==> cw 20 = 1 /\ ?n rest.
             rd_from inp c = APPEND (APPEND (leb_enc n) (holr_ids xs)) rest /\
             c' = c + LENGTH(APPEND (leb_enc n) (holr_ids xs)) /\
             cw' = pl_set (pl_set (pl_set (pl_set cw 24 1) 8 n) 12 (LENGTH xs)) 13 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let dr = [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`] in
  let args = [`i:num`;`m:int64->byte`;`used:int64`] in
  let r = `r:int64#num#(int64->byte)#int64` in
  let res = `res:int64#num#(int64->byte)#int64` in
  let rmem = `FST(SND(SND(r:int64#num#(int64->byte)#int64)))` in
  let tab = [`hol_tables`;`hol_layout:tabdesc list`;`inp:num list`;`progs:num->tisa_prog`;
             `bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`] in
  let state = [`cw:num->num`;`s:nstate`;`stk:num list`] in
  let len = prove(`LENGTH pl_prefix_op0 = 2`, REWRITE_TAC[pl_prefix_op0;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV) in
  MP_TAC(SPECL (dr @ [`pl_prefix_op0`;`[pl_ids_next_step;pl_tyapp_start]`] @ args @ [res]) DRV_SEM_APPEND) THEN
  ASM_REWRITE_TAC[GSYM pl_tyapp_prefix;len] THEN
  DISCH_THEN(X_CHOOSE_THEN r (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "op0-or-stop"))) THEN
  MP_TAC(ISPECL (tab @ args @ [r] @ state @ [`c:num`]) PREFIX_OP0_TAB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "prefix-enabled")
      (CONJUNCTS_THEN2 (LABEL_TAC "prefix-refused") (LABEL_TAC "prefix-read")))) THEN
  let ok = `FST(r:int64#num#(int64->byte)#int64) = word 1` in
  let word_ne = prove(`~(word 0:int64 = word 1)`, CONV_TAC WORD_REDUCE_CONV) in
  ASM_CASES_TAC ok THENL
   [ALL_TAC;
    let failed = ASSUME(mk_neg ok) in
    USE_THEN "op0-or-stop" (SUBST1_TAC o REWRITE_RULE[failed]) THEN
    REMOVE_THEN "prefix-enabled" (fun enabled -> REMOVE_THEN "prefix-refused" (fun refused ->
       ASSUME_TAC(EQ_MP (SYM refused) (EQ_MP (AP_TERM `(~):bool->bool` enabled) failed)))) THEN
    ASSUME_TAC(CONJUNCT1(REWRITE_RULE[rd_rel] (ASSUME `rd_rel bw ctl nctl cfr m inp c`))) THEN
    MP_TAC(ISPECL (tab @ [`pl_prefix_op0`] @ args @ [r] @ state) TAB_RD_ONLY_KEEPS) THEN
    ASM_SIMP_TAC[RD_ONLY58_PREFIX_OP0] THEN
    DISCH_THEN(X_CHOOSE_THEN `cw0:num->num` (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
    ASSUME_TAC(MP (SPECL [`hol_layout:tabdesc list`;`inp:num list`;`bw:num->int64`;`ctl:int64`;
       `nctl:num`;`cfr:int64`;rmem;`cw0:num->num`;`s:nstate`;`stk:num list`] TAB_INPUT_READER)
      (end_itlist CONJ [ASSUME `tab_rel hol_tables hol_layout inp bw ctl nctl cfr
        (FST(SND(SND(r:int64#num#(int64->byte)#int64)))) (cw0,(s:nstate),stk)`;
        ASSUME `rd_layout bw ctl nctl cfr`;last(CONJUNCTS HOL_LAYOUT_MEMS)])) THEN
    MAP_EVERY EXISTS_TAC [`cw0:num->num`;`stk:num list`;`pl_mw (FST(SND(SND(r:int64#num#(int64->byte)#int64)))) (bw 58) 0`] THEN
    ASM_REWRITE_TAC[word_ne]] THEN
  USE_THEN "op0-or-stop" (ASSUME_TAC o REWRITE_RULE
    [ASSUME ok;ASSUME `SND(SND(SND(r:int64#num#(int64->byte)#int64))) = used`]) THEN
  REMOVE_THEN "prefix-enabled" (ASSUME_TAC o CONJUNCT1 o C EQ_MP (ASSUME ok)) THEN
  USE_THEN "prefix-read" (MP_TAC o C MP (ASSUME ok)) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `13 < nctl` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;
    `budget:int64`;`cfr:int64`;`i + 2`;rmem;`used:int64`;res;
    `pl_set (pl_set cw 24 1) 8 n`;`s:nstate`;`stk:num list`;`c + LENGTH(leb_enc n)`] TAB_TYAPP_LIST_PREFIX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `cw':num->num` (X_CHOOSE_THEN `xs:num list`
    (X_CHOOSE_THEN `c':num` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
  SUBGOAL_THEN `k < 8` ASSUME_TAC THENL [UNDISCH_TAC `k = 0 \/ k = 1 \/ k = 2` THEN ARITH_TAC;ALL_TAC] THEN
  ASSUME_TAC(MP (SPECL [`k:num`;`1`] PL_WORD_SMALL_EQ) (CONJ (ASSUME `k < 8`) (ARITH_RULE `1 < 8`))) THEN
  SUBGOAL_THEN `FST(res:int64#num#(int64->byte)#int64) = word 0 \/ FST res = word 1 \/ FST res = word 2`
    ASSUME_TAC THENL [UNDISCH_TAC `k = 0 \/ k = 1 \/ k = 2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`cw':num->num`;`xs:num list`;`c':num`] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun fired ->
    FIRST_ASSUM(MP_TAC o C MP fired o check
       (fun th -> is_imp(concl th) && lhand(concl th) = `k = 1`))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `rest:num list` ASSUME_TAC) ASSUME_TAC)) THEN
  let good = CONJUNCT2(REWRITE_RULE[leb_fires] (ASSUME `leb_fires (rd_from inp c) n`)) in
  X_CHOOSE_THEN `tail:num list` (fun leading ->
    let decoded = CONJUNCT1(REWRITE_RULE[rd_ids_read]
      (ASSUME `rd_ids_read inp (c + LENGTH(leb_enc n)) (xs:num list) rest`)) in
    let rest = TRANS (MATCH_MP RD_FROM_APPEND leading) decoded in
    let payload = TRANS leading (AP_TERM `APPEND(leb_enc n)` rest) in
    ASSUME_TAC(REWRITE_RULE[APPEND_ASSOC] payload)) good THEN
  MAP_EVERY EXISTS_TAC [`n:num`;`rest:num list`] THEN ASM_REWRITE_TAC[LENGTH_APPEND;ADD_ASSOC]);;

let TAB_PLAN_KEEPS_FLAG_WORDS = prove
 (`!L progs bw ctl nctl budget cfr P i m used res writes.
     tab_layout L bw ctl nctl cfr /\ MEM 36 (tab_slots L) /\ MEM 50 (tab_slots L) /\
     drv_sem progs bw ctl budget cfr P i m used res /\
     (!st. MEM st P ==> tisa_leaf_wf (progs(val(EL 0 st))) /\ val(EL 17 st) < nctl /\
       (!r. tisa_rw (tisa_decls (progs(val(EL 0 st)))) r ==> MEM (val(EL (1 + r) st)) writes)) /\
     (!j. MEM j writes ==> MEM j (tab_slots L) /\ ~(j = 36) /\ ~(j = 50))
     ==> (!a. drv_in a (bw 36) (val(bw 37)) ==> FST(SND(SND res)) a = m a) /\
         (!a. drv_in a (bw 50) (val(bw 51)) ==> FST(SND(SND res)) a = m a)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let keep j =
    MP_TAC(CONV_RULE NUM_REDUCE_CONV (SPECL [`L:tabdesc list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;
      `nctl:num`;`budget:int64`;`cfr:int64`;`P:(int64 list)list`;`i:num`;`m:int64->byte`;
      `used:int64`;`res:int64#num#(int64->byte)#int64`;j] TAB_PLAN_KEEPS_SLOT)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `MEM (st:int64 list) P`) o
          check (fun th -> is_forall(concl th) && tab_has_const "tisa_leaf_wf" (concl th))) THEN SIMP_TAC[];
        MAP_EVERY X_GEN_TAC [`st:int64 list`;`r:num`] THEN STRIP_TAC THEN
        FIRST_ASSUM(MP_TAC o SPEC `r:num` o CONJUNCT2 o CONJUNCT2 o C MATCH_MP (ASSUME `MEM (st:int64 list) P`) o
          check (fun th -> is_forall(concl th) && tab_has_const "tisa_leaf_wf" (concl th))) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN FIRST_ASSUM(MP_TAC o
          C MATCH_MP (ASSUME `MEM (val(EL (1 + r) (st:int64 list))) writes`) o
          check (fun th -> is_forall(concl th) && tab_has_const "tab_slots" (concl th))) THEN SIMP_TAC[]];
      DISCH_THEN ACCEPT_TAC] in
  CONJ_TAC THENL [keep `36`; keep `50`]);;

let TYAPP_PREFIX_FLAG_WORDS = prove
 (`!progs bw ctl nctl budget cfr i m used res.
     rd_progs_ok progs /\ progs 3 = eqw /\ progs 27 = ids_next /\ 24 < nctl /\
     tab_layout hol_flag_layout bw ctl nctl cfr /\ rd_layout bw ctl nctl cfr /\ rd_tab_apart hol_flag_layout bw /\
     drv_sem progs bw ctl budget cfr pl_tyapp_prefix i m used res
     ==> (!a. drv_in a (bw 36) (val(bw 37)) ==> FST(SND(SND res)) a = m a) /\
         (!a. drv_in a (bw 50) (val(bw 51)) ==> FST(SND(SND res)) a = m a)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`CONS (InTab 58) hol_flag_layout`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;
    `nctl:num`;`budget:int64`;`cfr:int64`;`pl_tyapp_prefix`;`i:num`;`m:int64->byte`;
    `used:int64`;`res:int64#num#(int64->byte)#int64`;`[40;58]`] TAB_PLAN_KEEPS_FLAG_WORDS) THEN
  ASM_SIMP_TAC[TAB_LAYOUT_READER;TAB_SLOTS_CLAUSES;tab_dslots;APPEND;MEM;HOL_FLAG_LAYOUT_SLOTS;TAB_SLOTS_HOL;ARITH_EQ] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [(X_GEN_TAC `st:int64 list` THEN DISCH_TAC THEN
      let fields = MP (SPECL [`progs:num->tisa_prog`;`nctl:num`;`st:int64 list`] TYAPP_PREFIX_FOOTPRINT)
        (end_itlist CONJ [ASSUME `rd_progs_ok progs`; ASSUME `(progs:num->tisa_prog) 3 = eqw`;
          ASSUME `(progs:num->tisa_prog) 27 = ids_next`; ASSUME `24 < nctl`;
          ASSUME `MEM (st:int64 list) pl_tyapp_prefix`]) in
      let facts = CONJUNCTS fields in
      ACCEPT_TAC(REWRITE_RULE[MEM] (end_itlist CONJ [hd facts; el 1 facts; last facts])));
      X_GEN_TAC `j:num` THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC NUM_REDUCE_CONV];
    DISCH_THEN ACCEPT_TAC]);;

let HOL_FLAG_READER_APART = prove
 (`!bw. rd_tab_apart hol_flag_layout bw ==> rd_tab_apart hol_layout bw`,
  REWRITE_TAC[rd_tab_apart;CONJUNCT1 HOL_FLAG_LAYOUT_SLOTS] THEN MESON_TAC[]);;

let TYAPP_BODY_FLAGS_AND_READER = prove
 (`!progs bw ctl nctl budget cfr i m used res inp c.
     pl_progs_ok progs /\ progs 11 = ty_list /\ 32 < nctl /\ tab_layout hol_flag_layout bw ctl nctl cfr /\
     rd_rel bw ctl nctl cfr m inp c /\ rd_tab_apart hol_flag_layout bw /\
     drv_sem progs bw ctl budget cfr pl_plan_tyapp i m used res
     ==> rd_rel bw ctl nctl cfr (FST(SND(SND res))) inp c /\
         (!a. drv_in a (bw 36) (val(bw 37)) ==> FST(SND(SND res)) a = m a) /\
         (!a. drv_in a (bw 50) (val(bw 51)) ==> FST(SND(SND res)) a = m a)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let profile = SPECL [`progs:num->tisa_prog`;`nctl:num`;`st:int64 list`] TYAPP_BODY_FOOTPRINT in
  let needed = prove(mk_imp(lhand(concl profile),
    mk_conj(hd(conjuncts(rand(concl profile))),
      mk_conj(el 1 (conjuncts(rand(concl profile))),last(conjuncts(rand(concl profile)))))),
    MESON_TAC[profile]) in
  let use_profile = X_GEN_TAC `st:int64 list` THEN DISCH_TAC THEN
    ACCEPT_TAC(MP needed (end_itlist CONJ [ASSUME `pl_progs_ok progs`;ASSUME `(progs:num->tisa_prog) 11 = ty_list`;
      ASSUME `32 < nctl`;ASSUME `MEM (st:int64 list) pl_plan_tyapp`])) in
  let drv = [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;
    `pl_plan_tyapp`;`i:num`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`] in
  CONJ_TAC THENL
   [MP_TAC(SPECL ([`hol_layout:tabdesc list`] @ drv @ [`inp:num list`;`c:num`]) TAB_PLAN_KEEPS_RD) THEN
    ASM_SIMP_TAC[HOL_FLAG_LAYOUT_BASE;HOL_FLAG_READER_APART] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC TAB_PLAN_WRITES_ADMITTED THEN EXISTS_TAC `[0;2;4;24;26;42]` THEN
      CONJ_TAC THENL [use_profile; REWRITE_TAC[TAB_SLOTS_HOL;MEM] THEN GEN_TAC THEN
        DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC NUM_REDUCE_CONV];
      DISCH_THEN ACCEPT_TAC];
    MP_TAC(SPECL ([`hol_flag_layout:tabdesc list`] @ drv @ [`[0;2;4;24;26;42]`]) TAB_PLAN_KEEPS_FLAG_WORDS) THEN
    ASM_REWRITE_TAC[HOL_FLAG_LAYOUT_SLOTS] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [use_profile; REWRITE_TAC[HOL_FLAG_LAYOUT_SLOTS;TAB_SLOTS_HOL;MEM] THEN GEN_TAC THEN
       DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC NUM_REDUCE_CONV];
      DISCH_THEN ACCEPT_TAC]]);;

let TAB_INV_GROWS = prove
 (`!cw cw' (s:nstate) s' stk stk'.
     hol_inv (cw,s,stk) /\ pl_grows s s' /\ pl_inv (cw',s',stk') /\ cw' 7 = cw 7 /\ cw' 22 = cw 22
     ==> hol_inv (cw',s',stk')`,
  REWRITE_TAC[FORALL_PAIR_THM;HOL_INV;pl_grows] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let TYAPP_PREFIX_READY = prove
 (`!cw n (s:nstate) stk xs.
      pl_inv (cw,s,stk)
      ==> pl_inv (pl_set (pl_set (pl_set (pl_set cw 24 1) 8 n) 12 (LENGTH xs)) 13 0,s,xs)`,
  REWRITE_TAC[FORALL_PAIR_THM;pl_inv] THEN SIMP_TAC[pl_set;ARITH_RULE
    `j <= 6 ==> ~(j = 13) /\ ~(j = 12) /\ ~(j = 8) /\ ~(j = 24)`]);;

let TYAPP_BODY_ADMISSION = prove
 (`!progs nctl. pl_progs_ok progs /\ progs 11 = ty_list /\ 32 < nctl
     ==> pl_cw_range nctl pl_tyapp_lookup_name /\ pl_cw_range nctl pl_tyapp_test_arity /\
         pl_cw_range nctl pl_tyapp_finish /\ tab_rd_plan_ok hol_layout progs nctl pl_plan_tyapp`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let part p =
    MP_TAC(MP (SPEC `nctl:num` TYAPP_BODY_FIELDS) (ASSUME `32 < nctl`)) THEN
    REWRITE_TAC[pl_cw_range;pl_plan_tyapp;p;MEM] THEN ASM_MESON_TAC[] in
  REPEAT CONJ_TAC THENL
   [part pl_tyapp_lookup_name; part pl_tyapp_test_arity; part pl_tyapp_finish;
    MATCH_MP_TAC TAB_PLAN_WRITES_ADMITTED THEN EXISTS_TAC `[0;2;4;24;26;42]` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `st:int64 list` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`progs:num->tisa_prog`;`nctl:num`;`st:int64 list`] TYAPP_BODY_FOOTPRINT) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      REWRITE_TAC[TAB_SLOTS_HOL;MEM] THEN GEN_TAC THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC NUM_REDUCE_CONV]]);;

let TYAPP_BODY_CONTROL = prove
 (`!inp progs bw ctl nctl budget cfr i m used res cw (s:nstate) stk cw' s'.
     pl_progs_ok progs /\ progs 11 = ty_list /\ 32 < nctl /\
     drv_sem progs bw ctl budget cfr pl_plan_tyapp i m used res /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m (cw,s,stk) /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res))) (cw',s',stk)
     ==> !j. j < 24 ==> cw' j = cw j`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[tab_rel] o check (is_const_app "tab_rel" o concl)) THEN
  let ready = end_itlist CONJ [ASSUME `pl_progs_ok progs`; ASSUME `(progs:num->tisa_prog) 11 = ty_list`;
    ASSUME `32 < nctl`] in
  ASSUME_TAC(last(CONJUNCTS(MATCH_MP TYAPP_BODY_ADMISSION ready))) THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `j < nctl` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL [`hol_tables`;`hol_layout:tabdesc list`;`hol_layout:tabdesc list`;`inp:num list`;
    `progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;
    `pl_plan_tyapp`;`i:num`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`;
    `cw:num->num`;`s:nstate`;`stk:num list`;`cw':num->num`;`s':nstate`;`stk:num list`;`j:num`]
    TAB_CONTROL_FROM_FRAME) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `st:int64 list` THEN DISCH_TAC THEN
    MP_TAC(el 2 (CONJUNCTS (MP (SPECL [`progs:num->tisa_prog`;`nctl:num`;`st:int64 list`] TYAPP_BODY_FOOTPRINT)
      (end_itlist CONJ (CONJUNCTS ready @ [ASSUME `MEM (st:int64 list) pl_plan_tyapp`]))))) THEN ASM_ARITH_TAC;
    DISCH_THEN ACCEPT_TAC]);;

(* The driver consumes the entire record and advances the count only after
   the type row and its external ID have been published. Every return still
   relates the reader, operand buffer, and native tables. *)
let HANDLER_TYAPP_TAB = prove
 (`!inp progs bw ctl nctl budget cfr m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk c.
     pl_progs_ok progs /\ rd_progs_ok progs /\ progs 11 = ty_list /\ progs 27 = ids_next /\ progs 32 = inc /\
     32 < nctl /\ ~(val budget < val used) /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m
       (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     tab_layout hol_flag_layout bw ctl nctl cfr /\ hol_flag_storage bw m ctx nms tys /\
     hol_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     rd_rel bw ctl nctl cfr m inp c /\ rd_tab_apart hol_flag_layout bw /\
     drv_sem progs bw ctl budget cfr pl_handler_tyapp 0 m used res
     ==> ?cw' ns' stk' c'.
          tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res))) (cw',ns',stk') /\
          rd_rel bw ctl nctl cfr (FST(SND(SND res))) inp c' /\
          pl_grows (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) ns' /\
          val(SND(SND(SND res))) <= val budget /\
          (FST res = word 1 ==> cw 20 = 1 /\ ?n rest.
             rd_from inp c = APPEND (APPEND (leb_enc n) (holr_ids stk')) rest /\
             c' = c + LENGTH(APPEND (leb_enc n) (holr_ids stk')) /\
             nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) (RTyApp n stk') ns' /\
             hol_inv (cw',ns',stk') /\ cw' 17 = cw 17 + 1 /\
             (!j. 18 <= j /\ j < 24 ==> cw' j = cw j))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let ns = `(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol):nstate` in
  let inv = ASSUME `hol_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk)` in
  ASSUME_TAC(CONJUNCT1(REWRITE_RULE[HOL_INV] inv)) THEN
  ASSUME_TAC(el 3 (CONJUNCTS (REWRITE_RULE[pl_progs_ok] (ASSUME `pl_progs_ok progs`)))) THEN
  ASSUME_TAC(CONJUNCT1(REWRITE_RULE[rd_rel] (ASSUME `rd_rel bw ctl nctl cfr m inp c`))) THEN
  ASSUME_TAC(MATCH_MP HOL_FLAG_READER_APART (ASSUME `rd_tab_apart hol_flag_layout bw`)) THEN
  SUBGOAL_THEN `24 < nctl /\ 29 < nctl /\ 17 < nctl` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  let ready = end_itlist CONJ [ASSUME `pl_progs_ok progs`; ASSUME `(progs:num->tisa_prog) 11 = ty_list`;
    ASSUME `32 < nctl`] in
  MAP_EVERY ASSUME_TAC (CONJUNCTS(MATCH_MP TYAPP_BODY_ADMISSION ready)) THEN
  let kern = [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`] in
  let prefix = `pl_tyapp_prefix:(int64 list)list` and body = `pl_plan_tyapp:(int64 list)list`
  and count = `pl_inc_cnt:(int64 list)list` in
  let res = `res:int64#num#(int64->byte)#int64` and p = `p:int64#num#(int64->byte)#int64`
  and q = `q:int64#num#(int64->byte)#int64` in
  let result_m r = subst [r,`z:int64#num#(int64->byte)#int64`] `FST(SND(SND(z:int64#num#(int64->byte)#int64)))` in
  let receipt r = subst [r,`z:int64#num#(int64->byte)#int64`] `SND(SND(SND(z:int64#num#(int64->byte)#int64)))` in
  let tyapp_prefix_length = prove(`LENGTH pl_tyapp_prefix = 4`,
    REWRITE_TAC[pl_tyapp_prefix;pl_prefix_op0;APPEND;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV) in
  MP_TAC(SPECL (kern @ [prefix;`APPEND pl_plan_tyapp pl_inc_cnt`;`0`;`m:int64->byte`;`used:int64`;res]) DRV_SEM_APPEND) THEN
  ASM_REWRITE_TAC[GSYM pl_handler_tyapp;tyapp_prefix_length;ADD_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN p (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "after-decode"))) THEN
  let host = [`inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`] in
  MP_TAC(SPECL (host @ [`0`;`m:int64->byte`;`used:int64`;p;`cw:num->num`;ns;`stk:num list`;`c:num`]) TAB_TYAPP_PREFIX_DRV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `cw1:num->num` (X_CHOOSE_THEN `xs:num list` (X_CHOOSE_THEN `c1:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "wire")))))))) THEN
  let p_ok = `FST(p:int64#num#(int64->byte)#int64) = word 1` in
  ASM_CASES_TAC p_ok THENL
   [ALL_TAC;
    USE_THEN "after-decode" (SUBST1_TAC o REWRITE_RULE[ASSUME(mk_neg p_ok)]) THEN
    MAP_EVERY EXISTS_TAC [`cw1:num->num`;ns;`xs:num list`;`c1:num`] THEN ASM_REWRITE_TAC[PL_GROWS_REFL;GSYM NOT_LT]] THEN
  USE_THEN "after-decode" (ASSUME_TAC o REWRITE_RULE
    [ASSUME p_ok;ASSUME `SND(SND(SND(p:int64#num#(int64->byte)#int64))) = used`]) THEN
  USE_THEN "wire" (fun th ->
    let read = MP th (ASSUME p_ok) in
    ASSUME_TAC(CONJUNCT1 read) THEN X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `rest:num list`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "decoded-cw")))) (CONJUNCT2 read)) THEN
  SUBGOAL_THEN `cw1 8 = n /\ cw1 12 = LENGTH(xs:num list) /\ cw1 13 = 0 /\
      (!j. j = 7 \/ j = 17 \/ 18 <= j /\ j < 24 ==> cw1 j = cw j)` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [USE_THEN "decoded-cw" (fun th -> REWRITE_TAC[th;pl_set;ARITH_EQ]) THEN
    SIMP_TAC[ARITH_RULE `j = 7 \/ j = 17 \/ 18 <= j /\ j < 24 ==>
        ~(j = 13) /\ ~(j = 12) /\ ~(j = 8) /\ ~(j = 24)`];ALL_TAC] THEN
  SUBGOAL_THEN `pl_inv (cw1,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),xs)` ASSUME_TAC THENL
   [USE_THEN "decoded-cw" (fun th -> REWRITE_TAC[th]) THEN MATCH_MP_TAC TYAPP_PREFIX_READY THEN
    EXISTS_TAC `stk:num list` THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL (tl host @ [`0`;`m:int64->byte`;`used:int64`;p]) TYAPP_PREFIX_FLAG_WORDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(REWRITE_RULE[APPEND_NIL] (SPECL [`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;`m:int64->byte`;
    result_m p;`ctx:hupdate list`;`nms:string list`;`tys:(num#num#num)list`;`[]:(num#num#num)list`]
    HOL_FLAG_STORAGE_EXTEND_TYPES)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  let body_length = prove(`LENGTH pl_plan_tyapp = 9`,
    REWRITE_TAC[pl_plan_tyapp;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV) in
  MP_TAC(SPECL (kern @ [body;count;`4`;result_m p;`used:int64`;res]) DRV_SEM_APPEND) THEN
  ASM_REWRITE_TAC[body_length;ARITH_RULE `4 + 9 = 13`] THEN
  DISCH_THEN(X_CHOOSE_THEN q (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "after-body"))) THEN
  let call = [`4`;result_m p;`used:int64`;q] in
  MP_TAC(SPECL (host @ call @ [`cw1:num->num`] @ pl_ns_vars @ [`xs:num list`]) TAB_TYAPP_PLAN_DRIVER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `cw2:num->num` (X_CHOOSE_THEN `ns2:nstate`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "published")))))))) THEN
  MP_TAC(SPECL (tl host @ call @ [`inp:num list`;`c1:num`]) TYAPP_BODY_FLAGS_AND_READER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  let q_ok = `FST(q:int64#num#(int64->byte)#int64) = word 1` in
  ASM_CASES_TAC q_ok THENL
   [ALL_TAC;
    USE_THEN "after-body" (SUBST1_TAC o REWRITE_RULE[ASSUME(mk_neg q_ok)]) THEN
    MAP_EVERY EXISTS_TAC [`cw2:num->num`;`ns2:nstate`;`xs:num list`;`c1:num`] THEN ASM_REWRITE_TAC[]] THEN
  USE_THEN "after-body" (ASSUME_TAC o REWRITE_RULE[ASSUME q_ok]) THEN
  USE_THEN "published" (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o C MP (ASSUME q_ok)) THEN
  MP_TAC(SPECL (host @ call @ [`cw1:num->num`;ns;`xs:num list`;`cw2:num->num`;`ns2:nstate`]) TYAPP_BODY_CONTROL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL (host @ [`13`;result_m q;receipt q;res;`cw2:num->num`;`ns2:nstate`;`xs:num list`;`c1:num`]) TAB_INC_COUNT_DRV) THEN
  ASM_REWRITE_TAC[NOT_LT] THEN DISCH_THEN(X_CHOOSE_THEN `cw3:num->num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "count")))))) THEN
  SUBGOAL_THEN `val(SND(SND(SND(res:int64#num#(int64->byte)#int64)))) <= val(budget:int64)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`cw3:num->num`;`ns2:nstate`;`xs:num list`;`c1:num`] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`n:num`;`rest:num list`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TAB_INV_GROWS THEN MAP_EVERY EXISTS_TAC [`cw:num->num`;ns;`stk:num list`] THEN
    ASM_SIMP_TAC[pl_set;ARITH_EQ;ARITH_RULE `7 < 24 /\ 22 < 24`] THEN
    MATCH_MP_TAC PL_INV_CW THEN EXISTS_TAC `cw2:num->num` THEN ASM_SIMP_TAC[ARITH_RULE `j <= 6 ==> ~(j = 17)`];
    USE_THEN "count" MP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[WORD_SMALL_NE] THEN
    ASM_SIMP_TAC[pl_set;ARITH_EQ;ARITH_RULE `17 < 24`];
    GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[pl_set;ARITH_RULE
      `18 <= j /\ j < 24 ==> ~(j = 17) /\ ~(j = 13) /\ ~(j = 12) /\ ~(j = 8) /\ ~(j = 24)`]]);;
