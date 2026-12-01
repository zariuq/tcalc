needs "native/hol/kernel_source_load.ml";;
needs "native/driver/records.ml";;
needs "native/leaves/hyps_find/hyps_find_keys.ml";;
needs "native/leaves/hyps_find/hyps_find_program.ml";;
needs "native/hol/tables_tyapp_record.ml";;
needs "native/hol/reader_ids_tab.ml";;
needs "native/hol/tables_work_frame.ml";;
needs "native/hol/declaration_return.ml";;

(* Relate the read-only leaf's physical list to the existing record plan. *)




let HF_ROWS3_LENGTH = prove
 (`!t. LENGTH(pl_rows3 t 0 (val(intern_count t))) = val(intern_count t)`,
  REWRITE_TAC[pl_rows3;LENGTH_LIST_OF_SEQ]);;

let HF_ROWS3_KEY = prove
 (`!t i. i < val(intern_count t)
         ==> EL i (pl_rows3 t 0 (val(intern_count t))) =
             pl_key (val(intern_word t (2 * i))) (val(intern_word t (2 * i + 1)))`,
  SIMP_TAC[pl_rows3;EL_LIST_OF_SEQ;pl_w;pl_key;intern_word]);;

let HF_LIST_PL_IDS = prove
 (`!ids t l. hf_list t l ids <=> pl_ids (pl_rows3 t 0 (val(intern_count t))) l ids`,
  LIST_INDUCT_TAC THEN MAP_EVERY X_GEN_TAC [`state:tisa_state`;`row:num`] THEN
  ASM_CASES_TAC `row < val(intern_count state)` THEN
  ASM_SIMP_TAC[hf_list;pl_ids;HF_ROWS3_LENGTH;HF_ROWS3_KEY;
               HYPS_FIND_NIL_KEY;HYPS_FIND_CELL_KEY] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC;RIGHT_EXISTS_AND_THM;UNWIND_THM1]);;

let HF_OPLIST = prove
 (`!t. hf_ops t = pl_oplist t 6 (val(tisa_fword t 22)) (val(tisa_fword t 23))`,
  REWRITE_TAC[hf_ops;pl_oplist;LIST_EQ;LENGTH_LIST_OF_SEQ] THEN
  SIMP_TAC[EL_LIST_OF_SEQ;hf_op;pl_w]);;

let HF_WORD_GUARDS = prove
 (`!t x. hf_valid t x <=>
          x < val(pl_w t 4 0) /\ pl_w t 5 x = word 0 /\ pl_w t 3 (5 * x + 3) = word 1`,
  REWRITE_TAC[hf_valid;pl_w]);;

let HF_GUARD_WORDS = prove
 (`!t. hf_valid t =
     (\x. x < val(pl_w t 4 0) /\ pl_w t 5 x = word 0 /\ pl_w t 3 (5 * x + 3) = word 1)`,
  REWRITE_TAC[FUN_EQ_THM;HF_WORD_GUARDS]);;

let HF_IMAGE_WORDS = prove
 (`!t. hf_img t = (\x. val(pl_w t 3 (5 * x + 4)))`,
  REWRITE_TAC[FUN_EQ_THM;hf_img;pl_w]);;

let HF_INPUT_WORDS = prove
 (`!t. hf_ante t <=>
     intern_ok t /\ 8 * (val(tisa_fword t 22) + val(tisa_fword t 23)) <= val(tisa_len t 6) /\
     40 * val(pl_w t 4 0) <= val(tisa_len t 3) /\ 8 * val(pl_w t 4 0) <= val(tisa_len t 5)`,
  REWRITE_TAC[hf_ante;pl_w]);;

(* Keep the loop proof in the vocabulary of its memory reads. The exported
   leaf contract interprets those reads as the plan's canonical row list. *)
let PL_HYPS_FIND_SPEC_FROM_RUN = prove
 (`(!t k u. tisa_entry_ok hyps_find t /\ tisa_run hyps_find t = TStop k u
            ==> hyps_find_post t k u)
     ==> pl_hyps_find_spec hyps_find`,
  REWRITE_TAC[pl_hyps_find_spec;pl_leaf_ok;HYPS_FIND_LEAF_WF;HYPS_FIND_DECLS] THEN
  DISCH_THEN(fun correct ->
    let run = SPECL [`t:tisa_state`;`k:num`;`u:tisa_state`] correct in
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_THEN(fun entry ->
        let post = REWRITE_RULE[hyps_find_post] (MP run entry) in
        ACCEPT_TAC(CONJ (CONJUNCT1 post) (CONJUNCT1(CONJUNCT2 post))));
      REPEAT GEN_TAC THEN DISCH_THEN(fun admitted ->
        let entry,rest = CONJ_PAIR admitted in
        let execution,geometry = CONJ_PAIR rest in
        let post = REWRITE_RULE[hyps_find_post] (MP run (CONJ entry execution)) in
        let valid = REWRITE_RULE[HF_INPUT_WORDS;hf_cond;hf_found;HF_GUARD_WORDS;
          HF_IMAGE_WORDS;HF_OPLIST;HF_LIST_PL_IDS] (last(CONJUNCTS post)) in
        REWRITE_TAC[LET_DEF;LET_END_DEF] THEN BETA_TAC THEN
        ACCEPT_TAC(MP valid geometry))]));;

(* Opcode 53 uses the counted operand reader already used by TYAPP, followed
   by the conclusion ID in control word 10. The plan's body is read-only. *)
let pl_alpha_conclusion = new_definition
 (mk_eq(`pl_alpha_conclusion:int64 list`,subst [`10`,`k:num`] pl_leb_step_tm));;

let pl_alpha_prefix = new_definition
 `pl_alpha_prefix = APPEND pl_tyapp_prefix [pl_alpha_conclusion]`;;

let pl_handler_expect_alpha = new_definition
 `pl_handler_expect_alpha = APPEND pl_alpha_prefix (APPEND pl_plan_expect_alpha pl_inc_cnt)`;;

let TAB_ALPHA_CONCLUSION_DRV = prove
 (`!inp progs bw ctl nctl budget cfr i m used res cw (s:nstate) stk c.
      progs 26 = leb_next /\ 10 < nctl /\ ~(val budget < val used) /\ rd_tab_apart hol_layout bw /\
      drv_sem progs bw ctl budget cfr [pl_alpha_conclusion] i m used res /\
      tab_rel hol_tables hol_layout inp bw ctl nctl cfr m (cw,s,stk) /\ rd_rel bw ctl nctl cfr m inp c
      ==> ?cw' c'. tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res))) (cw',s,stk) /\
                    rd_rel bw ctl nctl cfr (FST(SND(SND res))) inp c' /\ SND(SND(SND res)) = used /\
                    (FST res = word 0 \/ FST res = word 1) /\
                    (FST res = word 1 ==> ?v. leb_fires (rd_from inp c) v /\ c' = c + LENGTH(leb_enc v) /\
                                              cw' = pl_set cw 10 v)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_const_app "drv_sem" o concl)) THEN
  CONV_TAC (LAND_CONV(REWRITE_CONV[pl_alpha_conclusion;drv_sem] THENC STEP_EL_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:tisa_state` (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "after-operand"))))))) THEN
  let step = rhs(concl pl_alpha_conclusion) in
  let after = list_mk_comb(`drv_after`,[`ctl:int64`;step;`u:tisa_state`]) in
  let out_cw = `pl_set cw 10 (val(tisa_fword u 19))` in
  MP_TAC(ISPECL [`hol_tables`;`hol_layout:tabdesc list`;`inp:num list`;`bw:num->int64`;`ctl:int64`;
    `nctl:num`;`budget:int64`;`cfr:int64`;step;`m:int64->byte`;`used:int64`;`t:tisa_state`;
    `k:num`;`u:tisa_state`;`cw:num->num`;`s:nstate`;`stk:num list`;`c:num`] TAB_STEP_LEB) THEN
  CONV_TAC STEP_EL_CONV THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (DISJ_CASES_THEN2 (X_CHOOSE_THEN `v:num` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) STRIP_ASSUME_TAC))) THENL
   [USE_THEN "after-operand" (MP_TAC o REWRITE_RULE[ASSUME `tisa_fword u 18 = word 1`;drv_sem]) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FST;SND] THEN
    MAP_EVERY EXISTS_TAC [out_cw;`c + LENGTH(leb_enc v)`] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `v:num` THEN ASM_REWRITE_TAC[];
    USE_THEN "after-operand" (MP_TAC o REWRITE_RULE[ASSUME `tisa_fword u 18 = word 0`;WORD_SMALL_NE]) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FST;SND] THEN
    ASSUME_TAC(CONJUNCT1(REWRITE_RULE[rd_rel] (ASSUME `rd_rel bw ctl nctl cfr m inp c`))) THEN
    MP_TAC(SPECL [`hol_layout:tabdesc list`;`inp:num list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;
      `cfr:int64`;after;out_cw;`s:nstate`;`stk:num list`] TAB_INPUT_READER) THEN
    ASM_REWRITE_TAC[last(CONJUNCTS HOL_LAYOUT_MEMS)] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [out_cw;list_mk_comb(`pl_mw`,[after;`bw 58:int64`;`0`])] THEN
    ASM_REWRITE_TAC[WORD_SMALL_NE]]);;

let TAB_ALPHA_PREFIX_DRV = prove
 (`!inp progs bw ctl nctl budget cfr i m used res cw (s:nstate) stk c.
      rd_progs_ok progs /\ progs 3 = eqw /\ progs 27 = ids_next /\ 24 < nctl /\
      ~(val budget < val used) /\ rd_tab_apart hol_layout bw /\
      drv_sem progs bw ctl budget cfr pl_alpha_prefix i m used res /\
      tab_rel hol_tables hol_layout inp bw ctl nctl cfr m (cw,s,stk) /\ rd_rel bw ctl nctl cfr m inp c
      ==> ?cw' xs c'. tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res))) (cw',s,xs) /\
                      rd_rel bw ctl nctl cfr (FST(SND(SND res))) inp c' /\
                      SND(SND(SND res)) = used /\
                      (FST res = word 0 \/ FST res = word 1 \/ FST res = word 2) /\
                      (FST res = word 1 ==> cw 20 = 1 /\ ?h v rest.
                          rd_from inp c = APPEND (APPEND (leb_enc h) (APPEND (holr_ids xs) (leb_enc v))) rest /\
                          c' = c + LENGTH(APPEND (leb_enc h) (APPEND (holr_ids xs) (leb_enc v))) /\
                          cw' = pl_set (pl_set (pl_set (pl_set (pl_set cw 24 1) 8 h) 12 (LENGTH xs)) 13 0) 10 v)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let drv = [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`] in
  let host = [`inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`] in
  let p = `p:int64#num#(int64->byte)#int64` and res = `res:int64#num#(int64->byte)#int64` in
  let count_mem = `FST(SND(SND(p:int64#num#(int64->byte)#int64)))` in
  let counted = `FST(p:int64#num#(int64->byte)#int64) = word 1` in
  let len = prove(`LENGTH pl_tyapp_prefix = 4`,
    REWRITE_TAC[pl_tyapp_prefix;pl_prefix_op0;LENGTH;APPEND] THEN CONV_TAC NUM_REDUCE_CONV) in
  MP_TAC(SPECL (drv @ [`pl_tyapp_prefix`;`[pl_alpha_conclusion]`;`i:num`;`m:int64->byte`;`used:int64`;res])
    DRV_SEM_APPEND) THEN ASM_REWRITE_TAC[GSYM pl_alpha_prefix;len] THEN
  DISCH_THEN(X_CHOOSE_THEN p (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "counted"))) THEN
  MP_TAC(SPECL (host @ [`i:num`;`m:int64->byte`;`used:int64`;p;`cw:num->num`;`s:nstate`;
    `stk:num list`;`c:num`]) TAB_TYAPP_PREFIX_DRV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cw1:num->num` (X_CHOOSE_THEN `xs:num list` (X_CHOOSE_THEN `c1:num`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "operand-list")))))))) THEN
  ASM_CASES_TAC counted THENL
   [ALL_TAC;
    USE_THEN "counted" (SUBST1_TAC o REWRITE_RULE[ASSUME(mk_neg counted)]) THEN
    MAP_EVERY EXISTS_TAC [`cw1:num->num`;`xs:num list`;`c1:num`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]] THEN
  USE_THEN "counted" (ASSUME_TAC o REWRITE_RULE[ASSUME counted;
    ASSUME `SND(SND(SND(p:int64#num#(int64->byte)#int64))) = used`]) THEN
  USE_THEN "operand-list" (fun th ->
    let fired = MP th (ASSUME counted) in
    ASSUME_TAC(CONJUNCT1 fired) THEN
    X_CHOOSE_THEN `h:num` (X_CHOOSE_THEN `rest1:num list`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) (CONJUNCT2 fired)) THEN
  ASSUME_TAC(MATCH_MP (ARITH_RULE `24 < n ==> 10 < n`) (ASSUME `24 < nctl`)) THEN
  ASSUME_TAC(el 1(CONJUNCTS(REWRITE_RULE[rd_progs_ok] (ASSUME `rd_progs_ok progs`)))) THEN
  MP_TAC(SPECL (host @ [`i + 4`;count_mem;`used:int64`;res;`cw1:num->num`;`s:nstate`;
    `xs:num list`;`c1:num`]) TAB_ALPHA_CONCLUSION_DRV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cw2:num->num` (X_CHOOSE_THEN `c2:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "conclusion"))))))) THEN
  MAP_EVERY EXISTS_TAC [`cw2:num->num`;`xs:num list`;`c2:num`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN(fun fired -> USE_THEN "conclusion" (MP_TAC o C MP fired)) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  let first = ASSUME `rd_from inp c = APPEND (APPEND (leb_enc h) (holr_ids xs)) rest1` in
  let readback = MATCH_MP RD_FROM_APPEND first in
  let decoded = ASSUME `leb_fires (rd_from inp (c + LENGTH(APPEND (leb_enc h) (holr_ids xs)))) v` in
  X_CHOOSE_THEN `rest:num list` (fun last ->
     let tail = TRANS readback last in
     let joined = TRANS first (AP_TERM `APPEND(APPEND (leb_enc h) (holr_ids xs))` tail) in
     LABEL_TAC "encoded-operands" (REWRITE_RULE[first;APPEND_ASSOC] joined))
    (CONJUNCT2(REWRITE_RULE[leb_fires] decoded)) THEN
  MAP_EVERY EXISTS_TAC [`h:num`;`v:num`;`rest:num list`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[APPEND_ASSOC] THEN USE_THEN "encoded-operands" ACCEPT_TAC;
    ASM_REWRITE_TAC[LENGTH_APPEND;ADD_ASSOC]]);;

let TAB_SLOTS_APPEND_LEFT = prove
 (`!L R j. MEM j (tab_slots L) ==> MEM j (tab_slots (APPEND L R))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[TAB_SLOTS_CLAUSES;APPEND;MEM_APPEND;MEM] THENL
   [MESON_TAC[TAB_SLOTS_STK];ASM_MESON_TAC[]]);;

let TAB_LAYOUT_APPEND_LEFT = prove
 (`!L R bw ctl nctl cfr.
     tab_layout (APPEND L R) bw ctl nctl cfr ==> tab_layout L bw ctl nctl cfr`,
  REWRITE_TAC[tab_layout] THEN MESON_TAC[TAB_SLOTS_APPEND_LEFT]);;

let TAB_REL_APPEND_LEFT = prove
 (`!tb L R inp bw ctl nctl cfr m cw (s:S) stk.
     tab_rel tb (APPEND L R) inp bw ctl nctl cfr m (cw,s,stk)
     ==> tab_rel tb L inp bw ctl nctl cfr m (cw,s,stk)`,
  REWRITE_TAC[tab_rel;ALL_APPEND] THEN MESON_TAC[TAB_LAYOUT_APPEND_LEFT]);;

(* Lookup plans may write the work span and their temporary control words.
   The table and stack values survive every outcome, including a failed
   lookup whose work has already been written. *)
let TAB_WORK_PLAN_FRAME = prove
 (`!tb L inp progs bw ctl nctl budget cfr P i m used res cw (s:S) stk.
      tab_rel tb L inp bw ctl nctl cfr m (cw,s,stk) /\
      drv_sem progs bw ctl budget cfr P i m used res /\
      tab_rd_plan_ok L progs nctl P /\ 24 <= nctl /\
      (!d. MEM d L ==> ~MEM 42 (tab_dslots d)) /\
      (!st. MEM st P ==> 24 <= val(EL 17 st)) /\
      (!st r. MEM st P /\ tisa_rw (tisa_decls (progs(val(EL 0 st)))) r
             ==> val(EL (1 + r) st) = 42)
      ==> ?cw'. tab_rel tb L inp bw ctl nctl cfr (FST(SND(SND res))) (cw',s,stk) /\
                (!j. j < 24 ==> cw' j = cw j)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[tab_rel] (ASSUME `tab_rel tb L inp bw ctl nctl cfr m (cw,(s:S),stk)`)) THEN
  STRIP_ASSUME_TAC(SPEC `L:tabdesc list` TAB_SLOTS_STK) THEN
  let driver = [`L:tabdesc list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;
    `budget:int64`;`cfr:int64`;`P:(int64 list)list`;`i:num`;`m:int64->byte`;`used:int64`;
    `res:int64#num#(int64->byte)#int64`] in
  SUBGOAL_THEN `!j a. MEM j (tab_slots L) /\ ~(j = 42) /\ drv_in a (bw j) (val(bw(j + 1)))
      ==> FST(SND(SND(res:int64#num#(int64->byte)#int64))) a = (m:int64->byte) a` (LABEL_TAC "body-span") THENL
   [MAP_EVERY X_GEN_TAC [`j:num`;`a:int64`] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(SPECL (driver @ [`j:num`]) TAB_PLAN_KEEPS_SLOT) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[tab_rd_plan_ok;EQ_SYM_EQ];
      DISCH_THEN(MATCH_MP_TAC o SPEC `a:int64`) THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < 24 ==> pl_mw (FST(SND(SND(res:int64#num#(int64->byte)#int64)))) ctl j = cw j`
    (LABEL_TAC "stable-control") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN MP_TAC(SPECL (driver @ [`j:num`]) TAB_PLAN_CW_KEPT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC;
      X_GEN_TAC `st:int64 list` THEN DISCH_TAC THEN
      MP_TAC(MP(SPEC `st:int64 list` (ASSUME `!(st:int64 list). MEM st P ==> 24 <= val(EL 17 st)`))
        (ASSUME `MEM (st:int64 list) P`)) THEN ASM_ARITH_TAC];
      DISCH_THEN SUBST1_TAC THEN UNDISCH_TAC `pl_cwords ctl nctl m cw` THEN
      REWRITE_TAC[pl_cwords] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `pl_mw (FST(SND(SND(res:int64#num#(int64->byte)#int64)))) ctl` THEN
  ASM_REWRITE_TAC[tab_rel;pl_cwords] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "stable-control" (MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `d:tabdesc` THEN DISCH_TAC THEN
    MATCH_MP_TAC TAB_MEM_AGREE THEN EXISTS_TAC `m:int64->byte` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `MEM j (tab_slots L) /\ ~(j = 42)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[TAB_SLOTS_DESC];ALL_TAC] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`L:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;`j:num`] TAB_LAYOUT_SLOT) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[LT_IMP_LE];
      GEN_TAC THEN DISCH_TAC THEN USE_THEN "body-span" (MATCH_MP_TAC o SPECL [`j:num`;`a:int64`]) THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC PL_STK_AGREE THEN EXISTS_TAC `m:int64->byte` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`L:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;`40`] TAB_LAYOUT_SLOT) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN MESON_TAC[LT_IMP_LE];
      GEN_TAC THEN DISCH_TAC THEN USE_THEN "body-span" (MATCH_MP_TAC o CONV_RULE NUM_REDUCE_CONV o
       SPECL [`40`;`a:int64`]) THEN ASM_REWRITE_TAC[]]]);;

(* The work span has a place in the layout, but it has no descriptor.
   A call that writes only there changes just its payload in the relation. *)
let TAB_STEP_WORK_KEEP = prove
 (`!tb L inp prog bw ctl nctl budget cfr st m used t k u cw (s:S) stk.
      tab_rel tb L inp bw ctl nctl cfr m (cw,s,stk) /\
      (!d. MEM d L ==> ~MEM 42 (tab_dslots d)) /\
      drv_child bw ctl budget cfr st m used t /\ tisa_leaf_wf prog /\
      tisa_entry_ok prog t /\ tisa_run prog t = TStop k u /\
      val(EL 17 st) < nctl /\ 6 < val(EL 17 st) /\
      (!r. tisa_rw (tisa_decls prog) r ==> val(EL (1 + r) st) = 42)
      ==> tab_rel tb L inp bw ctl nctl cfr (drv_after ctl st u)
            (pl_set cw (val(EL 17 st)) (val(tisa_fword u 19)),s,stk)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tab_rel] o check (is_const_app "tab_rel" o concl)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[tab_layout] (ASSUME `tab_layout L bw ctl nctl cfr`)) THEN
  STRIP_ASSUME_TAC(SPEC `L:tabdesc list` TAB_SLOTS_STK) THEN
  SUBGOAL_THEN `!a. ~drv_stack cfr a /\ ~drv_in a (bw 42) (val(bw 43)) /\
                    ~drv_in a (word_add ctl (word(8 * val(EL 17 st)))) 8
                    ==> drv_after ctl st u a = (m:int64->byte) a` (LABEL_TAC "keep") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(SPECL [`prog:tisa_prog`;`[42]:num list`;`bw:num->int64`;`ctl:int64`;
      `nctl:num`;`budget:int64`;`cfr:int64`;`st:int64 list`;`m:int64->byte`;`used:int64`;
      `t:tisa_state`;`k:num`;`u:tisa_state`;`a:int64`] TAB_CALL_KEEPS) THEN
    ASM_REWRITE_TAC[MEM;FORALL_UNWIND_THM2] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j a. MEM j (tab_slots L) /\ ~(j = 42) /\ drv_in a (bw j) (val(bw(j + 1)))
                      ==> drv_after ctl st u a = (m:int64->byte) a` (LABEL_TAC "span") THENL
   [MAP_EVERY X_GEN_TAC [`j:num`;`a:int64`] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    (let slot = MP (SPECL [`L:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;
      `j:num`;`val(EL 17 (st:int64 list))`;`a:int64`] TAB_SLOT_ADDR)
      (end_itlist CONJ [ASSUME `tab_layout L bw ctl nctl cfr`;ASSUME `MEM j (tab_slots L)`;
        ASSUME `val(EL 17 (st:int64 list)) < nctl`;ASSUME `drv_in a (bw j) (val(bw(j + 1)))`]) in
    ASSUME_TAC(CONJUNCT1 slot) THEN ASSUME_TAC(CONJUNCT2 slot) THEN
    USE_THEN "keep" (MATCH_MP_TAC o SPEC `a:int64`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DRV_APART_IN THEN
    MAP_EVERY EXISTS_TAC [`bw(j:num):int64`;`val(bw(j + 1):int64)`] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `drv_apart (bw j) (val(bw(j + 1))) (bw 42) (val(bw(42 + 1)))` MP_TAC THENL
     [ASM_MESON_TAC[];CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]]);
    ALL_TAC] THEN
  MATCH_MP_TAC TAB_REL_AGREE_OPERANDS THEN
  MAP_EVERY EXISTS_TAC [`m:int64->byte`;`stk:num list`] THEN
  ASM_REWRITE_TAC[drv_after;DRV_WORD_WRITE_SAME] THEN REWRITE_TAC[GSYM drv_after] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`d:tabdesc`;`j:num`;`a:int64`] THEN STRIP_TAC THEN
    USE_THEN "span" (MATCH_MP_TAC o SPECL [`j:num`;`a:int64`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[TAB_SLOTS_DESC];
    X_GEN_TAC `a:int64` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    (let control = MP (SPECL [`L:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;`a:int64`] TAB_CTL_ADDR)
      (CONJ (ASSUME `tab_layout L bw ctl nctl cfr`) (ASSUME `drv_in a ctl (8 * nctl)`)) in
    ASSUME_TAC control THEN USE_THEN "keep" (MATCH_MP_TAC o SPEC `a:int64`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DRV_APART_IN THEN
    MAP_EVERY EXISTS_TAC [`ctl:int64`;`8 * nctl`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`L:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;`42`] TAB_LAYOUT_SLOT) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);
    MATCH_MP_TAC PL_STK_AGREE THEN EXISTS_TAC `m:int64->byte` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`L:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;`40`] TAB_LAYOUT_SLOT) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[LT_IMP_LE];
      X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
      USE_THEN "span" (MATCH_MP_TAC o CONV_RULE NUM_REDUCE_CONV o SPECL [`40`;`a:int64`]) THEN
      ASM_REWRITE_TAC[ARITH_EQ]]]);;

let PL_ITAB_CANONICAL = prove
 (`!bw j m rows. pl_itab bw j m rows ==> !i. i < LENGTH rows ==> FST(EL i rows) < 8`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pl_itab] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:tisa_state` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[FST;MOD_LT_EQ;ARITH_EQ]);;

let PLAN_REL_CANONICAL = prove
 (`!bw ctl nctl cfr m cw ctx nms tys ntms dbs ths nmap ymap drops pol stk.
      plan_rel bw ctl nctl cfr m (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk)
      ==> tab_canon (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol)`,
  REWRITE_TAC[plan_rel;tab_canon] THEN MESON_TAC[PL_ITAB_CANONICAL]);;

let PL_STEP_WORK_KEEP = prove
 (`!prog bw ctl nctl budget cfr st m used t k u cw ctx nms tys ntms dbs ths nmap ymap drops pol stk.
      plan_rel bw ctl nctl cfr m (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
      drv_child bw ctl budget cfr st m used t /\ tisa_leaf_wf prog /\
      tisa_entry_ok prog t /\ tisa_run prog t = TStop k u /\
      val(EL 17 st) < nctl /\ 6 < val(EL 17 st) /\
      (!r. tisa_rw (tisa_decls prog) r ==> val(EL (1 + r) st) = 42)
      ==> plan_rel bw ctl nctl cfr (drv_after ctl st u)
            (pl_set cw (val(EL 17 st)) (val(tisa_fword u 19)),
             (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let before = ASSUME `plan_rel bw ctl nctl cfr m (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk)` in
  let canonical = MATCH_MP PLAN_REL_CANONICAL before in
  let common = [`[]:num list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`] in
  let tail = pl_ns_vars @ [`stk:num list`] in
  let transfer m cw = MP (SPECL (common @ [m;cw] @ tail) PLAN_REL_TAB) canonical in
  ASSUME_TAC(EQ_MP (transfer `m:int64->byte` `cw:num->num`) before) THEN
  GEN_REWRITE_TAC I [transfer `drv_after ctl st u` `pl_set cw (val(EL 17 st)) (val(tisa_fword u 19))`] THEN
  MATCH_MP_TAC TAB_STEP_WORK_KEEP THEN
  MAP_EVERY EXISTS_TAC [`prog:tisa_prog`;`budget:int64`;`m:int64->byte`;`used:int64`;`t:tisa_state`;`k:num`] THEN
  ASM_REWRITE_TAC[hol_layout_old;MEM] THEN
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[tab_dslots;MEM] THEN CONV_TAC NUM_REDUCE_CONV);;

let expect_alpha_find_step = `EL 5 pl_plan_expect_alpha:int64 list`;;

let EXPECT_ALPHA_FIND_STEP_TAC =
  REWRITE_TAC[pl_plan_expect_alpha] THEN CONV_TAC STEP_EL_CONV2;;

let EXPECT_ALPHA_FIND_STEP = prove
 (`!st. MEM st pl_plan_expect_alpha /\ val(EL 0 st) = 8 ==> st = EL 5 pl_plan_expect_alpha`,
  GEN_TAC THEN REWRITE_TAC[pl_plan_expect_alpha;MEM] THEN ONCE_REWRITE_TAC[IMP_CONJ] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC STEP_EL_CONV2 THEN REWRITE_TAC[]);;

let PL_EXPECT_ALPHA_DB_VIEW = prove
 (`!bw ctl nctl budget cfr m used t dbs.
     pl_layout bw ctl nctl cfr /\ pl_itab bw 6 m dbs /\
     drv_child bw ctl budget cfr (EL 5 pl_plan_expect_alpha) m used t
     ==> intern_ok t /\ pl_rows3 t 0 (val(intern_count t)) = dbs`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;
    expect_alpha_find_step;`m:int64->byte`;`used:int64`;`t:tisa_state`;`6`] PL_I16_CHILD) THEN
  let bindings = prove
   (`val(EL 1 (EL 5 pl_plan_expect_alpha)) = 6 /\
      val(EL 2 (EL 5 pl_plan_expect_alpha)) = 8 /\
      val(EL 3 (EL 5 pl_plan_expect_alpha)) = 10`,EXPECT_ALPHA_FIND_STEP_TAC) in
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[bindings;ARITH_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV o REWRITE_RULE[ADD_CLAUSES]) THEN
  MP_TAC(SPECL [`bw:num->int64`;`6`;`m:int64->byte`;`dbs:(num#num#num)list`;`t:tisa_state`] PL_ITAB_STATE) THEN
  REWRITE_TAC[ADD_CLAUSES;ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LIST_EQ;pl_rows3;LENGTH_LIST_OF_SEQ] THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ;intern_word;GSYM pl_w]);;

let PL_EXPECT_ALPHA_STACK_VIEW = prove
 (`!bw ctl nctl budget cfr m used t cw stk.
     pl_layout bw ctl nctl cfr /\ pl_cwords ctl nctl m cw /\ pl_stk bw m stk /\
     drv_child bw ctl budget cfr (EL 5 pl_plan_expect_alpha) m used t /\
     (!f. 10 <= f /\ f < 18 ==> val(EL f (EL 5 pl_plan_expect_alpha)) < nctl) /\
     cw 13 + cw 12 <= LENGTH stk
     ==> val(tisa_fword t 22) = cw 13 /\ val(tisa_fword t 23) = cw 12 /\
         8 * (cw 13 + cw 12) <= val(tisa_len t 6) /\
         pl_oplist t 6 (cw 13) (cw 12) = list_of_seq (\j. EL (cw 13 + j) stk) (cw 12)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let call = [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;expect_alpha_find_step;
    `m:int64->byte`;`used:int64`;`t:tisa_state`] in
  let fields = prove
   (`val(EL 7 (EL 5 pl_plan_expect_alpha)) = 40 /\ val(EL 10 (EL 5 pl_plan_expect_alpha)) = 13 /\
      val(EL 11 (EL 5 pl_plan_expect_alpha)) = 12`,EXPECT_ALPHA_FIND_STEP_TAC) in
  MP_TAC(SPECL ([`bw:num->int64`;`ctl:int64`;`nctl:num`] @ tl(tl call) @ [`cw:num->num`]) PL_CHILD_ARGS) THEN
  ASM_REWRITE_TAC[fields] THEN STRIP_TAC THEN
  MP_TAC(SPECL (call @ [`6`;`40`]) PL_CHILD_REGION) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[fields;ARITH_EQ] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[pl_stk] (ASSUME `pl_stk bw m stk`)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[pl_oplist;LIST_EQ;LENGTH_LIST_OF_SEQ] THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `cw 13 + j < LENGTH(stk:num list) /\ 8 * (cw 13 + j) + 8 <= val(bw 41:int64)`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL ([`bw:num->int64`;`ctl:int64`;`nctl:num`] @ tl(tl call) @ [`6`;`40`;`cw 13 + j`]) PL_CHILD_W) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[fields;ARITH_EQ;PL_SLOT_MEMS]);;

let PL_EXPECT_ALPHA_TERMS_VIEW = prove
 (`!bw ctl nctl budget cfr m used t ntms drops.
     pl_layout bw ctl nctl cfr /\ pl_rtab bw 12 14 5 m (\i j. pl_f5 (EL i ntms) j) (LENGTH ntms) /\
     pl_marks bw 16 m 2 (LENGTH ntms) drops /\
     drv_child bw ctl budget cfr (EL 5 pl_plan_expect_alpha) m used t
     ==> val(pl_w t 4 0) = LENGTH ntms /\
         40 * LENGTH ntms <= val(tisa_len t 3) /\ 8 * LENGTH ntms <= val(tisa_len t 5) /\
         (!i. i < LENGTH ntms ==> (pl_w t 5 i = word 0 <=> ~MEM (2,i) drops) /\
                                  val(pl_w t 3 (5 * i + 3)) = ntm_ty (EL i ntms) /\
                                  val(pl_w t 3 (5 * i + 4)) = ntm_db (EL i ntms))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[pl_layout] (ASSUME `pl_layout bw ctl nctl cfr`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[pl_rtab] o check (is_const_app "pl_rtab" o concl)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[pl_marks] o check (is_const_app "pl_marks" o concl)) THEN
  let call = [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;expect_alpha_find_step;
    `m:int64->byte`;`used:int64`;`t:tisa_state`] in
  let fields = prove
   (`val(EL 4 (EL 5 pl_plan_expect_alpha)) = 12 /\ val(EL 5 (EL 5 pl_plan_expect_alpha)) = 14 /\
      val(EL 6 (EL 5 pl_plan_expect_alpha)) = 16`,EXPECT_ALPHA_FIND_STEP_TAC) in
  let region r j = MP_TAC(SPECL (call @ [r;j]) PL_CHILD_REGION) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[fields;ARITH_EQ] THEN STRIP_TAC in
  let read r j i = MP_TAC(SPECL ([`bw:num->int64`;`ctl:int64`;`nctl:num`] @ tl(tl call) @ [r;j;i]) PL_CHILD_W) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[fields;PL_SLOT_MEMS;ARITH_EQ;ADD_CLAUSES] in
  region `3` `12` THEN region `5` `16` THEN
  SUBGOAL_THEN `val(pl_w t 4 0) = LENGTH(ntms:(num#num#num#num#num)list)` ASSUME_TAC THENL
   [read `4` `14` `0` THEN SIMP_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[] THEN
  REPEAT(CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC]) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [read `5` `16` `i:num` THEN ANTS_TAC THENL [ASM_ARITH_TAC;STRIP_TAC] THEN
    ASM_SIMP_TAC[GSYM VAL_EQ_0];
    read `3` `12` `5 * i + 3` THEN ANTS_TAC THENL [ASM_ARITH_TAC;STRIP_TAC] THEN
    ASM_SIMP_TAC[pl_f5;ARITH_EQ;ARITH_RULE `3 < 5`];
    read `3` `12` `5 * i + 4` THEN ANTS_TAC THENL [ASM_ARITH_TAC;STRIP_TAC] THEN
    ASM_SIMP_TAC[pl_f5;ARITH_EQ;ARITH_RULE `4 < 5`]]);;

let PL_EXPECT_ALPHA_FIND_RUN = prove
 (`!bw ctl nctl budget cfr m used t k u cw ctx nms tys ntms dbs ths nmap ymap drops pol stk.
     pl_hyps_find_spec hyps_find /\
     plan_rel bw ctl nctl cfr m (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     (!f. 10 <= f /\ f < 18 ==> val(EL f (EL 5 pl_plan_expect_alpha)) < nctl) /\
     drv_child bw ctl budget cfr (EL 5 pl_plan_expect_alpha) m used t /\
     tisa_entry_ok hyps_find t /\ tisa_run hyps_find t = TStop k u
     ==> pl_findl ntms drops dbs stk (cw 13) (cw 12) k (val(tisa_fword u 19))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[pl_findl] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[plan_rel] o check (is_const_app "plan_rel" o concl)) THEN
  let at = [`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;
    `m:int64->byte`;`used:int64`;`t:tisa_state`] in
  MP_TAC(SPECL (at @ [`dbs:(num#num#num)list`]) PL_EXPECT_ALPHA_DB_VIEW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL (at @ [`cw:num->num`;`stk:num list`]) PL_EXPECT_ALPHA_STACK_VIEW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL (at @ [`ntms:(num#num#num#num#num)list`;`drops:(num#num)list`]) PL_EXPECT_ALPHA_TERMS_VIEW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. x < LENGTH ntms /\ pl_w t 5 x = word 0 /\ pl_w t 3 (5 * x + 3) = word 1) =
    (\x. holr_live 2 x (LENGTH ntms) drops /\ ntm_ty (EL x ntms) = 1)` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;holr_live] THEN X_GEN_TAC `x:num` THEN ASM_CASES_TAC `x < LENGTH (ntms:(num#num#num#num#num)list)` THEN
    ASM_SIMP_TAC[GSYM VAL_EQ;VAL_WORD_0;VAL_WORD_1] THEN ASM_MESON_TAC[VAL_EQ_0];
    ALL_TAC] THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  ABBREV_TAC `xs = list_of_seq (\j. EL (cw 13 + j) (stk:num list)) (cw 12)` THEN
  ASM_CASES_TAC `ALL (\x. holr_live 2 x (LENGTH ntms) drops /\ ntm_ty (EL x ntms) = 1) (xs:num list)` THENL
   [SUBGOAL_THEN
     `MAP (\x. val(pl_w t 3 (5 * x + 4))) (xs:num list) = MAP (\x. ntm_db (EL x ntms)) xs`
       ASSUME_TAC THENL
     [MATCH_MP_TAC MAP_EQ THEN
      FIRST_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM;holr_live] o
        check (fun th -> is_const_app "ALL" (concl th))) THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];
      ALL_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`t:tisa_state`;`k:num`;`u:tisa_state`] o CONJUNCT2 o
    REWRITE_RULE[pl_hyps_find_spec] o check (is_const_app "pl_hyps_find_spec" o concl)) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[]);;

let HYPS_FIND_READBACK = prove
 (`!r. tisa_rw (tisa_decls hyps_find) r <=> r = 7`,
  GEN_TAC THEN REWRITE_TAC[HYPS_FIND_DECLS;tisa_rw;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_CASES_TAC `r < 8` THENL
   [FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
     (ARITH_RULE `r < 8 ==> r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/ r = 7`)) THEN
    CONV_TAC STEP_EL_CONV2 THEN REWRITE_TAC[FST];
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let HYPS_FIND_STATUS_BOUND = prove
 (`!t k u. tisa_run hyps_find t = TStop k u ==> k < 8`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP TISA_RUN_STATUS) THEN
  REWRITE_TAC[HYPS_FIND_TERM;tisa_root;tisa_returns] THEN
  MESON_TAC[ARITH_RULE `(k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4) ==> k < 8`]);;

let PL_IMPL_EXPECT_ALPHA_FINDL = prove
 (`!progs bw ctl nctl budget cfr.
     progs 8 = hyps_find /\ pl_hyps_find_spec hyps_find /\
     (!f. 10 <= f /\ f < 18 ==> val(EL f (EL 5 pl_plan_expect_alpha)) < nctl)
     ==> pl_impl (plan_rel bw ctl nctl cfr) progs bw ctl budget cfr (EL 5 pl_plan_expect_alpha)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let op = prove(`val(EL 0 (EL 5 pl_plan_expect_alpha)) = 8`,EXPECT_ALPHA_FIND_STEP_TAC) in
  REWRITE_TAC[pl_impl;FORALL_PAIR_THM;op] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC ([`m:int64->byte`;`used:int64`;`cw:num->num`] @ pl_ns_vars @
    [`stk:num list`;`t:tisa_state`;`k:num`;`u:tisa_state`]) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let ns = `(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol):nstate` in
  let args = [`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;
    `m:int64->byte`;`used:int64`;`t:tisa_state`;`k:num`;`u:tisa_state`;`cw:num->num`] in
  MP_TAC(SPECL (args @ pl_ns_vars @ [`stk:num list`]) PL_EXPECT_ALPHA_FIND_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASSUME_TAC(MATCH_MP HYPS_FIND_STATUS_BOUND (ASSUME `tisa_run hyps_find t = TStop k u`)) THEN
  let leaf = CONJUNCT1(REWRITE_RULE[pl_hyps_find_spec] (ASSUME `pl_hyps_find_spec hyps_find`)) in
  MP_TAC(SPECL [`t:tisa_state`;`k:num`;`u:tisa_state`] (last(CONJUNCTS(REWRITE_RULE[pl_leaf_ok] leaf)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[plan_rel] o check (is_const_app "plan_rel" o concl)) THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;expect_alpha_find_step;
    `m:int64->byte`;`used:int64`;`t:tisa_state`;`cw:num->num`] PL_CHILD_ARGS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`k:num`;ns] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[pl_leaf;LET_DEF;LET_END_DEF] THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
    EXPECT_ALPHA_FIND_STEP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MATCH_MP_TAC PL_STEP_WORK_KEEP THEN
    MAP_EVERY EXISTS_TAC [`hyps_find:tisa_prog`;`budget:int64`;`m:int64->byte`;`used:int64`;`t:tisa_state`;`k:num`] THEN
    ASM_REWRITE_TAC[HYPS_FIND_LEAF_WF;HYPS_FIND_READBACK;FORALL_UNWIND_THM2] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
      EXPECT_ALPHA_FIND_STEP_TAC;
      EXPECT_ALPHA_FIND_STEP_TAC]]);;

let PL_LEAF_EXPECT_ALPHA_FINDL = prove
 (`!progs bw ctl nctl budget cfr.
     progs 8 = hyps_find /\ pl_hyps_find_spec hyps_find /\ pl_cw_range nctl pl_plan_expect_alpha
     ==> pl_leaf_impl (plan_rel bw ctl nctl cfr) progs bw ctl budget cfr pl_plan_expect_alpha 8`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[pl_leaf_impl] THEN X_GEN_TAC `st:int64 list` THEN STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP EXPECT_ALPHA_FIND_STEP
    (CONJ (ASSUME `MEM (st:int64 list) pl_plan_expect_alpha`) (ASSUME `val(EL 0 (st:int64 list)) = 8`))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC PL_IMPL_EXPECT_ALPHA_FINDL THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[pl_cw_range] o check (is_const_app "pl_cw_range" o concl)) THEN
  ASM_MESON_TAC[]);;

let ALPHA_BODY_FOOTPRINT = prove
 (`!progs nctl st. pl_progs_ok progs /\ progs 8 = hyps_find /\ 31 < nctl /\ MEM st pl_plan_expect_alpha
     ==> tisa_leaf_wf (progs(val(EL 0 st))) /\ val(EL 17 st) < nctl /\ 24 <= val(EL 17 st) /\
         (!r. tisa_rw (tisa_decls (progs(val(EL 0 st)))) r ==> MEM (val(EL (1 + r) st)) [42])`,
  TYAPP_PLAN_PROFILE_TAC [pl_plan_expect_alpha]
    (PL_LEAVES_WF @ PL_LEAVES_RW @ [HYPS_FIND_LEAF_WF;HYPS_FIND_READBACK]));;

let ALPHA_BODY_FIELDS = prove
 (`!nctl. 31 < nctl ==> pl_cw_range nctl pl_plan_expect_alpha`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pl_cw_range;pl_plan_expect_alpha;MEM] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`st:int64 list`;`f:num`] THEN
  ONCE_REWRITE_TAC[IMP_CONJ] THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[ARITH_RULE `10 <= f /\ f < 18 <=>
    f = 10 \/ f = 11 \/ f = 12 \/ f = 13 \/ f = 14 \/ f = 15 \/ f = 16 \/ f = 17`] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC STEP_EL_CONV2 THEN ASM_ARITH_TAC);;

let ALPHA_BODY_PROFILE = prove
 (`!progs nctl.
     pl_progs_ok progs /\ progs 8 = hyps_find /\ 31 < nctl
     ==> pl_cw_range nctl pl_plan_expect_alpha /\
         tab_rd_plan_ok hol_layout progs nctl pl_plan_expect_alpha /\
         (!st. MEM st pl_plan_expect_alpha ==> 24 <= val(EL 17 st)) /\
         (!st r. MEM st pl_plan_expect_alpha /\ tisa_rw (tisa_decls (progs(val(EL 0 st)))) r
                 ==> val(EL (1 + r) st) = 42)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[ALPHA_BODY_FIELDS] THEN
  REWRITE_TAC[tab_rd_plan_ok] THEN
  MP_TAC(SPECL [`progs:num->tisa_prog`;`nctl:num`] ALPHA_BODY_FOOTPRINT) THEN
  REWRITE_TAC[MEM] THEN
  ASM_MESON_TAC[TAB_SLOTS_STK;ARITH_RULE `~(42 = 54)`]);;

let NAT_STEP_ALPHA_STATIONARY = prove
 (`!s h hl c s'. nat_step s (RExpectAlpha h hl c) s' ==> s' = s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[nat_step_CASES] THEN
  REWRITE_TAC[HOLR_RECORD_DISTINCT;HOLR_RECORD_INJ;PAIR_EQ] THEN MESON_TAC[]);;

let TAB_ALPHA_BODY_DRV = prove
 (`!inp progs bw ctl nctl budget cfr i m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk c.
     pl_progs_ok progs /\ progs 8 = hyps_find /\ 31 < nctl /\
     pl_hyps_find_spec hyps_find /\
     ~(val budget < val used) /\ rd_tab_apart hol_layout bw /\
     drv_sem progs bw ctl budget cfr pl_plan_expect_alpha i m used res /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     rd_rel bw ctl nctl cfr m inp c /\
     hol_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     cw 12 = LENGTH stk /\ cw 13 = 0
     ==> ?cw'.
         tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res)))
                 (cw',(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
         rd_rel bw ctl nctl cfr (FST(SND(SND res))) inp c /\
         hol_inv (cw',(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
         val (SND(SND(SND res))) <= val budget /\ (!j. j < 24 ==> cw' j = cw j) /\
         (FST res = word 1 ==> nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol)
           (RExpectAlpha (cw 8) stk (cw 10)) (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol)) /\
         (FST res = word 0 <=> ~(?hsd cn hyps.
            nat_ops_live (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) (RExpectAlpha (cw 8) stk (cw 10)) /\
            fddbs nms tys dbs (FST(EL (cw 8) ths)) hsd /\
            fdtm nms tys ntms (cw 10) cn /\ fddb nms tys dbs (SND(EL (cw 8) ths)) (hdb cn) /\
            ALL2 (fdtm nms tys ntms) stk hyps /\ ALL (\p. htypeof p = HBool) hyps /\
            (!x. MEM x hsd <=> MEM x (MAP hdb hyps))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let ns = `(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol):nstate` and st =
    `(cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk):pstate` in
  let layout = `hol_layout:tabdesc list` in
  let host = [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`] in
  let driver = [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`] in
  let call = [`pl_plan_expect_alpha`;`i:num`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`] in
  let relation = ASSUME(mk_comb(list_mk_icomb "tab_rel"
    [`hol_tables`;layout;`inp:num list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;`m:int64->byte`],st)) in
  MP_TAC(SPECL [`progs:num->tisa_prog`;`nctl:num`] ALPHA_BODY_PROFILE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL host PL_LEAF_EXPECT_ALPHA_FINDL) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[HOL_INV] (ASSUME(mk_comb(`hol_inv`,st)))) THEN
  let canon = MATCH_MP TAB_CANON_INV (ASSUME(mk_comb(`pl_inv`,st))) in
  let old = REWRITE_RULE[hol_layout] relation in
  let projection = MATCH_MP TAB_REL_APPEND_LEFT old in
  let equiv = MP (SPECL ([`inp:num list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;`m:int64->byte`;
    `cw:num->num`] @ pl_ns_vars @ [`stk:num list`]) PLAN_REL_TAB) canon in
  ASSUME_TAC(EQ_MP (SYM equiv) projection) THEN
  ASSUME_TAC(MATCH_MP (ARITH_RULE `31 < n ==> 24 <= n`) (ASSUME `31 < nctl`)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[tab_rel] relation) THEN
  MP_TAC(ISPECL ([`hol_tables`;layout;`inp:num list`] @ host @ call @ [`cw:num->num`;ns;`stk:num list`])
    TAB_WORK_PLAN_FRAME) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MP_TAC(MATCH_MP (SPECL [layout;`d:tabdesc`] TAB_STK_NOT_DESC)
      (CONJ (CONJUNCT1(REWRITE_RULE[tab_wf] HOL_LAYOUT_WF)) (ASSUME `MEM d hol_layout`))) THEN
    REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `cw':num->num` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPECL ([layout] @ host @ call @ [`inp:num list`;`c:num`]) TAB_PLAN_KEEPS_RD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  let driver_run = ASSUME `drv_sem progs bw ctl budget cfr pl_plan_expect_alpha i m used res` in
  let profile = REWRITE_RULE[tab_rd_plan_ok]
    (ASSUME `tab_rd_plan_ok hol_layout progs nctl pl_plan_expect_alpha`) in
  let st = `st:int64 list` and present = `MEM (st:int64 list) pl_plan_expect_alpha` in
  let wf = GEN st (DISCH present (CONJUNCT1(MP(SPEC st profile)(ASSUME present)))) in
  let within = REWRITE_RULE[NOT_LT] (ASSUME `~(val(budget:int64) < val(used:int64))`) in
  let fuel = MP (SPECL (driver @ call) DRV_SEM_WITHIN)
    (end_itlist CONJ [driver_run;wf;within]) in
  ASSUME_TAC fuel THEN
  MP_TAC(MATCH_MP DRV_SEM_AT0 driver_run) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int64#num#(int64->byte)#int64` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL (host @ [`m:int64->byte`;`used:int64`;`r:int64#num#(int64->byte)#int64`;`cw:num->num`]
    @ pl_ns_vars @ [`stk:num list`;`(cw:num->num) 8`;`(cw:num->num) 10`;`stk:num list`])
    PL_EXPECT_ALPHA_REL) THEN
  ASM_REWRITE_TAC[LIST_EL_SEQ;ADD_CLAUSES;LE_REFL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fired") ASSUME_TAC) THEN
  EXISTS_TAC `cw':num->num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[HOL_INV] THEN ASM_SIMP_TAC[ARITH_RULE `7 < 24 /\ 22 < 24`] THEN
    MATCH_MP_TAC PL_INV_CW THEN EXISTS_TAC `cw:num->num` THEN
    ASM_SIMP_TAC[ARITH_RULE `n <= 6 ==> n < 24`];
    DISCH_THEN(fun fired -> USE_THEN "fired" (MP_TAC o C MP fired)) THEN
    DISCH_THEN(X_CHOOSE_THEN `s':pstate` (fun facts ->
      let step = CONJUNCT1(CONJUNCT1 facts) in
      ACCEPT_TAC(REWRITE_RULE[MATCH_MP NAT_STEP_ALPHA_STATIONARY step] step)))]);;

(* The input operand stack is private; the invariant refers to the
   bootstrap controls, the policy, the input digest, and the tables. *)
let ALPHA_INV_STABLE = prove
 (`!cw cw' ctx nms tys ntms dbs ths nmap ymap drops pol stk xs.
     hol_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     (!j. j <= 7 \/ j = 22 ==> cw' j = cw j)
     ==> hol_inv (cw',(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),xs)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o REWRITE_RULE[HOL_INV;pl_inv]) (LABEL_TAC "control")) THEN
  USE_THEN "control" (fun keep ->
    ASSUME_TAC(MP (SPEC `7` keep) (ARITH_RULE `7 <= 7 \/ 7 = 22`)) THEN
    ASSUME_TAC(MP (SPEC `22` keep) (ARITH_RULE `22 <= 7 \/ 22 = 22`))) THEN
  SUBGOAL_THEN `!n. n <= 6 ==> cw' n = n` ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_THEN(fun small ->
     USE_THEN "control" (fun control ->
       let within = MATCH_MP (ARITH_RULE `n <= 6 ==> n <= 7 \/ n = 22`) small in
       let keep = MP (SPEC `n:num` control) within in
       let initial = MP (SPEC `n:num` (ASSUME `!n. n <= 6 ==> cw n = n`)) small in
       ACCEPT_TAC(TRANS keep initial)));
    ASM_REWRITE_TAC[HOL_INV;pl_inv]]);;

(* The count is incremented only after the complete comparison. At any
   exit the reader and all logical tables remain represented. *)
let HANDLER_EXPECT_ALPHA_TAB = prove
 (`!inp progs bw ctl nctl budget cfr m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk c.
     pl_progs_ok progs /\ rd_progs_ok progs /\ progs 8 = hyps_find /\ progs 27 = ids_next /\ 31 < nctl /\
     pl_hyps_find_spec hyps_find /\
     ~(val budget < val used) /\ rd_tab_apart hol_layout bw /\
     drv_sem progs bw ctl budget cfr pl_handler_expect_alpha 0 m used res /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     hol_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\ rd_rel bw ctl nctl cfr m inp c
     ==> ?cw' xs c'.
         tab_rel hol_tables hol_layout inp bw ctl nctl cfr (FST(SND(SND res)))
            (cw',(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),xs) /\
         rd_rel bw ctl nctl cfr (FST(SND(SND res))) inp c' /\
         val(SND(SND(SND res))) <= val budget /\
         (FST res = word 1 ==> cw 20 = 1 /\ ?h conclusion rest.
           rd_from inp c = APPEND (APPEND (leb_enc h) (APPEND (holr_ids xs) (leb_enc conclusion))) rest /\
           c' = c + LENGTH(APPEND (leb_enc h) (APPEND (holr_ids xs) (leb_enc conclusion))) /\
           nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol)
              (RExpectAlpha h xs conclusion) (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) /\
           hol_inv (cw',(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),xs) /\
           cw' 17 = cw 17 + 1 /\ (!j. 18 <= j /\ j < 24 ==> cw' j = cw j))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let expect = `(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol):nstate` in
  let driver = [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`] in
  let host = [`inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`; `nctl:num`;
    `budget:int64`;`cfr:int64`] in
  let res = `res:int64#num#(int64->byte)#int64` and prefix = `p:int64#num#(int64->byte)#int64`
  and body = `q:int64#num#(int64->byte)#int64` in
  let mem p = subst [p,res] `FST(SND(SND(res:int64#num#(int64->byte)#int64)))`
  and fuel p = subst [p,res] `SND(SND(SND(res:int64#num#(int64->byte)#int64)))`
  and fired p = subst [p,res] `FST(res:int64#num#(int64->byte)#int64) = word 1` in
  ASSUME_TAC(el 3 (CONJUNCTS(REWRITE_RULE[pl_progs_ok] (ASSUME `pl_progs_ok progs`)))) THEN
  ASSUME_TAC(last(CONJUNCTS(REWRITE_RULE[rd_progs_ok] (ASSUME `rd_progs_ok progs`)))) THEN
  SUBGOAL_THEN `24 < nctl /\ 17 < nctl` (CONJUNCTS_THEN ASSUME_TAC) THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  let len_prefix = prove(`LENGTH pl_alpha_prefix = 5`,
    REWRITE_TAC[pl_alpha_prefix;pl_tyapp_prefix;pl_prefix_op0;APPEND;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV)
  and len_body = prove(`LENGTH pl_plan_expect_alpha = 8`,
    REWRITE_TAC[pl_plan_expect_alpha;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV) in
  MP_TAC(SPECL (driver @ [`pl_alpha_prefix`;`APPEND pl_plan_expect_alpha pl_inc_cnt`;`0`;
    `m:int64->byte`;`used:int64`;res]) DRV_SEM_APPEND) THEN
  ASM_REWRITE_TAC[GSYM pl_handler_expect_alpha;len_prefix;ADD_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN prefix (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "after-prefix"))) THEN
  MP_TAC(SPECL (host @ [`0`;`m:int64->byte`;`used:int64`;prefix;`cw:num->num`;expect;
    `stk:num list`;`c:num`]) TAB_ALPHA_PREFIX_DRV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cw1:num->num` (X_CHOOSE_THEN `xs:num list` (X_CHOOSE_THEN `c1:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "decoded")))))))) THEN
  ASM_CASES_TAC(fired prefix) THENL
   [ALL_TAC;
    USE_THEN "after-prefix" (SUBST1_TAC o REWRITE_RULE[ASSUME(mk_neg(fired prefix))]) THEN
    MAP_EVERY EXISTS_TAC [`cw1:num->num`;`xs:num list`;`c1:num`] THEN ASM_REWRITE_TAC[GSYM NOT_LT]] THEN
  USE_THEN "after-prefix" (ASSUME_TAC o REWRITE_RULE[ASSUME(fired prefix);ASSUME(mk_eq(fuel prefix,`used:int64`))]) THEN
  USE_THEN "decoded" (fun th ->
    let pass = MP th (ASSUME(fired prefix)) in
    ASSUME_TAC(CONJUNCT1 pass) THEN
    X_CHOOSE_THEN `h:num` (X_CHOOSE_THEN `conclusion:num` (X_CHOOSE_THEN `rest:num list`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) (CONJUNCT2 pass)) THEN
  SUBGOAL_THEN `cw1 8 = h /\ cw1 10 = conclusion /\ cw1 12 = LENGTH(xs:num list) /\ cw1 13 = 0 /\
                (!j. j <= 7 \/ j = 22 \/ 17 <= j /\ j < 24 ==> cw1 j = cw j)`
    (fun facts -> let fields = CONJUNCTS facts in
      MAP_EVERY ASSUME_TAC (butlast fields) THEN LABEL_TAC "prefix-control" (last fields)) THENL
   [ASM_REWRITE_TAC[pl_set;ARITH_EQ] THEN X_GEN_TAC `j:num` THEN
    DISCH_THEN(fun protected ->
      REWRITE_TAC[MATCH_MP (ARITH_RULE
        `j <= 7 \/ j = 22 \/ 17 <= j /\ j < 24
           ==> ~(j = 10) /\ ~(j = 13) /\ ~(j = 12) /\ ~(j = 8) /\ ~(j = 24)`) protected]);
    ALL_TAC] THEN
  SUBGOAL_THEN `hol_inv (cw1,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),xs)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALPHA_INV_STABLE THEN MAP_EVERY EXISTS_TAC [`cw:num->num`;`stk:num list`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_THEN(fun protected ->
      let admitted = MATCH_MP (ARITH_RULE
        `j <= 7 \/ j = 22 ==> j <= 7 \/ j = 22 \/ 17 <= j /\ j < 24`) protected in
      USE_THEN "prefix-control" (fun keep -> ACCEPT_TAC(MP (SPEC `j:num` keep) admitted)));
    ALL_TAC] THEN
  MP_TAC(SPECL (driver @ [`pl_plan_expect_alpha`;`pl_inc_cnt`;`5`;mem prefix;`used:int64`;res]) DRV_SEM_APPEND) THEN
  ASM_REWRITE_TAC[len_body] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(X_CHOOSE_THEN body (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "after-body"))) THEN
  MP_TAC(SPECL (host @ [`5`;mem prefix;`used:int64`;body;`cw1:num->num`] @ pl_ns_vars @ [`xs:num list`;`c1:num`])
    TAB_ALPHA_BODY_DRV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cw2:num->num` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  ASM_CASES_TAC(fired body) THENL
   [ALL_TAC;
    USE_THEN "after-body" (SUBST1_TAC o REWRITE_RULE[ASSUME(mk_neg(fired body))]) THEN
    MAP_EVERY EXISTS_TAC [`cw2:num->num`;`xs:num list`;`c1:num`] THEN ASM_REWRITE_TAC[]] THEN
  USE_THEN "after-body" (ASSUME_TAC o REWRITE_RULE[ASSUME(fired body)]) THEN
  FIRST_ASSUM(ASSUME_TAC o C MP (ASSUME(fired body)) o
    check (fun th -> is_imp(concl th) && lhand(concl th) = fired body)) THEN
  MP_TAC(SPECL (host @ [`13`;mem body;fuel body;res;`cw2:num->num`;expect;`xs:num list`;`c1:num`])
    TAB_INC_COUNT_DRV) THEN ASM_REWRITE_TAC[NOT_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `cw3:num->num` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `hol_inv (cw3,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),xs)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALPHA_INV_STABLE THEN MAP_EVERY EXISTS_TAC [`cw2:num->num`;`xs:num list`] THEN
    ASM_SIMP_TAC[ARITH_RULE `j <= 7 \/ j = 22 ==> ~(j = 17)`];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`cw3:num->num`;`xs:num list`;`c1:num`] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`h:num`;`conclusion:num`;`rest:num list`] THEN
  FIRST_ASSUM(MP_TAC o check (is_cond o concl)) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[WORD_SMALL_NE] THEN
  ASM_SIMP_TAC[pl_set;ARITH_EQ;ARITH_RULE `17 < 24`;
    ARITH_RULE `18 <= j /\ j < 24
      ==> ~(j = 17) /\ (j <= 7 \/ j = 22 \/ 17 <= j /\ j < 24) /\
          ~(j = 10) /\ ~(j = 13) /\ ~(j = 12) /\ ~(j = 8) /\ ~(j = 24)`]);;

let ALPHA_RECORD_RUN_TAC =
  let head = [`inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;
    `nctl:num`;`budget:int64`;`cfr:int64`; `m:int64->byte`;`used:int64`;
    `res:int64#num#(int64->byte)#int64`;`cw:num->num`] in
  MAP_EVERY X_GEN_TAC [`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`;`cw:num->num`] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC (pl_ns_vars @ [`stk:num list`;`inp:num list`;`c:num`]) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL (head @ pl_ns_vars @ [`stk:num list`;`c:num`]) HANDLER_EXPECT_ALPHA_TAB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cw':num->num` (X_CHOOSE_THEN `xs:num list` (X_CHOOSE_THEN `c':num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "record-success")))))));;

let KC_EXPECT_ALPHA_TAB = prove
 (`!progs bw ctl nctl budget cfr. pl_progs_ok progs /\ rd_progs_ok progs /\
     progs 8 = hyps_find /\ progs 27 = ids_next /\ 31 < nctl /\ rd_tab_apart hol_layout bw /\
     pl_hyps_find_spec hyps_find
     ==> tab_kind_contract hol_tables hol_layout hol_inv nat_step holr_rec_enc
         progs bw ctl nctl budget cfr pl_handler_expect_alpha 53`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[tab_kind_contract] THEN ALPHA_RECORD_RUN_TAC THEN
  DISCH_THEN(fun fired -> USE_THEN "record-success" (MP_TAC o C MP fired)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `h:num`
    (X_CHOOSE_THEN `conclusion:num` (X_CHOOSE_THEN `rest:num list`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
  SUBST_ALL_TAC(ASSUME `c' = c + LENGTH(APPEND (leb_enc h) (APPEND (holr_ids xs) (leb_enc conclusion)))`) THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC
   [`RExpectAlpha h xs conclusion`;`rest:num list`;
    `(cw',(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),xs):pstate`] THEN
  ASM_REWRITE_TAC[holr_rec_enc;TL;FST;SND]);;

let KE_EXPECT_ALPHA_TAB = prove
 (`!progs bw ctl nctl budget cfr. pl_progs_ok progs /\ rd_progs_ok progs /\
     progs 8 = hyps_find /\ progs 27 = ids_next /\ 31 < nctl /\ rd_tab_apart hol_layout bw /\
     pl_hyps_find_spec hyps_find
     ==> tab_kind_every hol_layout progs bw ctl nctl budget cfr pl_handler_expect_alpha 53`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[tab_kind_every] THEN ALPHA_RECORD_RUN_TAC THEN
  EXISTS_TAC `(cw',(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),xs):pstate` THEN
  ASM_REWRITE_TAC[FST;SND;PL_GROWS_REFL]);;

let EXPECT_ALPHA_HANDLER_OVER_BUDGET = prove
 (`!progs bw ctl budget cfr m used res.
     val budget < val used /\ drv_sem progs bw ctl budget cfr pl_handler_expect_alpha 0 m used res
     ==> res = (word 3,0,m,used)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[pl_handler_expect_alpha;pl_alpha_prefix;pl_tyapp_prefix;pl_prefix_op0;APPEND;drv_sem]);;

(* The descriptor write and stack footprint are separate from the buffers
   observed by the checker. Recover the handler's result in actual memory. *)
let EXPECT_ALPHA_RETURN_READBACK = prove
 (`!inp progs bw ctl nctl budget cfr m used res cw ctx nms tys ntms dbs ths nmap ymap drops pol stk c d plan m'.
     pl_progs_ok progs /\ rd_progs_ok progs /\ progs 8 = hyps_find /\ progs 27 = ids_next /\ 31 < nctl /\
     pl_hyps_find_spec hyps_find /\ (!j. tisa_leaf_wf (progs j)) /\
     ~(val budget < val used) /\ rd_tab_apart hol_layout bw /\
     val(d:int64) + 64 <= 2 EXP 64 /\
     (!a. tab_reader_addresses hol_layout bw ctl nctl a ==> ~drv_stack cfr a /\ ~drv_in a d 64) /\
     (!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a) /\
     drv_sem progs bw ctl budget cfr pl_handler_expect_alpha 0 m used res /\
     tab_rel hol_tables hol_layout inp bw ctl nctl cfr m (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\
     hol_inv (cw,(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),stk) /\ rd_rel bw ctl nctl cfr m inp c
     ==> (?cw' xs c'.
         tab_rel hol_tables hol_layout inp bw ctl nctl cfr m'
            (cw',(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),xs) /\
         rd_rel bw ctl nctl cfr m' inp c' /\
         (FST res = word 1 ==> cw 20 = 1 /\ ?h conclusion rest.
           rd_from inp c = APPEND (APPEND (leb_enc h) (APPEND (holr_ids xs) (leb_enc conclusion))) rest /\
           c' = c + LENGTH(APPEND (leb_enc h) (APPEND (holr_ids xs) (leb_enc conclusion))) /\
           nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol)
              (RExpectAlpha h xs conclusion) (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) /\
           hol_inv (cw',(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),xs) /\
           cw' 17 = cw 17 + 1 /\ (!j. 18 <= j /\ j < 24 ==> cw' j = cw j))) /\
         val used <= val(SND(SND(SND res))) /\ val(SND(SND(SND res))) <= val budget`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let result = `res:int64#num#(int64->byte)#int64` in
  let args = [`inp:num list`;`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;
      `cfr:int64`;`m:int64->byte`;`used:int64`;result;`cw:num->num`] in
  MP_TAC(SPECL (args @ pl_ns_vars @ [`stk:num list`;`c:num`]) HANDLER_EXPECT_ALPHA_TAB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cw':num->num` (X_CHOOSE_THEN `xs:num list` (X_CHOOSE_THEN `c':num`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
  let next = `(cw',(ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol),xs):pstate` in
  MP_TAC(ISPECL [`hol_tables`;`hol_layout:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`cfr:int64`;
      `tab_reader_addresses hol_layout bw ctl nctl`;`d:int64`;`plan:int64`;result;
      `m':int64->byte`;`inp:num list`;next;`c':num`] TAB_DRIVER_READBACK) THEN
  ASM_REWRITE_TAC[TAB_REL_READS_ADDRESSES] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`cw':num->num`;`xs:num list`;`c':num`] THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
      `pl_handler_expect_alpha`;`0`;`m:int64->byte`;`used:int64`;result] DRV_SEM_FUEL) THEN
    ASM_SIMP_TAC[]]);;

let EXPECT_ALPHA_HANDLER_X86_GENERAL =
  DECLARATION_HANDLER_X86_GENERAL pl_handler_expect_alpha EXPECT_ALPHA_RETURN_READBACK;;
