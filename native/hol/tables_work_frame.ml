(* Table updates that may use the private work span. *)
needs "native/hol/kernel_table_repr_load.ml";;

let TAB_REL_UPDATE_WORK = prove
 (`!tb L inp bw ctl nctl cfr m m' cw (s:S) s' stk p v d0 j c.
     tab_rel tb L inp bw ctl nctl cfr m (cw,s,stk) /\ tab_wf L /\ MEM d0 L /\ tab_table d0 j c /\
     p < nctl /\ 6 < p /\
     (!a. ~drv_stack cfr a /\ ~drv_in a (word_add ctl (word(8 * p))) 8 /\
          ~drv_in a (bw 42) (val(bw 43)) /\
          (!j'. MEM j' (tab_dslots d0) ==> ~drv_in a (bw j') (val(bw(j' + 1))))
          ==> m' a = m a) /\
     drv_word m' (word_add ctl (word(8 * p))) = v /\
     tab_frame tb j c s s' /\ tab_mem tb inp bw m' s' d0 /\
     (!jm wd. MEM (MarkTab jm j c wd) L ==> tab_mem tb inp bw m' s' (MarkTab jm j c wd))
     ==> tab_rel tb L inp bw ctl nctl cfr m' (pl_set cw p (val v),s',stk)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tab_rel] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tab_layout]) THEN
  SUBGOAL_THEN `!j'. MEM j' (tab_dslots d0) ==> MEM j' (tab_slots L)` ASSUME_TAC THENL
   [ASM_MESON_TAC[TAB_SLOTS_DESC]; ALL_TAC] THEN
  (* agreement on the described slots that are not d0's *)
  SUBGOAL_THEN `!j' a. MEM j' (tab_slots L) /\ ~(j' = 42) /\ ~MEM j' (tab_dslots d0) /\ drv_in a (bw j') (val(bw(j' + 1)))
                       ==> m' a = (m:int64->byte) a` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `drv_stack`)) (concl th) && can (find_term ((=) `m':int64->byte`)) (concl th))) THEN
    MP_TAC(SPECL [`L:tabdesc list`; `bw:num->int64`; `ctl:int64`; `nctl:num`; `cfr:int64`; `j':num`;
                  `p:num`; `a:int64`] TAB_SLOT_ADDR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DRV_APART_IN THEN
      MAP_EVERY EXISTS_TAC [`bw(j':num):int64`;`val(bw(j' + 1):int64)`] THEN
      ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`j':num`;`42`] o check (fun th ->
        length(fst(strip_forall(concl th))) = 2 && tab_has_const "drv_apart" (concl th))) THEN
      REWRITE_TAC[ARITH_RULE `42 + 1 = 43`] THEN
      ASM_SIMP_TAC[TAB_SLOTS_STK];ALL_TAC] THEN
    X_GEN_TAC `j'':num` THEN DISCH_TAC THEN
    MATCH_MP_TAC DRV_APART_IN THEN
    MAP_EVERY EXISTS_TAC [`bw(j':num):int64`; `val(bw(j' + 1):int64)`] THEN ASM_REWRITE_TAC[] THEN
    DISJ1_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      let vs,_ = strip_forall(concl th) in length vs = 2 && can (find_term ((=) `drv_apart`)) (concl th))) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[pl_set] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC PL_CWORDS_SET THEN EXISTS_TAC `m:int64->byte` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `drv_stack`)) (concl th) && can (find_term ((=) `m':int64->byte`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TAB_CTL_ADDR THEN
      MAP_EVERY EXISTS_TAC [`L:tabdesc list`; `bw:num->int64`; `ctl:int64`; `nctl:num`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC DRV_APART_IN THEN
      MAP_EVERY EXISTS_TAC [`ctl:int64`;`8 * nctl`] THEN ASM_REWRITE_TAC[] THEN
      DISJ2_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `42` o check (fun th ->
        length(fst(strip_forall(concl th))) = 1 && tab_has_const "drv_apart" (concl th))) THEN
      REWRITE_TAC[ARITH_RULE `42 + 1 = 43`] THEN
      ASM_SIMP_TAC[TAB_SLOTS_STK];
      X_GEN_TAC `j'':num` THEN DISCH_TAC THEN MATCH_MP_TAC DRV_APART_IN THEN
      MAP_EVERY EXISTS_TAC [`ctl:int64`; `8 * nctl`] THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
      ASM_MESON_TAC[]];
    UNDISCH_TAC `ALL (tab_mem tb inp bw (m:int64->byte) (s:S)) L` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_TAC THEN X_GEN_TAC `d:tabdesc` THEN DISCH_TAC THEN
    ASM_CASES_TAC `d:tabdesc = d0` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `?jm wd. d = MarkTab jm j c wd` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `jm:num` (X_CHOOSE_THEN `wd:num` SUBST_ALL_TAC)) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `tab_avoid d j c` ASSUME_TAC THENL
     [MATCH_MP_TAC TAB_AVOID_WF THEN
      MAP_EVERY EXISTS_TAC [`L:tabdesc list`; `d0:tabdesc`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`d:tabdesc`; `tb:(num->S->num->num list)#(num->S->num)#(num->num)#(num->S->num->bool)#
                                  (num->num->S->num list->S->bool)#(num->num->S->num->num->num->S->bool)`;
                   `inp:num list`; `bw:num->int64`; `m':int64->byte`; `j:num`; `c:num`; `s:S`; `s':S`]
                  TAB_MEM_FRAME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC TAB_MEM_AGREE THEN EXISTS_TAC `m:int64->byte` THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `j':num` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `MEM (j':num) (tab_slots L) /\ ~(j' = 42) /\ ~MEM j' (tab_dslots d0)` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL [ASM_MESON_TAC[TAB_SLOTS_DESC];
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tab_wf]) THEN ASM_MESON_TAC[TAB_STK_NOT_DESC];ALL_TAC] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(d:tabdesc = d0)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC TAB_SLOTS_DISJOINT THEN
      MAP_EVERY EXISTS_TAC [`L:tabdesc list`; `j':num`] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tab_wf]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LT_IMP_LE THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o GSYM o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `tab_slots`)) (concl th) && can (find_term ((=) `drv_in`)) (concl th) &&
        can (find_term ((=) `m':int64->byte`)) (concl th))) THEN
      EXISTS_TAC `j':num` THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC PL_STK_AGREE THEN EXISTS_TAC `m:int64->byte` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `L:tabdesc list` TAB_SLOTS_STK) THEN STRIP_TAC THEN
    SUBGOAL_THEN `~MEM 40 (tab_dslots d0)` ASSUME_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tab_wf]) THEN ASM_MESON_TAC[TAB_STK_NOT_DESC];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LT_IMP_LE THEN
      SUBGOAL_THEN `val(bw 40:int64) + val(bw(40 + 1):int64) < 2 EXP 64` MP_TAC THENL
       [ASM_SIMP_TAC[]; CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[]];
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `tab_slots`)) (concl th) && can (find_term ((=) `drv_in`)) (concl th) &&
        can (find_term ((=) `m':int64->byte`)) (concl th))) THEN
      EXISTS_TAC `40` THEN CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[ARITH_EQ]]]);;

let TAB_KEY_AFTER = prove
 (`!L bw ctl nctl budget cfr st m used t k u j prog.
     tab_layout L bw ctl nctl cfr /\
     MEM j (tab_slots L) /\ MEM (j + 2) (tab_slots L) /\ MEM (j + 4) (tab_slots L) /\
     drv_child bw ctl budget cfr st m used t /\
     val(EL 1 st) = j /\ val(EL 2 st) = j + 2 /\ val(EL 3 st) = j + 4 /\ val(EL 17 st) < nctl /\
     tisa_leaf_wf prog /\ tisa_entry_ok prog t /\ tisa_run prog t = TStop k u
     ==> (!r. r < 3 ==> tisa_base u r = bw(j + 2 * r) /\ tisa_len u r = bw(j + 2 * r + 1)) /\
         (!r a. r < 3 /\ drv_in a (bw(j + 2 * r)) (val(bw(j + 2 * r + 1)))
                ==> tmem u a = drv_after ctl st u a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:tabdesc list`; `bw:num->int64`; `ctl:int64`; `nctl:num`; `budget:int64`; `cfr:int64`;
                `st:int64 list`; `m:int64->byte`; `used:int64`; `t:tisa_state`; `j:num`] TAB_I16_CHILD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!r. r < 3 ==> MEM (j + 2 * r) (tab_slots L)` ASSUME_TAC THENL
   [TAB_I16_SLOTS_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[tisa_base; tisa_len] THEN
    MP_TAC(SPECL [`prog:tisa_prog`; `t:tisa_state`; `k:num`; `u:tisa_state`; `2 * r`] PL_RUN_FRAME) THEN
    MP_TAC(SPECL [`prog:tisa_prog`; `t:tisa_state`; `k:num`; `u:tisa_state`; `2 * r + 1`] PL_RUN_FRAME) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM tisa_base; GSYM tisa_len] THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[drv_after] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC DRV_WRITE64_OUTSIDE THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tab_layout]) THEN
    MP_TAC(SPECL [`L:tabdesc list`; `bw:num->int64`; `ctl:int64`; `nctl:num`; `cfr:int64`; `j + 2 * r`;
                  `val(EL 17 (st:int64 list))`; `a:int64`] TAB_SLOT_ADDR) THEN
    ASM_SIMP_TAC[GSYM ADD_ASSOC] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`ctl:int64`; `8 * val(EL 17 (st:int64 list))`] TISA_VAL_OFFSET) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    UNDISCH_TAC `~drv_in (a:int64) (word_add ctl (word(8 * val(EL 17 (st:int64 list))))) 8` THEN
    ASM_REWRITE_TAC[drv_in] THEN ASM_ARITH_TAC]);;

(* Represent the rows exposed by the returned interner at their caller slots. *)
let TAB_ITAB_OF_PACKED_ROWS = prove
 (`!bw j m u.
      (!r. r < 3 ==> tisa_base u r = bw(j + 2 * r) /\ tisa_len u r = bw(j + 2 * r + 1)) /\
      (!r a. r < 3 /\ drv_in a (bw(j + 2 * r)) (val(bw(j + 2 * r + 1))) ==> tmem u a = m a) /\
      intern_ok u
      ==> pl_itab bw j m (pl_rows3 u 0 (val(intern_count u)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[pl_itab;pl_rows3;LENGTH_LIST_OF_SEQ] THEN
  EXISTS_TAC `u:tisa_state` THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[EL_LIST_OF_SEQ;intern_word;pl_w]);;

(* The actual bindings identify every writable region of the leaf. *)
let TAB_CALL_KEEPS = prove
 (`!prog writes bw ctl nctl budget cfr st m used t k u a.
      drv_child bw ctl budget cfr st m used t /\ tisa_leaf_wf prog /\
      tisa_entry_ok prog t /\ tisa_run prog t = TStop k u /\
      val ctl + 8 * nctl <= 2 EXP 64 /\ val(EL 17 st) < nctl /\
      (!r. tisa_rw (tisa_decls prog) r ==> MEM (val(EL (1 + r) st)) writes) /\
      (!j. MEM j writes ==> ~drv_in a (bw j) (val(bw(j + 1)))) /\
      ~drv_stack cfr a /\ ~drv_in a (word_add ctl (word(8 * val(EL 17 st)))) 8
      ==> drv_after ctl st u a = m a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC DRV_STEP_KEEPS THEN
  MAP_EVERY EXISTS_TAC [`prog:tisa_prog`;`bw:num->int64`;`nctl:num`;`budget:int64`;
    `cfr:int64`;`used:int64`;`t:tisa_state`;`k:num`] THEN
  ASM_REWRITE_TAC[drv_base;drv_len] THEN ASM_MESON_TAC[]);;

