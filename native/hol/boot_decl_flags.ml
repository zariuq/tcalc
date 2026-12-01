(* Bootstrap stores the initial type and constant flags beside the name rows.
   Each write borrows the name table's published count. *)
needs "native/hol/tables_put_domain.ml";;
needs "native/hol/kernel_tables_load.ml";;
needs "native/hol/put_word_frame.ml";;
needs "native/hol/decl_flags.ml";;

(* The flag span has its own base and capacity. Its live prefix uses the
   existing name header, so the geometry adds just one physical region. *)
let hol_flag_layout = new_definition
 `hol_flag_layout = CONS (RowTab 36 50 2) hol_layout`;;

let HOL_FLAG_LAYOUT_SLOTS = prove
 (`(!j. MEM j (tab_slots hol_flag_layout) <=> j = 36 \/ MEM j (tab_slots hol_layout)) /\
   MEM 36 (tab_slots hol_flag_layout) /\ MEM 50 (tab_slots hol_flag_layout)`,
  let header = prove(`MEM 50 (tab_slots hol_layout)`,
    REWRITE_TAC[hol_layout;hol_layout_old;tab_slots;ITLIST;tab_dslots;APPEND;MEM] THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[APPEND;MEM] THEN
    CONV_TAC NUM_REDUCE_CONV) in
  REWRITE_TAC[hol_flag_layout;TAB_SLOTS_CLAUSES;tab_dslots;APPEND;MEM;ARITH_EQ] THEN
  MESON_TAC[header]);;

let HOL_FLAG_LAYOUT_BASE = prove
 (`!bw ctl nctl cfr. tab_layout hol_flag_layout bw ctl nctl cfr
                      ==> tab_layout hol_layout bw ctl nctl cfr`,
  REWRITE_TAC[tab_layout;CONJUNCT1 HOL_FLAG_LAYOUT_SLOTS] THEN MESON_TAC[]);;

let hol_flag_storage = new_definition
 `hol_flag_storage (bw:num->int64) m ctx nms tys <=>
    8 <= val(bw 51) /\ pl_mw m (bw 50) 0 = LENGTH nms /\
    16 * LENGTH nms <= val(bw 37) /\
    hol_decl_flags ctx nms tys (pl_mw m (bw 36)) /\
    (!i. 2 * LENGTH nms <= i /\ 8 * i + 8 <= val(bw 37) ==> pl_mw m (bw 36) i = 0)`;;

let HOL_FLAG_STORAGE_ROWTAB = prove
 (`!bw m ctx nms tys.
     hol_flag_storage bw m ctx nms tys
     ==> pl_rtab bw 36 50 2 m (\i w. pl_mw m (bw 36) (2 * i + w)) (LENGTH nms)`,
  REWRITE_TAC[hol_flag_storage;pl_rtab] THEN BETA_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HOL_FLAG_STORAGE_EXTEND_TYPES = prove
 (`!bw ctl nctl cfr m m' ctx nms tys extra.
     tab_layout hol_flag_layout bw ctl nctl cfr /\ hol_flag_storage bw m ctx nms tys /\
     (!a. drv_in a (bw 36) (val(bw 37)) ==> m' a = m a) /\
     (!a. drv_in a (bw 50) (val(bw 51)) ==> m' a = m a)
     ==> hol_flag_storage bw m' ctx nms (APPEND tys extra)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[hol_flag_storage]
    (ASSUME `hol_flag_storage bw m ctx nms tys`)) THEN
  let layout = ASSUME `tab_layout hol_flag_layout bw ctl nctl cfr` in
  let region j = MATCH_MP TAB_LAYOUT_SLOT (CONJ layout j) in
  let flags = region (CONJUNCT1(CONJUNCT2 HOL_FLAG_LAYOUT_SLOTS)) in
  let header = region (CONJUNCT2(CONJUNCT2 HOL_FLAG_LAYOUT_SLOTS)) in
  STRIP_ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV flags) THEN
  STRIP_ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV header) THEN
  SUBGOAL_THEN `pl_mw m' (bw 50) 0 = pl_mw m (bw 50) 0` ASSUME_TAC THENL
   [MATCH_MP_TAC PL_MW_REGION THEN EXISTS_TAC `val(bw 51:int64)` THEN
    ASM_REWRITE_TAC[ARITH_RULE `8 * 0 + 8 = 8`] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. 8 * i + 8 <= val(bw 37) ==> pl_mw m' (bw 36) i = pl_mw m (bw 36) i` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC PL_MW_REGION THEN EXISTS_TAC `val(bw 37:int64)` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[hol_flag_storage] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOL_DECL_FLAGS_EXTEND_TYPES THEN EXISTS_TAC `pl_mw m (bw 36)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ASM_MESON_TAC[]]);;

let HOL_FLAG_STORAGE_BOOT = prove
 (`!bw m.
     8 <= val(bw 51) /\ pl_mw m (bw 50) 0 = 4 /\ 64 <= val(bw 37) /\
     (!i. i < 8 ==> pl_mw m (bw 36) i = EL i hol_boot_flag_words) /\
     (!i. 8 <= i /\ 8 * i + 8 <= val(bw 37) ==> pl_mw m (bw 36) i = 0)
     ==> hol_flag_storage bw m hinit_ctxt nat_boot_nms nat_boot_tys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC HOL_DECL_FLAGS_BOOT THEN REWRITE_TAC[hol_flag_storage;hol_decl_flags;nat_boot_nms;LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `i < 4 ==> 2 * i < 8 /\ 2 * i + 1 < 8`]);;

(* The full word effect of a put_word call, including words beyond the
   published count. The two bindings may belong to different tables. *)
let TAB_PUT_WORD_CALL = prove
 (`!L bw ctl nctl budget cfr st m used cw t k u j c n.
     tab_layout L bw ctl nctl cfr /\ MEM j (tab_slots L) /\ MEM c (tab_slots L) /\
     val(EL 1 st) = j /\ val(EL 2 st) = c /\
     (!f. 10 <= f /\ f < 18 ==> val(EL f st) < nctl) /\
     pl_cwords ctl nctl m cw /\ pl_mw m (bw c) 0 = n /\ 8 <= val(bw(c + 1)) /\
     drv_child bw ctl budget cfr st m used t /\
     tisa_entry_ok put_word t /\ tisa_run put_word t = TStop k u
     ==> let r = cw(val(EL 10 st)) and v = cw(val(EL 11 st)) in
         let stride = cw(val(EL 12 st)) and w = cw(val(EL 13 st)) in
         let fits = (r < n /\ w < stride /\ 8 * stride * n <= val(bw(j + 1))) in
         tisa_fword u 18 = word k /\ tisa_fword u 21 = used /\
         (if fits then k = 1 /\ val(tisa_fword u 19) = v else k = 2) /\
         (!i. 8 * i + 8 <= val(bw(j + 1))
              ==> pl_mw (drv_after ctl st u) (bw j) i =
                  if fits /\ i = stride * r + w then v else pl_mw m (bw j) i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC(MP (SPEC `17` (ASSUME `!f. 10 <= f /\ f < 18 ==> val(EL f (st:int64 list)) < nctl`))
                (ARITH_RULE `10 <= 17 /\ 17 < 18`)) THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;`st:int64 list`;
    `m:int64->byte`;`used:int64`;`t:tisa_state`;`cw:num->num`] PL_CHILD_ARGS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) && tab_has_const "tregs" (concl th) then
    ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV (MP (SPEC `1` th) (ARITH_RULE `1 <= 1 /\ 1 <= 5`))) THEN
    ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV (MP (SPEC `2` th) (ARITH_RULE `1 <= 2 /\ 2 <= 5`)))
    else failwith "put_word scalar arguments") THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`st:int64 list`;
    `m:int64->byte`;`used:int64`;`t:tisa_state`;`0`;`j:num`] PL_CHILD_REGION) THEN
  REWRITE_TAC[ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;
    `cfr:int64`;`st:int64 list`;`m:int64->byte`;`used:int64`;`t:tisa_state`;`1`;`c:num`;`0`] TAB_CHILD_W) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. 8 * i + 8 <= val(bw(j + 1))
       ==> pl_mw (drv_after ctl st u) (bw j) i = val(pl_w u 0 i) /\
           val(pl_w t 0 i) = pl_mw m (bw j) i` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`L:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;
       `st:int64 list`;`m:int64->byte`;`used:int64`;`t:tisa_state`;`put_word`;`k:num`;`u:tisa_state`;
       `0`;`j:num`;`i:num`] TAB_AFTER_WORD) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[PUT_WORD_LEAF_WF];
      MP_TAC(SPECL [`L:tabdesc list`;`bw:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;`cfr:int64`;
       `st:int64 list`;`m:int64->byte`;`used:int64`;`t:tisa_state`;`0`;`j:num`;`i:num`] TAB_CHILD_W) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  MP_TAC(SPECL [`t:tisa_state`;`k:num`;`u:tisa_state`] PUT_WORD_FRAME_RUN) THEN
  ASM_REWRITE_TAC[put_word_frame_post;GSYM pl_w] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  let target = `i = cw(val(EL 12 (st:int64 list))) * cw(val(EL 10 st)) + cw(val(EL 13 st))` in
  ASM_CASES_TAC target THENL [SUBST_ALL_TAC(ASSUME target);ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* The type flags for bool and fun and the constant flag for equality. *)
pl_begin();;
let _ = let write i v w = pl_emit 9 [36;50] i v [2;w] in
        let _ = write 0 1 0 in
        let fun_flag = pl_emit pl_PACK [] 2 1 [] in
        let _ = write 1 fun_flag 0 in
        let equal_type = pl_emit pl_PACK [] 1 0 [] in
        let equal_flag = pl_emit pl_PACK [] equal_type 1 [] in
        write 2 equal_flag 1;;

let pl_plan_boot_flags = new_definition
 (mk_eq(`pl_plan_boot_flags:(int64 list)list`, pl_plan()));;

let BOOT_FLAGS_CONTROL_RANGE = prove
 (`LENGTH pl_plan_boot_flags = 6 /\
   (!st. MEM st pl_plan_boot_flags ==> 24 <= val(EL 17 st) /\ val(EL 17 st) < 30)`,
  REWRITE_TAC[pl_plan_boot_flags;LENGTH;MEM] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN CONV_TAC STEP_EL_CONV2);;
