(* Classify the real stop of a compiled clause using its immutable plan. *)
needs "native/procedures/procedure_cursor_checkpoint_x86.ml";;
needs "native/leaves/procedure_dispatch/procedure_dispatch.ml";;
needs "native/procedures/procedure_step_compile.ml";;

let PROCEDURE_DISPATCH_COMPILED_MARKER = prove
 (`!catalog table original procedures st out.
    procedure_compile_step catalog table original procedures st = SOME out /\
    MEM ProcedureCallMarker table ==>
    (EL 0 out = word(native_operation_offset table ProcedureCallMarker) <=>
     val(EL 0 st) = procedure_catalog_call_tag catalog)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(table:native_operation list) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_MESON_TAC[PROCEDURE_COMPILE_OPCODE;PROCEDURE_CATALOG_LOWER_ADMITTED;NATIVE_OPERATION_LOWER_ADMITTED];
    ALL_TAC] THEN
  SUBGOAL_THEN `native_operation_offset table ProcedureCallMarker < 2 EXP 64` ASSUME_TAC THENL
   [ASM_MESON_TAC[NATIVE_OPERATION_OFFSET_BOUND;LT_TRANS];ALL_TAC] THEN
  MP_TAC(SPECL [`catalog:native_operation list`;`table:native_operation list`;`original:num`;
    `procedures:num`;`st:int64 list`;`out:int64 list`] PROCEDURE_COMPILE_RUNTIME_CALL_EXACT) THEN
  ASM_SIMP_TAC[GSYM VAL_EQ;TISA_VAL_WORD_EXACT]);;

let PROCEDURE_DISPATCH_FROM_DRIVER = prove
 (`!progs bw ctl budget cfr m used res d plan m' stepl pc nctl bind nbw leaves nl lpc lmc marker.
    let ns = LENGTH stepl in
    let q = FST(SND res) in
    let stop = drv_word m' (word_add d (word 56)) in
    drv_sem progs bw ctl budget cfr stepl 0 m used res /\
    drv_layout pc cfr d plan ns ctl nctl bind nbw leaves nl lpc lmc /\
    drv_holds m d plan ns ctl bind leaves budget used stepl bw nbw lpc nl /\
    drv_apart plan (144 * ns) d 64 /\
    (!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a) /\
    (!a. drv_static pc cfr d plan ns bind nbw leaves nl lpc lmc a /\
         ~drv_in a (word_add d (word 48)) 16 ==> m' a = m a)
    ==> procedure_dispatch_action (FST res) marker plan (word(144 * ns)) stop (drv_word m' stop) =
        if ~(val(FST res) < 5) then 3
        else if FST res = word 0 then 1
        else if FST res = word 2 /\ EL 0 (EL q stepl) = marker then 2 else 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `ns = LENGTH(stepl:(int64 list)list)` THEN
  ABBREV_TAC `q = FST(SND(res:int64#num#(int64->byte)#int64))` THEN
  ABBREV_TAC `stop = drv_word m' (word_add d (word 56))` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[drv_layout]
    (ASSUME `drv_layout pc cfr d plan ns ctl nctl bind nbw leaves nl lpc lmc`)) THEN
  REWRITE_TAC[procedure_dispatch_action] THEN
  ASM_CASES_TAC `val(FST(res:int64#num#(int64->byte)#int64)) < 5` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `FST(res:int64#num#(int64->byte)#int64) = word 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `FST(res:int64#num#(int64->byte)#int64) = word 2` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`progs:num->tisa_prog`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `stepl:(int64 list)list`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`;
    `d:int64`;`plan:int64`;`m':int64->byte`] PROCEDURE_DRIVER_STOP_DESCRIPTOR) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN STRIP_TAC THEN
  SUBGOAL_THEN `(q:num) < ns` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `val(word(144 * ns):int64) = 144 * ns` ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `stop = word_add plan (word(144 * q)):int64` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ] THEN ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `~(val(stop:int64) < val(plan:int64) \/
                val plan + val(word(144 * ns):int64) < val stop + 8)` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `drv_word m' stop = EL 0 (EL q stepl)` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `drv_word m stop` THEN CONJ_TAC THENL
     [MATCH_MP_TAC DRV_WORD_AGREE THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ABBREV_TAC `a = word_add stop (word j):int64` THEN
      SUBGOAL_THEN `drv_in a plan (144 * ns)` ASSUME_TAC THENL
       [EXPAND_TAC "a" THEN
        MP_TAC(SPECL [`stop:int64`;`plan:int64`;`144 * ns`;`144 * q`] DRV_BYTES_IN) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      FIRST_ASSUM(MATCH_MP_TAC o SPEC `a:int64` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `drv_static`)) (concl th))) THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[drv_static];ALL_TAC] THEN
      SUBGOAL_THEN `val(word_add d (word 48):int64) = val(d:int64) + 48` ASSUME_TAC THENL
       [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;ALL_TAC] THEN
      MP_TAC(REWRITE_RULE[drv_apart] (ASSUME `drv_apart plan (144 * ns) d 64`)) THEN
      MP_TAC(REWRITE_RULE[drv_in] (ASSUME `drv_in a plan (144 * ns)`)) THEN
      ASM_REWRITE_TAC[drv_in] THEN ARITH_TAC;
      let held = REWRITE_RULE[drv_holds]
        (ASSUME `drv_holds m d plan ns ctl bind leaves budget used stepl bw nbw lpc nl`) in
      let entries = find (fun th -> length(fst(strip_forall(concl th))) = 2) (CONJUNCTS held) in
      MP_TAC(SPECL [`q:num`;`0`] entries) THEN
      ASM_REWRITE_TAC[ARITH_RULE `0 < 18 /\ 144 * q + 8 * 0 = 144 * q`]];
    ASM_REWRITE_TAC[]]);;

let procedure_dispatch_step = new_definition
 `procedure_dispatch_step =
    [word 0;word 0;word 2;word 4;word 4;word 4;word 4;word 4;word 4;word 4;
     word 0;word 1;word 0;word 0;word 0;word 0;word 0;word 2]:int64 list`;;

let PROCEDURE_DISPATCH_STEP_FIELDS = prove
 (`!bw. EL 0 procedure_dispatch_step = word 0 /\
    drv_base bw procedure_dispatch_step 0 = bw 0 /\
    drv_base bw procedure_dispatch_step 1 = bw 2 /\
    drv_len bw procedure_dispatch_step 1 = bw 3 /\
    EL 10 procedure_dispatch_step = word 0 /\ EL 11 procedure_dispatch_step = word 1 /\
    EL 17 procedure_dispatch_step = word 2`,
  GEN_TAC THEN REWRITE_TAC[procedure_dispatch_step;drv_base;drv_len] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

let procedure_dispatch_ranges = new_definition
 `procedure_dispatch_ranges bw cfr <=>
    48 <= val cfr /\ val(bw 0) + 64 <= 2 EXP 64 /\ val(bw 2) + val(bw 3) <= 2 EXP 64 /\
    drv_apart (word_sub cfr (word 48)) 304 (bw 0) 64 /\
    drv_apart (word_sub cfr (word 48)) 304 (bw 2) (val(bw 3))`;;

let procedure_dispatch_read = new_definition
 `procedure_dispatch_read bw ctl m =
    let stop = drv_word m (word_add (bw 0) (word 56)) in
    procedure_dispatch_action (drv_cw ctl m (word 0)) (drv_cw ctl m (word 1))
      (bw 2) (bw 3) stop (drv_word m stop)`;;

let PROCEDURE_DISPATCH_BORROWED_WORD = prove
 (`!t m cfr base n ptr.
    48 <= val cfr /\ drv_apart (word_sub cfr (word 48)) 304 base n /\
    val base <= val ptr /\ val ptr + 8 <= val base + n /\ val base + n <= 2 EXP 64 /\
    (!a. ~drv_stack cfr a ==> tmem t a = m a)
    ==> tisa_read t ptr 8 = drv_word m ptr`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tisa_read;GSYM drv_word] THEN
  MATCH_MP_TAC DRV_WORD_AGREE THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC DRV_IN_NOT_STACK THEN
  MAP_EVERY EXISTS_TAC [`base:int64`;`n:num`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`ptr:int64`;`base:int64`;`n:num`;`val(ptr:int64) - val(base:int64)`] DRV_BYTES_IN) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;ASM_SIMP_TAC[]]);;

let PROCEDURE_DISPATCH_CHILD_DATA = prove
 (`!bw ctl budget cfr m used t.
    drv_child bw ctl budget cfr procedure_dispatch_step m used t ==>
    tisa_base t 0 = bw 0 /\ tisa_base t 1 = bw 2 /\ tisa_len t 1 = bw 3 /\
    tisa_fword t 21 = used /\ tisa_fword t 22 = drv_cw ctl m (word 0) /\
    tisa_fword t 23 = drv_cw ctl m (word 1) /\
    (!a. ~drv_stack cfr a ==> tmem t a = m a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  let child = ASSUME `drv_child bw ctl budget cfr procedure_dispatch_step m used t` in
  let regions = CONJUNCT2(MATCH_MP DRV_CHILD_REGIONS child) in
  MP_TAC(SPEC `0` regions) THEN MP_TAC(SPEC `1` regions) THEN
  REWRITE_TAC[PROCEDURE_DISPATCH_STEP_FIELDS;ARITH_RULE `0 < 9 /\ 1 < 9`] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC(REWRITE_RULE[drv_child] child) THEN
  ASM_SIMP_TAC[drv_fw;ARITH_RULE `21 < 24 /\ 22 < 24 /\ 23 < 24`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[PROCEDURE_DISPATCH_STEP_FIELDS]);;

let PROCEDURE_DISPATCH_CHILD_ACTION = prove
 (`!bw ctl budget cfr m used t.
    drv_child bw ctl budget cfr procedure_dispatch_step m used t /\ procedure_dispatch_ranges bw cfr
    ==> procedure_dispatch_action (tisa_fword t 22) (tisa_fword t 23)
      (tisa_base t 1) (tisa_len t 1) (procedure_dispatch_stop t)
      (tisa_read t (procedure_dispatch_stop t) 8) = procedure_dispatch_read bw ctl m`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o MATCH_MP PROCEDURE_DISPATCH_CHILD_DATA)
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o REWRITE_RULE[procedure_dispatch_ranges])) THEN
  REWRITE_TAC[procedure_dispatch_stop;procedure_dispatch_read;LET_DEF;LET_END_DEF;
    NATIVE_ABI_DriveDescriptor_at;ARITH_RULE `8 * 7 = 56`] THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `at = word_add (bw 0) (word 56):int64` THEN
  SUBGOAL_THEN `val(at:int64) = val(bw 0:int64) + 56` ASSUME_TAC THENL
   [EXPAND_TAC "at" THEN MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `tisa_read t at 8 = drv_word m at` SUBST1_TAC THENL
   [MATCH_MP_TAC PROCEDURE_DISPATCH_BORROWED_WORD THEN
    MAP_EVERY EXISTS_TAC [`cfr:int64`;`bw 0:int64`;`64`] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `val(drv_word m at) < val(bw 2:int64) \/
                val(bw 2:int64) + val(bw 3:int64) < val(drv_word m at) + 8` THENL
   [ASM_REWRITE_TAC[procedure_dispatch_action];ALL_TAC] THEN
  SUBGOAL_THEN `tisa_read t (drv_word m at) 8 = drv_word m (drv_word m at)` SUBST1_TAC THENL
   [MATCH_MP_TAC PROCEDURE_DISPATCH_BORROWED_WORD THEN
    MAP_EVERY EXISTS_TAC [`cfr:int64`;`bw 2:int64`;`val(bw 3:int64)`] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REFL_TAC]);;

let PROCEDURE_DISPATCH_PLAN_RUN = prove
 (`!bw ctl budget cfr i m used res.
    drv_sem (\j. procedure_dispatch) bw ctl budget cfr [procedure_dispatch_step] i m used res /\
    procedure_dispatch_ranges bw cfr
    ==> if val budget < val used then res = (word 3,i,m,used)
        else FST res = word 1 /\ FST(SND res) = i + 1 /\ SND(SND(SND res)) = used /\
            drv_cw ctl (FST(SND(SND res))) (word 2) = word(procedure_dispatch_read bw ctl m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[drv_sem] THEN BETA_TAC THEN
  ASM_CASES_TAC `val(budget:int64) < val(used:int64)` THENL
   [ASM_REWRITE_TAC[] THEN MESON_TAC[];ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `t:tisa_state` (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "end")))))))
    ASSUME_TAC) THEN
  FIRST_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o MATCH_MP PROCEDURE_DISPATCH_CHILD_DATA) THEN
  MP_TAC(SPECL [`t:tisa_state`;`k:num`;`u:tisa_state`] PROCEDURE_DISPATCH_RUN) THEN
  ASM_REWRITE_TAC[procedure_dispatch_post] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `m:int64->byte`;`used:int64`;`t:tisa_state`] PROCEDURE_DISPATCH_CHILD_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "end" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[FST;SND;drv_after;drv_cw;PROCEDURE_DISPATCH_STEP_FIELDS;DRV_WORD_WRITE_SAME]);;

let PROCEDURE_DISPATCH_PLAN_RETURN = prove
 (`!bw ctl budget cfr m used res d plan m'.
    drv_sem (\j. procedure_dispatch) bw ctl budget cfr [procedure_dispatch_step] 0 m used res /\
    procedure_dispatch_ranges bw cfr /\ val ctl + 24 <= 2 EXP 64 /\ val d + 64 <= 2 EXP 64 /\
    drv_apart (word_sub cfr (word 48)) 304 ctl 24 /\ drv_apart ctl 24 d 64 /\
    (!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a)
    ==> if val budget < val used then res = (word 3,0,m,used)
        else FST res = word 1 /\ FST(SND res) = 1 /\ SND(SND(SND res)) = used /\
            drv_cw ctl m' (word 2) = word(procedure_dispatch_read bw ctl m)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`0`;
    `m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`] PROCEDURE_DISPATCH_PLAN_RUN) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_CASES_TAC `val(budget:int64) < val(used:int64)` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `drv_cw ctl (FST(SND(SND(res:int64#num#(int64->byte)#int64)))) (word 2)` THEN
  CONJ_TAC THENL [ALL_TAC;FIRST_ASSUM ACCEPT_TAC] THEN
  REWRITE_TAC[drv_cw] THEN CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `48 <= val(cfr:int64)` ASSUME_TAC THENL
   [ASM_MESON_TAC[procedure_dispatch_ranges];ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add ctl (word 16):int64) = val ctl + 16` ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MATCH_MP_TAC DRV_WORD_AGREE THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ABBREV_TAC `a = word_add (word_add ctl(word 16)) (word j):int64` THEN
  SUBGOAL_THEN `drv_in a ctl 24` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN MP_TAC(SPECL [`word_add ctl (word 16):int64`;`ctl:int64`;`24`;`16`] DRV_BYTES_IN) THEN
    ASM_REWRITE_TAC[ARITH_RULE `16 + 8 <= 24`] THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~drv_stack cfr a /\ ~drv_in a d 64` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DRV_IN_NOT_STACK THEN MAP_EVERY EXISTS_TAC [`ctl:int64`;`24`] THEN ASM_REWRITE_TAC[];
      MP_TAC(REWRITE_RULE[drv_apart] (ASSUME `drv_apart ctl 24 d 64`)) THEN
      MP_TAC(REWRITE_RULE[drv_in] (ASSUME `drv_in a ctl 24`)) THEN REWRITE_TAC[drv_in] THEN ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `drv_final d plan res a` THEN ASM_SIMP_TAC[ZINIT_FINAL_BYTE]);;
