(* Read a yielded call from the request buffer after the driver publishes. *)
needs "native/procedures/procedure_step_compile_driver.ml";;
needs "native/procedures/procedure_activation_memory.ml";;

let PROCEDURE_COMPILED_REQUEST_WORDS = prove
 (`!catalog table original procedures st out bw request extent ctl budget cfr m used t k u cw nctl.
    let bindings = procedure_linked_bindings bw original procedures request extent in
    procedure_compile_step catalog table original procedures st = SOME out /\
    val(EL 0 (st:int64 list)) = procedure_catalog_call_tag catalog /\
    drv_child bindings ctl budget cfr out m used t /\
    tisa_entry_ok procedure_call_marker t /\ tisa_run procedure_call_marker t = TStop k u /\
    (!j. j < 7 ==> drv_cw ctl m (EL (10 + j) st) = word(cw(val(EL (10 + j) st)))) /\
    ALL (\v. v < 2 EXP 64) (procedure_args st cw) /\
    val(EL 17 out) < nctl /\ val ctl + 8 * nctl < 2 EXP 64 /\
    drv_apart request (val extent) ctl (8 * nctl)
    ==> procedure_activation_read (drv_after ctl out u) request 8 =
         APPEND (procedure_args st cw) [val(EL 1 st)]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `bindings = procedure_linked_bindings bw original procedures request extent` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `tisa_base t 0 = request /\ tisa_len t 0 = extent` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `0` (CONJUNCT2(MATCH_MP DRV_CHILD_REGIONS
      (ASSUME `drv_child bindings ctl budget cfr out m used t`)))) THEN
    MP_TAC(SPECL [`catalog:native_operation list`;`table:native_operation list`;`original:num`;
      `procedures:num`;`st:int64 list`;`out:int64 list`;`bw:num->int64`;`request:int64`;`extent:int64`]
      PROCEDURE_COMPILE_CALL_CAPABILITY) THEN
    ASM_REWRITE_TAC[ARITH_RULE `0 < 9`] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[STACK_DRV_CHILD_BASE]
    (SPECL [`catalog:native_operation list`;`table:native_operation list`;`original:num`;
      `procedures:num`;`st:int64 list`;`out:int64 list`;`40`;`bw:num->int64`;`request:int64`;
      `extent:int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`m:int64->byte`;`used:int64`;
      `t:tisa_state`;`cw:num->num`] PROCEDURE_COMPILE_CALL_ARGUMENTS_EXACT)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. j < 8 ==> drv_word (drv_after ctl out u) (procedure_control_word request j) =
                            procedure_request_value t j` (LABEL_TAC "captured") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`ctl:int64`;`nctl:num`;`out:int64 list`;`t:tisa_state`;`k:num`;
      `u:tisa_state`;`j:num`] PROCEDURE_REQUEST_PUBLICATION_KEEPS) THEN
    ASM_REWRITE_TAC[procedure_control_word];
    ALL_TAC] THEN
  REMOVE_THEN "captured" MP_TAC THEN CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN
  REWRITE_TAC[procedure_activation_read] THEN CONV_TAC(DEPTH_CONV LIST_OF_SEQ_CONV) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
  FIRST_ASSUM(fun th -> if can (find_term ((=) `MAP (val:int64->num)`)) (concl th) && is_eq(concl th)
    then REWRITE_TAC[GSYM th;MAP;APPEND] else NO_TAC) THEN ASM_REWRITE_TAC[]);;

let PROCEDURE_COMPILED_REQUEST_RUN = prove
 (`!catalog table original procedures st out tail i bw request extent progs ctl budget cfr m used res cw nctl.
    let bindings = procedure_linked_bindings bw original procedures request extent in
    procedure_compile_step catalog table original procedures st = SOME out /\
    val(EL 0 (st:int64 list)) = procedure_catalog_call_tag catalog /\
    progs (val(EL 0 out)) = procedure_call_marker /\
    drv_sem progs bindings ctl budget cfr (CONS out tail) i m used res /\
    (!j. j < 7 ==> drv_cw ctl m (EL (10 + j) st) = word(cw(val(EL (10 + j) st)))) /\
    ALL (\v. v < 2 EXP 64) (procedure_args st cw) /\
    val(EL 17 out) < nctl /\ val ctl + 8 * nctl < 2 EXP 64 /\
    drv_apart request (val extent) ctl (8 * nctl)
    ==> if val budget < val used then res = (word 3,i,m,used)
        else FST res = word 2 /\ FST(SND res) = i /\ SND(SND(SND res)) = used /\
             procedure_activation_read (FST(SND(SND res))) request 8 =
               APPEND (procedure_args st cw) [val(EL 1 st)]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `bindings = procedure_linked_bindings bw original procedures request extent` THEN
  REWRITE_TAC[drv_sem] THEN
  ASM_CASES_TAC `val(budget:int64) < val(used:int64)` THENL
   [ASM_REWRITE_TAC[] THEN MESON_TAC[];ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_exists o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:tisa_state` (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "result"))))))) THEN
  MP_TAC(SPECL [`t:tisa_state`;`k:num`;`u:tisa_state`;`0`] PROCEDURE_CALL_MARKER_WORD) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < 8`] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`procedure_call_marker`;`t:tisa_state`;`k:num`;`u:tisa_state`] TISA_RUN_STATUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t:tisa_state`;`k:num`;`u:tisa_state`] PROCEDURE_CALL_MARKER_RECEIPT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `tisa_fword t 21 = used` ASSUME_TAC THENL
   [MP_TAC(SPEC `21` (CONJUNCT1(CONJUNCT2(REWRITE_RULE[drv_child]
      (ASSUME `drv_child bindings ctl budget cfr out m used t`))))) THEN
    REWRITE_TAC[drv_fw;ARITH_RULE `21 < 24 /\ ~(21 < 18) /\ ~(21 < 20) /\ ~(21 = 20)`];
    ALL_TAC] THEN
  REMOVE_THEN "result" MP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[FST;SND] THEN
  MP_TAC(SPECL [`catalog:native_operation list`;`table:native_operation list`;`original:num`;
    `procedures:num`;`st:int64 list`;`out:int64 list`;`bw:num->int64`;`request:int64`;
    `extent:int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`m:int64->byte`;`used:int64`;
    `t:tisa_state`;`k:num`;`u:tisa_state`;`cw:num->num`;`nctl:num`] PROCEDURE_COMPILED_REQUEST_WORDS) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF]);;

let PROCEDURE_REQUEST_ARGUMENTS_AND_TARGET = prove
 (`!m request args target.
    LENGTH args = 7 /\ procedure_activation_read m request 8 = APPEND args [target]
    ==> procedure_activation_read m request 7 = args /\
        val(drv_word m (procedure_control_word request 7)) = target`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "capture")) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[procedure_activation_read;LIST_EQ;LENGTH_LIST_OF_SEQ] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REMOVE_THEN "capture" (MP_TAC o AP_TERM `EL (i:num):num list->num`) THEN
    ASM_SIMP_TAC[procedure_activation_read;EL_APPEND;EL_LIST_OF_SEQ;
      ARITH_RULE `i < 7 ==> i < 8`];
    REMOVE_THEN "capture" (MP_TAC o AP_TERM `EL 7:num list->num`) THEN
    ASM_SIMP_TAC[procedure_activation_read;EL_APPEND;EL_LIST_OF_SEQ;
      SUB_REFL;LT_REFL;EL;HD;ARITH_RULE `7 < 8`]]);;

let PROCEDURE_COMPILED_REQUEST_RETURN = prove
 (`!catalog table original procedures st out tail i bw request extent progs ctl budget cfr m used res cw nctl d plan m'.
    let bindings = procedure_linked_bindings bw original procedures request extent in
    procedure_compile_step catalog table original procedures st = SOME out /\
    val(EL 0 (st:int64 list)) = procedure_catalog_call_tag catalog /\
    progs (val(EL 0 out)) = procedure_call_marker /\
    drv_sem progs bindings ctl budget cfr (CONS out tail) i m used res /\
    (!j. j < 7 ==> drv_cw ctl m (EL (10 + j) st) = word(cw(val(EL (10 + j) st)))) /\
    ALL (\v. v < 2 EXP 64) (procedure_args st cw) /\
    val(EL 17 out) < nctl /\ val ctl + 8 * nctl < 2 EXP 64 /\
    drv_apart request (val extent) ctl (8 * nctl) /\
    48 <= val cfr /\ val request + 64 <= 2 EXP 64 /\ val d + 64 <= 2 EXP 64 /\
    drv_apart (word_sub cfr (word 48)) 304 request 64 /\ drv_apart request 64 d 64 /\
    (!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a)
    ==> if val budget < val used then res = (word 3,i,m,used)
        else FST res = word 2 /\ FST(SND res) = i /\ SND(SND(SND res)) = used /\
             procedure_activation_read m' request 7 = procedure_args st cw /\
             val(drv_word m' (procedure_control_word request 7)) = val(EL 1 st)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`catalog:native_operation list`;`table:native_operation list`;`original:num`;
    `procedures:num`;`st:int64 list`;`out:int64 list`;`tail:(int64 list)list`;`i:num`;`bw:num->int64`;`request:int64`;
    `extent:int64`;`progs:num->tisa_prog`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`;`cw:num->num`;`nctl:num`]
    PROCEDURE_COMPILED_REQUEST_RUN) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ASM_CASES_TAC `val(budget:int64) < val(used:int64)` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC PROCEDURE_REQUEST_ARGUMENTS_AND_TARGET THEN
  REWRITE_TAC[PROCEDURE_ARGS_LENGTH] THEN
  SUBGOAL_THEN `procedure_activation_read m' request 8 =
                procedure_activation_read (FST(SND(SND(res:int64#num#(int64->byte)#int64)))) request 8`
    SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `procedure_activation_read (drv_final d plan res) request 8` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PROCEDURE_ACTIVATION_READ_AGREE THEN REWRITE_TAC[ARITH_RULE `8 * 8 = 64`] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
      MATCH_MP_TAC(ASSUME `!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a`) THEN
      MATCH_MP_TAC DRV_IN_NOT_STACK THEN MAP_EVERY EXISTS_TAC [`request:int64`;`64`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC PROCEDURE_ACTIVATION_READ_DRIVER_RETURN THEN ASM_REWRITE_TAC[ARITH_RULE `8 * 8 = 64`]];
    ASM_REWRITE_TAC[]]);;

let PROCEDURE_COMPILED_REQUEST_WAITING = prove
 (`!catalog table original procedures st out bw request extent ctl budget cfr m used t k u cw nctl.
    let bindings = procedure_linked_bindings bw original procedures request extent in
    let dst = val(EL 17 st) in
    procedure_compile_step catalog table original procedures st = SOME out /\
    val(EL 0 (st:int64 list)) = procedure_catalog_call_tag catalog /\
    drv_child bindings ctl budget cfr out m used t /\
    tisa_entry_ok procedure_call_marker t /\ tisa_run procedure_call_marker t = TStop k u /\
    procedure_work_controls m ctl nctl cw /\ dst < nctl /\ val ctl + 8 * nctl < 2 EXP 64 /\
    48 <= val cfr /\ drv_apart (word_sub cfr (word 48)) 304 ctl (8 * nctl) /\
    drv_apart request (val extent) ctl (8 * nctl)
    ==> procedure_work_waiting (drv_after ctl out u) ctl nctl cw dst`,
  let writable = prove
   (`!r. tisa_rw (tisa_decls procedure_call_marker) r <=> r = 0`,
    GEN_TAC THEN REWRITE_TAC[PROCEDURE_CALL_MARKER_DECLS;tisa_rw;LENGTH;ARITH_RULE `r < SUC 0 <=> r = 0`] THEN
    ASM_CASES_TAC `(r:num) = 0` THEN ASM_REWRITE_TAC[EL;HD;FST;ARITH_EQ]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `bindings = procedure_linked_bindings bw original procedures request extent` THEN
  ABBREV_TAC `dst = val(EL 17 (st:int64 list))` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let compile = ASSUME `procedure_compile_step catalog table original procedures st = SOME out` in
  ASSUME_TAC(REWRITE_RULE[ARITH_RULE `10 <= 17 /\ 17 < 18`]
    (SPEC `17` (CONJUNCT2(MATCH_MP PROCEDURE_COMPILE_FIELDS compile)))) THEN
  SUBGOAL_THEN `val(EL 17 (out:int64 list)) = dst` ASSUME_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`catalog:native_operation list`;`table:native_operation list`;`original:num`;
    `procedures:num`;`st:int64 list`;`out:int64 list`;`bw:num->int64`;`request:int64`;`extent:int64`]
    PROCEDURE_COMPILE_CALL_CAPABILITY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[procedure_work_waiting] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC `j:num` (REWRITE_RULE[procedure_work_controls] (ASSUME `procedure_work_controls m ctl nctl cw`))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(j:num) = dst` THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `drv_word m (procedure_control_word ctl j)` THEN
  CONJ_TAC THENL [ALL_TAC;FIRST_ASSUM ACCEPT_TAC] THEN
  MATCH_MP_TAC DRV_WORD_AGREE THEN X_GEN_TAC `kbyte:num` THEN DISCH_TAC THEN
  ABBREV_TAC `a = word_add (procedure_control_word ctl j) (word kbyte):int64` THEN
  SUBGOAL_THEN `val(a:int64) = val ctl + 8 * j + kbyte /\
                val(procedure_control_word ctl dst) = val ctl + 8 * dst` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN REWRITE_TAC[procedure_control_word;DRV_ADDR_ASSOC] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`ctl:int64`;`8 * j + kbyte`] TISA_VAL_OFFSET) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC;ARITH_TAC];
      MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `drv_in a ctl (8 * nctl)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[drv_in] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`procedure_call_marker`;`bindings:num->int64`;`ctl:int64`;`nctl:num`;`budget:int64`;
    `cfr:int64`;`out:int64 list`;`m:int64->byte`;`used:int64`;`t:tisa_state`;`k:num`;
    `u:tisa_state`;`a:int64`] DRV_STEP_KEEPS) THEN
  REWRITE_TAC[PROCEDURE_CALL_MARKER_LEAF_WF;writable;FORALL_UNWIND_THM2;GSYM procedure_control_word] THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      MATCH_MP_TAC DRV_IN_NOT_STACK THEN MAP_EVERY EXISTS_TAC [`ctl:int64`;`8 * (nctl:num)`] THEN ASM_REWRITE_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[drv_in;drv_apart]) THEN ASM_REWRITE_TAC[drv_in] THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[drv_in] THEN ASM_ARITH_TAC];
    REWRITE_TAC[]]);;
