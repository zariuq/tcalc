(* Relocate an ordinary step without changing its child frame or result destination. *)
needs "native/procedures/procedure_step_compile_driver.ml";;

let PROCEDURE_COMPILED_PRIMITIVE_FIELDS = prove
 (`!catalog table original procedures st out.
    procedure_compile_step catalog table original procedures st = SOME out /\
    val(EL 0 st) < procedure_catalog_call_tag catalog ==>
    (!j. 0 < j /\ j < 18 ==> EL j out = EL j st) /\
    (!r. r < 9 ==> val(EL (1 + r) st) + 1 < original)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(EL 0 (st:int64 list)) = procedure_catalog_call_tag catalog)` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(MATCH_MP PROCEDURE_COMPILE_ADMITTED
    (ASSUME `procedure_compile_step catalog table original procedures st = SOME out`)) THEN
  ASM_REWRITE_TAC[PROCEDURE_PRIMITIVE_BINDINGS_EQ] THEN
  MESON_TAC[PROCEDURE_CATALOG_LOWER_FIELDS]);;

let PROCEDURE_COMPILED_PRIMITIVE_CHILD = prove
 (`!catalog table original procedures st out bw request extent ctl budget cfr m used t.
    let bindings = procedure_linked_bindings bw original procedures request extent in
    procedure_compile_step catalog table original procedures st = SOME out /\
    val(EL 0 st) < procedure_catalog_call_tag catalog ==>
    (drv_child bindings ctl budget cfr out m used t <=> drv_child bw ctl budget cfr st m used t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `bindings = procedure_linked_bindings bw original procedures request extent` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fields") (LABEL_TAC "regions") o
    MATCH_MP PROCEDURE_COMPILED_PRIMITIVE_FIELDS) THEN
  SUBGOAL_THEN `drv_regs cfr ctl out m = drv_regs cfr ctl st m /\
    (!j. j < 24 ==> drv_fw bindings ctl budget used out m j = drv_fw bw ctl budget used st m j)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM;drv_regs] THEN X_GEN_TAC `reg:num` THEN
      ASM_CASES_TAC `(reg:num) <= 5` THEN USE_THEN "fields" (fun th ->
        ASM_SIMP_TAC[th;ARITH_RULE `reg <= 5 ==> 0 < 11 + reg /\ 11 + reg < 18`]);
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[drv_fw] THEN
      ASM_CASES_TAC `(j:num) < 18` THEN ASM_REWRITE_TAC[] THENL
       [SUBGOAL_THEN `j DIV 2 < 9 /\ j MOD 2 < 2` STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[ARITH_RULE `j DIV 2 < 9 <=> j DIV 2 <= 8`;LE_LDIV_EQ;MOD_LT_EQ;ARITH_EQ;
            ARITH_RULE `2 * (8 + 1) = 18`];ALL_TAC] THEN
        USE_THEN "fields" (fun th -> ASM_SIMP_TAC[th;
          ARITH_RULE `r < 9 ==> 0 < 1 + r /\ 1 + r < 18`]) THEN
        USE_THEN "regions" (fun th ->
          ASSUME_TAC(MP (SPEC `j DIV 2` th) (ASSUME `j DIV 2 < 9`))) THEN
        EXPAND_TAC "bindings" THEN MATCH_MP_TAC PROCEDURE_BINDINGS_PREFIX THEN
        ASM_ARITH_TAC;
        USE_THEN "fields" (fun th -> ASM_SIMP_TAC[th;
          ARITH_RULE `j < 24 /\ ~(j < 18) ==> 0 < j - 12 /\ j - 12 < 18`])]];
    ASM_SIMP_TAC[drv_child]]);;

let PROCEDURE_COMPILED_PRIMITIVE_DESTINATION = prove
 (`!catalog table original procedures st out ctl u.
    procedure_compile_step catalog table original procedures st = SOME out
    ==> drv_after ctl out u = drv_after ctl st u`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `17` o CONJUNCT2 o MATCH_MP PROCEDURE_COMPILE_FIELDS) THEN
  SIMP_TAC[ARITH_RULE `10 <= 17 /\ 17 < 18`;drv_after]);;

(* Reuse each logical leaf's model over the extended runtime binding array. *)
let PROCEDURE_COMPILED_PRIMITIVE_SEM = prove
 (`!src catalog table original procedures native progs psrc bw request extent ctl budget cfr.
    ALL2 (\st out. procedure_compile_step catalog table original procedures st = SOME out /\
                    val(EL 0 st) < procedure_catalog_call_tag catalog /\
                    progs (val(EL 0 out)) = psrc (val(EL 0 st))) src native ==>
    !i m used res. drv_sem progs (procedure_linked_bindings bw original procedures request extent)
                              ctl budget cfr native i m used res <=>
                   drv_sem psrc bw ctl budget cfr src i m used res`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `code:int64 list` (X_CHOOSE_THEN `codes:(int64 list)list` SUBST1_TAC))
    (ISPEC `native:(int64 list)list` list_CASES) THEN
  REWRITE_TAC[ALL2;drv_sem] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `!m used z. drv_child (procedure_linked_bindings bw original procedures request extent)
                          ctl budget cfr code m used z <=> drv_child bw ctl budget cfr h m used z`
    ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(SPECL [`catalog:native_operation list`;`table:native_operation list`;`original:num`;
      `procedures:num`;`h:int64 list`;`code:int64 list`;`bw:num->int64`;`request:int64`;
      `extent:int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`m:int64->byte`;
      `used:int64`;`z:tisa_state`] PROCEDURE_COMPILED_PRIMITIVE_CHILD) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u. drv_after ctl code u = drv_after ctl h u` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`catalog:native_operation list`;`table:native_operation list`;`original:num`;
      `procedures:num`;`h:int64 list`;`code:int64 list`;`ctl:int64`;`u:tisa_state`]
      PROCEDURE_COMPILED_PRIMITIVE_DESTINATION) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`catalog:native_operation list`;`table:native_operation list`;
    `original:num`;`procedures:num`;`codes:(int64 list)list`;`progs:num->tisa_prog`;
    `psrc:num->tisa_prog`;`bw:num->int64`;`request:int64`;`extent:int64`;
    `ctl:int64`;`budget:int64`;`cfr:int64`] o
    check (fun th -> is_forall(concl th) && can (find_term (fun tm ->
      is_const tm && fst(dest_const tm) = "ALL2")) (lhand(snd(strip_forall(concl th)))))) THEN
  ASM_SIMP_TAC[]);;
