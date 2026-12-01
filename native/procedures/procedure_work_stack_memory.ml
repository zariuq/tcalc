(* The controller's most recent frame is first; its work region grows upward. *)
needs "native/procedures/procedure_activation_memory.ml";;
needs "native/procedures/procedure_frame_install.ml";;

let procedure_work_decode_at = new_definition
 `procedure_work_decode_at m base nctl program i =
    procedure_activation_decode program nctl
      (procedure_activation_read m (procedure_frame_base base (procedure_activation_stride nctl) i)
        (native_abi_ProcedureActivationHeaderWords + nctl))`;;

let procedure_work_stack_read = new_definition
 `procedure_work_stack_read m base nctl program depth =
    REVERSE(list_of_seq (procedure_work_decode_at m base nctl program) depth)`;;

let PROCEDURE_WORK_STACK_LENGTH = prove
 (`!m base nctl program depth.
    LENGTH(procedure_work_stack_read m base nctl program depth) = depth`,
  REWRITE_TAC[procedure_work_stack_read;LENGTH_REVERSE;LENGTH_LIST_OF_SEQ]);;

let PROCEDURE_WORK_STACK_TOP = prove
 (`!m base nctl program depth.
    procedure_work_stack_read m base nctl program (SUC depth) =
    CONS (procedure_work_decode_at m base nctl program depth)
         (procedure_work_stack_read m base nctl program depth)`,
  REWRITE_TAC[procedure_work_stack_read;list_of_seq;REVERSE_APPEND;REVERSE;APPEND]);;

let PROCEDURE_WORK_CAPACITY_FITS = prove
 (`!extent stride. 0 < stride ==> procedure_capacity extent stride * stride <= extent`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[procedure_capacity] THEN
  MP_TAC(SPECL [`extent:num`;`stride:num`] DIVISION) THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < x ==> ~(x = 0)`] THEN ARITH_TAC);;

let PROCEDURE_WORK_STACK_KEEP_PREFIX = prove
 (`!m m' base extent nctl program depth.
    let stride = procedure_activation_stride nctl in
    depth < procedure_capacity extent stride /\ val base + extent < 2 EXP 64 /\
    (!a. drv_in a base extent /\
         ~drv_in a (procedure_frame_base base stride depth) stride ==> m' a = m a)
    ==> procedure_work_stack_read m' base nctl program depth =
        procedure_work_stack_read m base nctl program depth`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;procedure_work_stack_read] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  AP_TERM_TAC THEN REWRITE_TAC[LIST_EQ;LENGTH_LIST_OF_SEQ] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ;procedure_work_decode_at] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC PROCEDURE_ACTIVATION_READ_AGREE THEN
  REWRITE_TAC[NATIVE_ABI_ProcedureActivationHeaderWords;GSYM(CONJUNCT1(SPEC_ALL PROCEDURE_ACTIVATION_STRIDE))] THEN
  ABBREV_TAC `stride = procedure_activation_stride nctl` THEN
  SUBGOAL_THEN `0 < stride /\ procedure_capacity extent stride * stride <= extent`
    STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "stride" THEN SIMP_TAC[PROCEDURE_WORK_CAPACITY_FITS;PROCEDURE_ACTIVATION_STRIDE];ALL_TAC] THEN
  SUBGOAL_THEN `i < procedure_capacity extent stride` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`base:int64`;`extent:num`;`stride:num`;`procedure_capacity extent stride`;`i:num`]
      PROCEDURE_FRAME_BOUNDS) THEN
  MP_TAC(SPECL [`base:int64`;`extent:num`;`stride:num`;`procedure_capacity extent stride`;`i:num`;`depth:num`]
      PROCEDURE_FRAMES_APART) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o SPEC `a:int64` o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `drv_in`)) (concl th))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[drv_in;drv_apart]) THEN REWRITE_TAC[drv_in] THEN ASM_ARITH_TAC);;

let PROCEDURE_WORK_STACK_PUSH = prove
 (`!m m' base extent nctl program depth frame.
    let stride = procedure_activation_stride nctl in
    depth < procedure_capacity extent stride /\ val base + extent < 2 EXP 64 /\
    (!a. drv_in a base extent /\
         ~drv_in a (procedure_frame_base base stride depth) stride ==> m' a = m a) /\
    procedure_work_decode_at m' base nctl program depth = frame
    ==> procedure_work_stack_read m' base nctl program (SUC depth) =
        CONS frame (procedure_work_stack_read m base nctl program depth)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[PROCEDURE_WORK_STACK_TOP] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF]
    (SPECL [`m:int64->byte`;`m':int64->byte`;`base:int64`;`extent:num`;
      `nctl:num`;`program:(((int64 list)list)list)list`;`depth:num`] PROCEDURE_WORK_STACK_KEEP_PREFIX)) THEN
  ASM_REWRITE_TAC[]);;

let PROCEDURE_WORK_STACK_POP_CONTROL = prove
 (`!m base nctl program depth.
    ~(procedure_work_stack_read m base nctl program (SUC depth) =
      procedure_work_stack_read m base nctl program depth)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `LENGTH:procedure_work_frame list->num`) THEN
  REWRITE_TAC[PROCEDURE_WORK_STACK_LENGTH] THEN ARITH_TAC);;

let PROCEDURE_FRAME_PLAN_TAIL_WITHIN = prove
 (`!bw ctl cfr a. procedure_frame_plan_ranges bw ctl cfr /\ drv_in a (bw 4) (val(bw 5))
     ==> drv_in a (bw 2) (val(bw 3))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_frame_plan_ranges;drv_in] THEN STRIP_TAC THEN
  SUBGOAL_THEN `80 <= val(bw 3:int64)` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `val(bw 4:int64) = val(bw 2:int64) + 80` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let PROCEDURE_FRAME_PREFIX_WRITABLE = prove
 (`!is_seed r. tisa_rw (tisa_decls (procedure_frame_prefix is_seed)) r <=> r = 1`,
  GEN_TAC THEN GEN_TAC THEN BOOL_CASES_TAC `is_seed:bool` THEN
  REWRITE_TAC[procedure_frame_prefix;PROCEDURE_FRAME_SEED_TERM;PROCEDURE_FRAME_RESET_TERM;
    tisa_decls;tisa_rw;LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `(r:num) < 2 <=> r = 0 \/ r = 1`] THEN
  ASM_CASES_TAC `(r:num) = 0` THEN ASM_CASES_TAC `(r:num) = 1` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[FST] THEN CONV_TAC NUM_REDUCE_CONV);;

let PROCEDURE_FRAME_PLAN_KEEPS = prove
 (`!is_seed bw ctl budget cfr m used res.
    tisa_leaf_wf (procedure_frame_prefix is_seed) /\
    drv_sem procedure_frame_plan_program bw ctl budget cfr (procedure_frame_plan is_seed) 0 m used res /\
    procedure_frame_plan_ranges bw ctl cfr
    ==> !a. ~drv_stack cfr a /\ ~drv_in a (bw 2) (val(bw 3)) /\ ~drv_in a ctl 88
      ==> FST(SND(SND res)) a = m a`,
  let fixed_step = prove
   (`!s (writable:A->num->bool) outside.
      (!st r. st = s /\ writable st r ==> outside st r) <=> (!r. writable s r ==> outside s r)`,
    MESON_TAC[]) in
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASSUME_TAC(el 4(CONJUNCTS(REWRITE_RULE[procedure_frame_plan_ranges]
    (ASSUME `procedure_frame_plan_ranges bw ctl cfr`)))) THEN
  X_GEN_TAC `a:int64` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~drv_in a (bw 4) (val(bw 5))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`cfr:int64`;`a:int64`] PROCEDURE_FRAME_PLAN_TAIL_WITHIN) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `~drv_in a (word_add ctl (word 56)) 8` ASSUME_TAC THENL
   [REWRITE_TAC[drv_in] THEN
    SUBGOAL_THEN `val(word_add ctl (word 56):int64) = val ctl + 56` SUBST1_TAC THENL
     [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;
      RULE_ASSUM_TAC(REWRITE_RULE[drv_in]) THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`procedure_frame_plan_program`;`bw:num->int64`;`ctl:int64`;`11`;`budget:int64`;
    `cfr:int64`;`procedure_frame_plan is_seed`;`0`;`m:int64->byte`;`used:int64`;
    `res:int64#num#(int64->byte)#int64`] DRV_SEM_KEEPS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[procedure_frame_plan;MEM;
       TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;
       FORALL_AND_THM;FORALL_UNWIND_THM2;PROCEDURE_FRAME_PLAN_SELECT;
       PROCEDURE_FRAME_PLAN_PAYLOAD_SLOT;ZERO_WORDS_LEAF_WF] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `a:int64`) THEN
    REWRITE_TAC[procedure_frame_plan;MEM;
      TAUT `(p \/ q) /\ r ==> s <=> (p /\ r ==> s) /\ (q /\ r ==> s)`;
      TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;
      FORALL_AND_THM;FORALL_UNWIND_THM2;fixed_step;
      PROCEDURE_FRAME_PLAN_SELECT;PROCEDURE_FRAME_PLAN_PAYLOAD_SLOT] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[PROCEDURE_FRAME_PLAN_BINDINGS;ZINIT_RW;PROCEDURE_FRAME_PREFIX_WRITABLE;
      FORALL_UNWIND_THM2]]);;
