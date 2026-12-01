(* Install a callee above the live work stack, using the pre-call inputs. *)
needs "native/procedures/procedure_work_stack_memory.ml";;
needs "native/procedures/procedure_suspended_frame.ml";;

let PROCEDURE_FRAME_ZERO_INPUT_CONTROL = prove
 (`!bw ctl budget cfr m used t k u j.
    drv_child bw ctl budget cfr procedure_frame_zero_step m used t /\
    tisa_entry_ok zero_words t /\ tisa_run zero_words t = TStop k u /\
    procedure_frame_plan_ranges bw ctl cfr /\
    drv_apart (word_sub cfr (word 48)) 304 ctl 88 /\ 8 <= j /\ j < 11
    ==> drv_cw ctl (drv_after ctl procedure_frame_zero_step u) (word j) =
        drv_cw ctl m (word j)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let ranges = REWRITE_RULE[procedure_frame_plan_ranges]
    (ASSUME `procedure_frame_plan_ranges bw ctl cfr`) in
  STRIP_ASSUME_TAC ranges THEN REWRITE_TAC[drv_cw] THEN
  SUBGOAL_THEN `val(word j:int64) = j` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add ctl (word(8 * j)):int64) = val ctl + 8 * j /\
                val(word_add ctl (word 56):int64) = val ctl + 56`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MATCH_MP_TAC DRV_WORD_AGREE THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ABBREV_TAC `a = word_add (word_add ctl (word(8 * j))) (word i):int64` THEN
  SUBGOAL_THEN `drv_in a ctl 88` ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_add ctl (word(8 * j)):int64`;`ctl:int64`;`88`;`8 * j`] DRV_BYTES_IN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "a" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~drv_stack cfr a /\ ~drv_in a (bw 4) (val(bw 5)) /\
                ~drv_in a (word_add ctl (word 56)) 8` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC DRV_IN_NOT_STACK THEN MAP_EVERY EXISTS_TAC [`ctl:int64`;`88`] THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`cfr:int64`;`a:int64`]
        PROCEDURE_FRAME_PLAN_TAIL_WITHIN) THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[drv_apart;drv_in]) THEN REWRITE_TAC[drv_in] THEN ASM_ARITH_TAC;
      SUBGOAL_THEN `val(a:int64) = val(ctl:int64) + 8 * j + i` ASSUME_TAC THENL
       [MP_TAC(SPECL [`word_add ctl (word(8 * j)):int64`;`i:num`] TISA_VAL_OFFSET) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ASM_REWRITE_TAC[] THEN ARITH_TAC];
        ASM_REWRITE_TAC[drv_in] THEN ASM_ARITH_TAC]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`zero_words`;`bw:num->int64`;`ctl:int64`;`11`;`budget:int64`;`cfr:int64`;
    `procedure_frame_zero_step`;`m:int64->byte`;`used:int64`;`t:tisa_state`;`k:num`;`u:tisa_state`;
    `a:int64`] DRV_STEP_KEEPS) THEN
  REWRITE_TAC[ZERO_WORDS_LEAF_WF;ZINIT_RW;FORALL_UNWIND_THM2;
    PROCEDURE_FRAME_PLAN_BINDINGS;PROCEDURE_FRAME_PLAN_PAYLOAD_SLOT] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[]);;

let procedure_frame_seed_ranges = new_definition
 `procedure_frame_seed_ranges bw ctl cfr <=>
    procedure_frame_plan_ranges bw ctl cfr /\
    drv_apart (word_sub cfr (word 48)) 304 ctl 88 /\
    val (bw 0) + 56 <= 2 EXP 64 /\
    drv_apart (word_sub cfr (word 48)) 304 (bw 0) 56 /\
    drv_apart (bw 0) 56 (bw 4) (val (bw 5)) /\
    drv_apart (bw 0) 56 (procedure_control_word ctl 7) 8`;;

let PROCEDURE_FRAME_SEED_INPUTS = prove
 (`!bw ctl budget cfr m used t0 k0 u0 t.
    drv_child bw ctl budget cfr procedure_frame_zero_step m used t0 /\
    tisa_entry_ok zero_words t0 /\ tisa_run zero_words t0 = TStop k0 u0 /\
    drv_child bw ctl budget cfr (procedure_frame_prefix_step T)
      (drv_after ctl procedure_frame_zero_step u0) used t /\
    procedure_frame_seed_ranges bw ctl cfr
    ==> val(tisa_fword t 22) = val(drv_cw ctl m (word 8)) /\
        procedure_frame_input_pid T t = val(drv_cw ctl m (word 9)) /\
        procedure_frame_input_clause T t = val(drv_cw ctl m (word 10)) /\
        procedure_frame_input_args T t = procedure_activation_read m (bw 0) 7`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_frame_seed_ranges] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o MATCH_MP PROCEDURE_FRAME_PLAN_PREFIX_CHILD) THEN
  SUBGOAL_THEN `!j. 8 <= j /\ j < 11 ==>
      drv_cw ctl (drv_after ctl procedure_frame_zero_step u0) (word j) =
      drv_cw ctl m (word j)` ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
      `m:int64->byte`;`used:int64`;`t0:tisa_state`;`k0:num`;`u0:tisa_state`;`j:num`]
      PROCEDURE_FRAME_ZERO_INPUT_CONTROL) THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[procedure_frame_input_pid;procedure_frame_input_clause;ARITH_RULE
      `8 <= 8 /\ 8 < 11 /\ 8 <= 9 /\ 9 < 11 /\ 8 <= 10 /\ 10 < 11`]] THEN
  MP_TAC(SPECL [`T`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`m:int64->byte`;
    `used:int64`;`t0:tisa_state`;`k0:num`;`u0:tisa_state`;`t:tisa_state`]
      PROCEDURE_FRAME_PLAN_ORIGINAL_ARGS) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[procedure_frame_plan_ranges]
    (ASSUME `procedure_frame_plan_ranges bw ctl cfr`)) THEN
  ASSUME_TAC(REWRITE_RULE[ASSUME `bw 4 = word_add (bw 2) (word 80):int64`;
      ASSUME `val(bw 5:int64) = val(bw 3) - 80`]
    (ASSUME `drv_apart (bw 0) 56 (bw 4) (val(bw 5))`)) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF]);;

let PROCEDURE_FRAME_SEED_DECODE = prove
 (`(!t k u. tisa_entry_ok (procedure_frame_prefix T) t /\
      tisa_run (procedure_frame_prefix T) t = TStop k u ==>
      procedure_frame_prefix_post T t k u)
    ==> !bw ctl budget cfr m used res program.
      drv_sem procedure_frame_plan_program bw ctl budget cfr (procedure_frame_plan T) 0 m used res /\
      procedure_frame_seed_ranges bw ctl cfr /\ FST res = word 1
      ==> let nctl = val(drv_cw ctl m (word 8)) in
          let pid = val(drv_cw ctl m (word 9)) in
          let clause = val(drv_cw ctl m (word 10)) in
          let args = procedure_activation_read m (bw 0) 7 in
          FST(SND res) = 2 /\ SND(SND(SND res)) = used /\
          procedure_activation_decode program nctl
            (procedure_activation_read (FST(SND(SND res))) (bw 2)
              (native_abi_ProcedureActivationHeaderWords + nctl)) =
            procedure_cursor_frame program pid clause 0 (procedure_frame args) args`,
  DISCH_THEN(LABEL_TAC "prefix") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASSUME_TAC(CONJUNCT1(REWRITE_RULE[procedure_frame_seed_ranges]
    (ASSUME `procedure_frame_seed_ranges bw ctl cfr`))) THEN
  USE_THEN "prefix" (fun th -> MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`;
    `program:(((int64 list)list)list)list`] (MP (SPEC `T` PROCEDURE_FRAME_PLAN_FIRED) th))) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:tisa_state` (X_CHOOSE_THEN `k0:num` (X_CHOOSE_THEN `u0:tisa_state`
    (X_CHOOSE_THEN `t:tisa_state` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`m:int64->byte`;
    `used:int64`;`t0:tisa_state`;`k0:num`;`u0:tisa_state`;`t:tisa_state`] PROCEDURE_FRAME_SEED_INPUTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun inputs ->
    let decoded = ASSUME `procedure_activation_decode program (val(tisa_fword t 22))
        (procedure_activation_read (FST(SND(SND(res:int64#num#(int64->byte)#int64)))) (bw 2)
          (native_abi_ProcedureActivationHeaderWords + val(tisa_fword t 22))) =
      procedure_cursor_frame program (procedure_frame_input_pid T t) (procedure_frame_input_clause T t)
          0 (procedure_frame (procedure_frame_input_args T t)) (procedure_frame_input_args T t)` in
    REWRITE_TAC[REWRITE_RULE(CONJUNCTS inputs) decoded]));;

let PROCEDURE_FRAME_SEED_ENABLED = prove
 (`(!t k u. tisa_entry_ok (procedure_frame_prefix T) t /\
      tisa_run (procedure_frame_prefix T) t = TStop k u ==>
      procedure_frame_prefix_post T t k u)
    ==> !bw ctl budget cfr i m used res.
      let nctl = val(drv_cw ctl m (word 8)) in
      drv_sem procedure_frame_plan_program bw ctl budget cfr (procedure_frame_plan T) i m used res /\
      procedure_frame_seed_ranges bw ctl cfr /\ val used <= val budget /\
      val(bw 3) = procedure_activation_stride nctl /\
      15 <= nctl /\ nctl <= native_abi_ProcedureFrameLoopCap
      ==> FST res = word 1 /\ FST(SND res) = i + 2 /\ SND(SND(SND res)) = used`,
  DISCH_THEN(LABEL_TAC "prefix") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ABBREV_TAC `nctl = val(drv_cw ctl m (word 8))` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let ranges = REWRITE_RULE[procedure_frame_seed_ranges]
    (ASSUME `procedure_frame_seed_ranges bw ctl cfr`) in
  ASSUME_TAC(el 1(CONJUNCTS(REWRITE_RULE[procedure_frame_plan_ranges](CONJUNCT1 ranges)))) THEN
  SUBGOAL_THEN `zinit_supported bw 4` ASSUME_TAC THENL
   [REWRITE_TAC[zinit_supported;ARITH_RULE `4 + 1 = 5`] THEN
    SUBGOAL_THEN `val(bw 5:int64) = 8 * nctl` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[PROCEDURE_ACTIVATION_STRIDE] THEN ARITH_TAC;
      SIMP_TAC[DIV_MULT;ARITH_EQ;GSYM NATIVE_ABI_ProcedureFrameLoopCap] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "prefix" (fun th -> MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;
    `cfr:int64`;`i:num`;`m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`]
    (MP (SPEC `T` PROCEDURE_FRAME_PLAN_BEHAVIOUR) th))) THEN
  ASM_REWRITE_TAC[GSYM NOT_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:tisa_state` (X_CHOOSE_THEN `k0:num` (X_CHOOSE_THEN `u0:tisa_state`
    (REPEAT_TCL CONJUNCTS_THEN (fun th ->
      if is_exists(concl th) then
        X_CHOOSE_THEN `t:tisa_state` (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state`
          (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) th
      else ASSUME_TAC th))))) THEN
  FIRST_ASSUM(ASSUME_TAC o el 3 o CONJUNCTS o MATCH_MP PROCEDURE_FRAME_PLAN_PREFIX_CHILD) THEN
  MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`m:int64->byte`;
    `used:int64`;`t0:tisa_state`;`k0:num`;`u0:tisa_state`;`t:tisa_state`] PROCEDURE_FRAME_SEED_INPUTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `procedure_frame_prefix_supported t` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[procedure_frame_prefix_supported;PROCEDURE_ACTIVATION_STRIDE;LE_REFL];ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o REWRITE_RULE[ASSUME `procedure_frame_prefix_supported t`] o
    check (fun th -> is_eq(concl th) && lhs(concl th) = `res:int64#num#(int64->byte)#int64`)) THEN
  ASM_REWRITE_TAC[FST;SND]);;

let procedure_frame_stack_ranges = new_definition
 `procedure_frame_stack_ranges work extent depth nctl bw ctl cfr d <=>
    let stride = procedure_activation_stride nctl in
    procedure_frame_seed_ranges bw ctl cfr /\ val work + extent < 2 EXP 64 /\
    depth < procedure_capacity extent stride /\
    bw 2 = procedure_frame_base work stride depth /\ val(bw 3) = stride /\
    drv_apart (word_sub cfr (word 48)) 304 work extent /\
    drv_apart work extent ctl 88 /\ drv_apart work extent d 64`;;

let PROCEDURE_FRAME_SEED_STACK = prove
 (`(!t k u. tisa_entry_ok (procedure_frame_prefix T) t /\
      tisa_run (procedure_frame_prefix T) t = TStop k u ==>
      procedure_frame_prefix_post T t k u) /\ tisa_leaf_wf (procedure_frame_prefix T)
    ==> !work extent depth bw ctl budget cfr m used res d plan m' program.
      let nctl = val(drv_cw ctl m (word 8)) in
      let pid = val(drv_cw ctl m (word 9)) in
      let clause = val(drv_cw ctl m (word 10)) in
      let args = procedure_activation_read m (bw 0) 7 in
      drv_sem procedure_frame_plan_program bw ctl budget cfr (procedure_frame_plan T) 0 m used res /\
      procedure_frame_stack_ranges work extent depth nctl bw ctl cfr d /\ val d + 64 <= 2 EXP 64 /\
      (!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a)
      ==> procedure_work_stack_read m' work nctl program depth =
          procedure_work_stack_read m work nctl program depth /\
          (FST res = word 1 ==> FST(SND res) = 2 /\ SND(SND(SND res)) = used /\
            procedure_work_stack_read m' work nctl program (SUC depth) =
            CONS (procedure_cursor_frame program pid clause 0 (procedure_frame args) args)
                 (procedure_work_stack_read m work nctl program depth))`,
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "prefix") ASSUME_TAC) THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[procedure_frame_stack_ranges;LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `nctl = val(drv_cw ctl m (word 8))` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let ranges = REWRITE_RULE[procedure_frame_seed_ranges]
    (ASSUME `procedure_frame_seed_ranges bw ctl cfr`) in
  let plan_ranges = CONJUNCT1 ranges in
  ASSUME_TAC plan_ranges THEN
  ASSUME_TAC(el 2 (CONJUNCTS(REWRITE_RULE[procedure_frame_plan_ranges] plan_ranges))) THEN
  SUBGOAL_THEN `val(work:int64) <= val(bw 2:int64) /\
                val(bw 2:int64) + procedure_activation_stride nctl <= val work + extent`
    STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`work:int64`;`extent:num`;`procedure_activation_stride nctl`;
       `procedure_capacity extent (procedure_activation_stride nctl)`;`depth:num`] PROCEDURE_FRAME_BOUNDS) THEN
    ASM_SIMP_TAC[PROCEDURE_ACTIVATION_STRIDE;PROCEDURE_WORK_CAPACITY_FITS] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. drv_in a work extent ==>
      ~drv_stack cfr a /\ ~drv_in a ctl 88 /\ ~drv_in a d 64`
    (LABEL_TAC "outside") THENL
   [X_GEN_TAC `a:int64` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC DRV_IN_NOT_STACK THEN MAP_EVERY EXISTS_TAC [`work:int64`;`extent:num`] THEN ASM_REWRITE_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[drv_in;drv_apart]) THEN REWRITE_TAC[drv_in] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. drv_in a work extent ==> m' a = FST(SND(SND(res:int64#num#(int64->byte)#int64))) a`
    (LABEL_TAC "contents") THENL
   [X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
    USE_THEN "outside" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `drv_in a work extent`) o SPEC `a:int64`) THEN
    TRANS_TAC EQ_TRANS `drv_final d plan res a` THEN ASM_SIMP_TAC[ZINIT_FINAL_BYTE];
    ALL_TAC] THEN
  SUBGOAL_THEN `procedure_work_stack_read m' work nctl program depth =
                procedure_work_stack_read m work nctl program depth` ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF]
      (SPECL [`m:int64->byte`;`m':int64->byte`;`work:int64`;`extent:num`;
        `nctl:num`;`program:(((int64 list)list)list)list`;`depth:num`] PROCEDURE_WORK_STACK_KEEP_PREFIX)) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:int64` THEN STRIP_TAC THEN
    USE_THEN "outside" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `drv_in a work extent`) o SPEC `a:int64`) THEN
    USE_THEN "contents" (fun th -> REWRITE_TAC[MATCH_MP (SPEC `a:int64` th) (ASSUME `drv_in a work extent`)]) THEN
    MP_TAC(SPECL [`T`;`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
      `m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`] PROCEDURE_FRAME_PLAN_KEEPS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `a:int64`) THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN
  USE_THEN "prefix" (fun th -> MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;
    `m:int64->byte`;`used:int64`;`res:int64#num#(int64->byte)#int64`;
    `program:(((int64 list)list)list)list`] (MP PROCEDURE_FRAME_SEED_DECODE th))) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[PROCEDURE_WORK_STACK_TOP;CONS_11;procedure_work_decode_at] THEN
  SUBGOAL_THEN
   `procedure_activation_read m' (bw 2) (native_abi_ProcedureActivationHeaderWords + nctl) =
    procedure_activation_read (FST(SND(SND(res:int64#num#(int64->byte)#int64)))) (bw 2)
      (native_abi_ProcedureActivationHeaderWords + nctl)` MP_TAC THENL
   [MATCH_MP_TAC PROCEDURE_ACTIVATION_READ_AGREE THEN
    REWRITE_TAC[NATIVE_ABI_ProcedureActivationHeaderWords;GSYM(CONJUNCT1(SPEC_ALL PROCEDURE_ACTIVATION_STRIDE))] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    X_GEN_TAC `a:int64` THEN DISCH_TAC THEN USE_THEN "contents" MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[drv_in]) THEN REWRITE_TAC[drv_in] THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let PROCEDURE_WORK_WAITING_CONTROLS = prove
 (`!m ctl nctl cw dst.
    procedure_work_waiting m ctl nctl cw dst ==>
    procedure_work_controls m ctl nctl
      (procedure_set cw dst (val(drv_word m (procedure_control_word ctl dst))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_work_waiting;procedure_work_controls;procedure_set] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "waiting")) THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_CASES_TAC `(j:num) = dst` THENL
   [ASM_SIMP_TAC[WORD_VAL;VAL_BOUND_64];
    USE_THEN "waiting" (fun th -> CONJUNCTS_THEN ASSUME_TAC
      (REWRITE_RULE[ASSUME `~((j:num) = dst)`]
        (MP (SPEC `j:num` th) (ASSUME `(j:num) < nctl`)))) THEN
    ASM_REWRITE_TAC[]]);;

let PROCEDURE_WORK_WAITING_DECODE = prove
 (`!program m base pid clause position args cw nctl dst.
    let ctl = procedure_control_word base native_abi_ProcedureActivationHeaderWords in
    procedure_work_header m base pid clause position args /\
    procedure_work_waiting m ctl nctl cw dst /\
    procedure_controls_supported nctl cw /\
    position < LENGTH(EL clause (EL pid program)) /\
    dst = val(EL 17 (EL position (EL clause (EL pid program))))
    ==> procedure_suspended_frame
          (procedure_activation_decode program nctl
            (procedure_activation_read m base (native_abi_ProcedureActivationHeaderWords + nctl)))
          (procedure_cursor_frame program pid clause position cw args)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `ctl = procedure_control_word base native_abi_ProcedureActivationHeaderWords` THEN
  ABBREV_TAC `temporary = val(drv_word m (procedure_control_word ctl dst))` THEN
  SUBGOAL_THEN `dst < nctl` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[procedure_work_waiting] o
     check (fun th -> fst(strip_comb(concl th)) = `procedure_work_waiting`));ALL_TAC] THEN
  ASSUME_TAC(REWRITE_RULE[
      ASSUME `val(drv_word m (procedure_control_word ctl dst)) = temporary`;
      ASSUME `dst = val(EL 17 (EL position (EL clause (EL pid program)):int64 list))`]
    (MATCH_MP PROCEDURE_WORK_WAITING_CONTROLS
      (ASSUME `procedure_work_waiting m ctl nctl cw dst`))) THEN
  SUBGOAL_THEN `procedure_activation_decode program nctl
      (procedure_activation_read m base (native_abi_ProcedureActivationHeaderWords + nctl)) =
       procedure_cursor_frame program pid clause position (procedure_set cw dst temporary) args` SUBST1_TAC THENL
   [MATCH_MP_TAC PROCEDURE_WORK_MEMORY_DECODE THEN
    ASM_SIMP_TAC[PROCEDURE_CONTROLS_SET_SUPPORTED];
    ASM_SIMP_TAC[PROCEDURE_CURSOR_FRAME_CONS;PROCEDURE_SUSPENDED_FRAME_YIELD]]);;

let PROCEDURE_MARKER_REQUEST_READBACK = prove
 (`!bw ctl nctl budget cfr st m used t k u cw.
    drv_child bw ctl budget cfr st m used t /\
    tisa_entry_ok procedure_call_marker t /\ tisa_run procedure_call_marker t = TStop k u /\
    procedure_work_controls m ctl nctl cw /\
    (!j. j < 7 ==> val(EL (10 + j) st) < nctl) /\
    val(EL 17 st) < nctl /\ val ctl + 8 * nctl < 2 EXP 64 /\
    drv_apart (tisa_base t 0) (val(tisa_len t 0)) ctl (8 * nctl)
    ==> procedure_activation_read (drv_after ctl st u) (tisa_base t 0) 7 = procedure_args st cw /\
        drv_word (drv_after ctl st u) (procedure_control_word (tisa_base t 0) 7) = drv_len bw st 8`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `!j. j < 7 ==> cw(val(EL (10 + j) (st:int64 list))) < 2 EXP 64 /\
      drv_cw ctl m (EL (10 + j) st) = word(cw(val(EL (10 + j) st)))` (LABEL_TAC "arguments") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    (let read = REWRITE_RULE[procedure_work_controls]
       (ASSUME `procedure_work_controls m ctl nctl cw`) in
     MP_TAC(SPEC `val(EL (10 + j) (st:int64 list))` read)) THEN
    ASM_SIMP_TAC[drv_cw;procedure_control_word];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < 8 ==> drv_word (drv_after ctl st u)
      (procedure_control_word (tisa_base t 0) j) = procedure_request_value t j` ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[procedure_control_word] THEN
    MATCH_MP_TAC(SPECL [`ctl:int64`;`nctl:num`;`st:int64 list`;`t:tisa_state`;`k:num`;
                   `u:tisa_state`;`j:num`] PROCEDURE_REQUEST_PUBLICATION_KEEPS) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `procedure_activation_read (drv_after ctl st u) (tisa_base t 0) 7 =
                  MAP (val:int64->num) (list_of_seq (procedure_request_value t) 7)` SUBST1_TAC THENL
     [REWRITE_TAC[procedure_activation_read;MAP_LIST_OF_SEQ;o_THM;LIST_EQ;LENGTH_LIST_OF_SEQ] THEN
      ASM_SIMP_TAC[EL_LIST_OF_SEQ;o_THM;ARITH_RULE `(j:num) < 7 ==> j < 8`];
      SUBGOAL_THEN `list_of_seq (procedure_request_value t) 7 = MAP (word:num->int64) (procedure_args st cw)`
        SUBST1_TAC THENL
       [CONV_TAC(DEPTH_CONV LIST_OF_SEQ_CONV) THEN
        MATCH_MP_TAC(SPECL [`bw:num->int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`st:int64 list`;
          `m:int64->byte`;`used:int64`;`t:tisa_state`;`cw:num->num`] PROCEDURE_REQUEST_SOURCE_ARGUMENTS) THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "arguments" (fun th -> MESON_TAC[th]);
        USE_THEN "arguments" MP_TAC THEN CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN
        CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
        REWRITE_TAC[procedure_args;MAP;VAL_WORD;DIMINDEX_64] THEN
        CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT]]];
    ASM_SIMP_TAC[ARITH_RULE `7 < 8`] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT2 o MATCH_MP PROCEDURE_REQUEST_CHILD_VALUES)]);;
