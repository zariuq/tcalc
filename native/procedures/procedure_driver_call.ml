(* A driver yield returns a call request and the suspended caller's controls. *)
needs "native/procedures/procedure_compiled_request.ml";;
needs "native/leaves/procedure_call/procedure_call_join.ml";;
needs "native/procedures/procedure_driver_batch.ml";;
needs "native/procedures/procedure_controller_batch.ml";;

let PROCEDURE_WORK_CALL_INPUT = prove
 (`!m ctl nctl cw (st:int64 list).
    procedure_work_controls m ctl nctl cw /\
    (!j. j < 7 ==> val(EL (10 + j) st) < nctl)
    ==> (!j. j < 7 ==> drv_cw ctl m (EL (10 + j) st) = word(cw(val(EL (10 + j) st)))) /\
        ALL (\v. v < 2 EXP 64) (procedure_args st cw)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_work_controls;drv_cw;procedure_control_word] THEN
  STRIP_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < 7 ==> cw(val(EL (10 + j) (st:int64 list))) < 2 EXP 64` MP_TAC THENL
   [ASM_MESON_TAC[];
    CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN REWRITE_TAC[procedure_args;ALL] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let PROCEDURE_COMPILED_CALL_BOUNDARY = prove
 (`!catalog table original procedures st out tail i bw request extent progs ctl budget cfr m used res cw nctl.
    let bindings = procedure_linked_bindings bw original procedures request extent in
    procedure_compile_step catalog table original procedures st = SOME out /\
    val(EL 0 (st:int64 list)) = procedure_catalog_call_tag catalog /\
    progs (val(EL 0 out)) = procedure_call_marker /\
    drv_sem progs bindings ctl budget cfr (CONS out tail) i m used res /\
    procedure_work_controls m ctl nctl cw /\
    (!j. j < 7 ==> val(EL (10 + j) st) < nctl) /\
    val(EL 17 st) < nctl /\ val ctl + 8 * nctl < 2 EXP 64 /\
    48 <= val cfr /\ drv_apart (word_sub cfr (word 48)) 304 ctl (8 * nctl) /\
    drv_apart request (val extent) ctl (8 * nctl)
    ==> if val budget < val used then res = (word 3,i,m,used)
        else FST res = word 2 /\ FST(SND res) = i /\ SND(SND(SND res)) = used /\
             procedure_activation_read (FST(SND(SND res))) request 8 =
                APPEND (procedure_args st cw) [val(EL 1 st)] /\
             procedure_work_waiting (FST(SND(SND res))) ctl nctl cw (val(EL 17 st))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `bindings = procedure_linked_bindings bw original procedures request extent` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let compiled = ASSUME `procedure_compile_step catalog table original procedures st = SOME out` in
  ASSUME_TAC(REWRITE_RULE[ARITH_RULE `10 <= 17 /\ 17 < 18`]
    (SPEC `17` (CONJUNCT2(MATCH_MP PROCEDURE_COMPILE_FIELDS compiled)))) THEN
  MP_TAC(SPECL [`m:int64->byte`;`ctl:int64`;`nctl:num`;`cw:num->num`;`st:int64 list`]
    PROCEDURE_WORK_CALL_INPUT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`catalog:native_operation list`;`table:native_operation list`;`original:num`;
    `procedures:num`;`st:int64 list`;`out:int64 list`;`tail:(int64 list)list`;
    `i:num`;`bw:num->int64`;`request:int64`;`extent:int64`;`progs:num->tisa_prog`;
    `ctl:int64`;`budget:int64`;`cfr:int64`;`m:int64->byte`;`used:int64`;
    `res:int64#num#(int64->byte)#int64`;`cw:num->num`;`nctl:num`] PROCEDURE_COMPILED_REQUEST_RUN) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ASM_CASES_TAC `val(budget:int64) < val(used:int64)` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(REWRITE_RULE[drv_sem]
    (ASSUME `drv_sem progs bindings ctl budget cfr (CONS out tail) i m used res`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:tisa_state` (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "returned"))))))) THEN
  MP_TAC(SPECL [`t:tisa_state`;`k:num`;`u:tisa_state`;`0`] PROCEDURE_CALL_MARKER_WORD) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < 8`] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`procedure_call_marker`;`t:tisa_state`;`k:num`;`u:tisa_state`] TISA_RUN_STATUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "returned" MP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FST;SND] THEN
  MP_TAC(SPECL [`catalog:native_operation list`;`table:native_operation list`;`original:num`;
    `procedures:num`;`st:int64 list`;`out:int64 list`;`bw:num->int64`;`request:int64`;
    `extent:int64`;`ctl:int64`;`budget:int64`;`cfr:int64`;`m:int64->byte`;`used:int64`;
    `t:tisa_state`;`k:num`;`u:tisa_state`;`cw:num->num`;`nctl:num`] PROCEDURE_COMPILED_REQUEST_WAITING) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF]);;

let PROCEDURE_DRIVER_RETURN_READ = prove
 (`!res m cfr d plan base n.
    48 <= val cfr /\ val base + 8 * n <= 2 EXP 64 /\ val d + 64 <= 2 EXP 64 /\
    drv_apart (word_sub cfr (word 48)) 304 base (8 * n) /\ drv_apart base (8 * n) d 64 /\
    (!a. ~drv_stack cfr a ==> m a = drv_final d plan res a)
    ==> procedure_activation_read m base n = procedure_activation_read (FST(SND(SND res))) base n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `procedure_activation_read (drv_final d plan res) base n` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PROCEDURE_ACTIVATION_READ_AGREE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `a:int64`) THEN
    MATCH_MP_TAC DRV_IN_NOT_STACK THEN MAP_EVERY EXISTS_TAC [`base:int64`;`8 * n`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC PROCEDURE_ACTIVATION_READ_DRIVER_RETURN THEN ASM_REWRITE_TAC[]]);;

let PROCEDURE_WORK_WAITING_AGREE = prove
 (`!m m' ctl nctl cw dst.
    procedure_activation_read m' ctl nctl = procedure_activation_read m ctl nctl
    ==> (procedure_work_waiting m' ctl nctl cw dst <=> procedure_work_waiting m ctl nctl cw dst)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_activation_read;LIST_EQ;LENGTH_LIST_OF_SEQ] THEN
  SIMP_TAC[EL_LIST_OF_SEQ;VAL_EQ] THEN DISCH_TAC THEN ASM_SIMP_TAC[procedure_work_waiting]);;

let PROCEDURE_COMPILED_CALL_RETURN =
  let boundary = REWRITE_RULE[LET_DEF;LET_END_DEF] (SPEC_ALL PROCEDURE_COMPILED_CALL_BOUNDARY) in
  let premises = lhand(concl boundary) in
  let exposed = `val(request:int64) + 64 <= 2 EXP 64 /\ val(d:int64) + 64 <= 2 EXP 64 /\
    drv_apart (word_sub cfr (word 48)) 304 request 64 /\ drv_apart request 64 d 64 /\
    drv_apart ctl (8 * nctl) d 64 /\
    (!a. ~drv_stack cfr a ==> m' a = drv_final d plan res a)` in
  let result = `if val(budget:int64) < val(used:int64) then
      res = (word 3:int64,i:num,m:int64->byte,used)
    else FST res = word 2 /\ FST(SND res) = i /\ SND(SND(SND res)) = used /\
      procedure_activation_read m' request 7 = procedure_args st cw /\
      val(drv_word m' (procedure_control_word request 7)) = val(EL 1 st) /\
      procedure_work_waiting m' ctl nctl cw (val(EL 17 st))` in
  GEN_ALL(prove(mk_imp(mk_conj(premises,exposed),result),
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC boundary THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `val(budget:int64) < val(used:int64)` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `raw = FST(SND(SND(res:int64#num#(int64->byte)#int64)))` THEN
    SUBGOAL_THEN `procedure_activation_read m' request 8 = procedure_activation_read raw request 8 /\
                  procedure_activation_read m' ctl nctl = procedure_activation_read raw ctl nctl`
      STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "raw" THEN CONJ_TAC THEN MATCH_MP_TAC PROCEDURE_DRIVER_RETURN_READ THEN
      MAP_EVERY EXISTS_TAC [`cfr:int64`;`d:int64`;`plan:int64`] THEN
      ASM_SIMP_TAC[LT_IMP_LE;ARITH_RULE `8 * 8 = 64`];
      ALL_TAC] THEN
    MP_TAC(SPECL [`m':int64->byte`;`request:int64`;`procedure_args st cw`;`val(EL 1 (st:int64 list))`]
      PROCEDURE_REQUEST_ARGUMENTS_AND_TARGET) THEN ASM_REWRITE_TAC[PROCEDURE_ARGS_LENGTH] THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`raw:int64->byte`;`m':int64->byte`;`ctl:int64`;`nctl:num`;`cw:num->num`;
      `val(EL 17 (st:int64 list))`] PROCEDURE_WORK_WAITING_AGREE) THEN ASM_REWRITE_TAC[]));;

let procedure_linked_call_driver native_plan observation_rule =
  let driver = INST
    [`procedure_linked_bindings bw original procedures request extent`,`bw:num->int64`;
     native_plan,`stepl:(int64 list)list`] (SPEC_ALL DRV_CORRECT_FRAME) in
  let conditions,ens = dest_imp(concl driver) in
  let leaves,layout = dest_conj conditions in
  let head,args = strip_comb ens in
  let model,pre,post,frame = match args with
    | [model;pre;post;frame] -> model,pre,post,frame
    | _ -> failwith "compiled call driver contract" in
  let state,body = dest_abs post in
  let witness = find_term
    (fun tm -> is_exists tm && can (find_term ((=) `drv_sem`)) tm) body in
  let res,facts = dest_exists witness in
  let memory = mk_comb(`read memory:x86state->int64->byte`,state) in
  let observation = INST
    [`m0:int64->byte`,`m:int64->byte`;`used0:int64`,`used:int64`;`0`,`i:num`;
     memory,`m':int64->byte`;res,`res:int64#num#(int64->byte)#int64`]
    (SPEC_ALL observation_rule) in
  let premises,observed = dest_imp(concl observation) in
  let layout_facts = [`48 <= val(cfr:int64)`;`val(d:int64) + 64 <= 2 EXP 64`;
    `drv_apart (word_sub cfr (word 48)) 304 ctl (8 * nctl)`;
    `drv_apart ctl (8 * nctl) d 64`] in
  let supplied tm = fst(strip_comb tm) = `drv_sem` || vfree_in state tm || mem tm layout_facts in
  let extra = List.filter (fun tm -> not(supplied tm)) (conjuncts premises) in
  let marker = `lmc (val(EL 0 (out:int64 list))) = procedure_call_marker_mc` in
  let other_leaves = `!j. j < nl /\ ~(j = val(EL 0 (out:int64 list))) ==>
     tisa_leaf_wf (progs j) /\ tisa_leaf_spec (progs j) (lmc j) (lpc j)` in
  let post' = mk_abs(state,subst [mk_exists(res,mk_conj(facts,observed)),witness] body) in
  let goal = mk_imp(list_mk_conj(layout::marker::other_leaves::extra),
    list_mk_comb(head,[model;pre;post';frame])) in
  GEN_ALL(prove(goal,
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "layout") (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    SUBGOAL_THEN leaves (LABEL_TAC "leaves") THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_CASES_TAC `j = val(EL 0 (out:int64 list))` THENL
       [ASM_REWRITE_TAC[PROCEDURE_CALL_MARKER_LEAF_WF;PROCEDURE_CALL_MARKER_LEAF_SPEC];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC post THEN CONJ_TAC THENL
     [X_GEN_TAC state THEN BETA_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN res (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) o check (is_exists o concl)) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC res THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "layout" (REPEAT_TCL CONJUNCTS_THEN (fun th ->
        if fst(strip_comb(concl th)) = `drv_layout` then
          MAP_EVERY ASSUME_TAC(List.filter (fun fact -> mem (concl fact) layout_facts)
            (CONJUNCTS(REWRITE_RULE[drv_layout] th)))
        else ALL_TAC)) THEN
      MP_TAC observation THEN ASM_REWRITE_TAC[];
      USE_THEN "leaves" (fun th -> USE_THEN "layout" (fun layout_proof ->
        ACCEPT_TAC(MP driver (CONJ th layout_proof))))]));;

let PROCEDURE_COMPILED_CALL_BOUNDARY_X86 =
  procedure_linked_call_driver `CONS (out:int64 list) tail` PROCEDURE_COMPILED_CALL_RETURN;;

let PROCEDURE_DRIVER_PREFIX_CALL =
  let bindings = `procedure_linked_bindings bw original procedures request extent` in
  let batch = SPECL [`src:(int64 list)list`;`catalog:native_operation list`;
    `table:native_operation list`;`original:num`;`procedures:num`;
    `fn:num->int64 list->(num->num)->A->num->num#num#A#num`;
    `invoke:num->num list->A->num->num#num#A#num`;
    `R:(int64->byte)->(num->num)->A->bool`;`progs:num->tisa_prog`;bindings;
    `ctl:int64`;`budget:int64`;`cfr:int64`;`precode:(int64 list)list`]
    PROCEDURE_DRIVER_PRIMITIVE_BATCH in
  let laws = lhand(concl batch) in
  let p = `prefix_result:int64#num#(int64->byte)#int64` in
  let observed = SPECL [`i:num`;`m:int64->byte`;`cw:num->num`;`s:A`;`used:int64`;p]
    (UNDISCH batch) in
  let start,prefix = dest_conj(lhand(concl observed)) in
  let evaluation = rand(rand(concl observed)) in
  let control =
    subst [evaluation,`r:num#num#(num->num)#A#num`] `FST(SND(SND(r:num#num#(num->num)#A#num)))` in
  let boundary = REWRITE_RULE[LET_DEF;LET_END_DEF] (INST
    [`i + LENGTH(precode:(int64 list)list)`,`i:num`;
     `FST(SND(SND(prefix_result:int64#num#(int64->byte)#int64)))`,`m:int64->byte`;
     `SND(SND(SND(prefix_result:int64#num#(int64->byte)#int64)))`,`used:int64`;
     control,`cw:num->num`] (SPEC_ALL PROCEDURE_COMPILED_CALL_RETURN)) in
  let boundary_inputs,boundary_result = dest_imp(concl boundary) in
  let needed tm =
    not(mem (fst(strip_comb tm)) [`drv_sem`;`procedure_work_controls`]) in
  let extra = filter needed (conjuncts boundary_inputs) in
  let frame = `!mem cv (w:A). (R:(int64->byte)->(num->num)->A->bool) mem cv w
                              ==> procedure_work_controls mem ctl nctl cv` in
  let run = `drv_sem progs (procedure_linked_bindings bw original procedures request extent)
    ctl budget cfr (APPEND precode (CONS out tail)) i m used res` in
  let fired = `FST(prefix_result:int64#num#(int64->byte)#int64) = word 1` in
  let terminal = mk_cond(fired,boundary_result,`res = (prefix_result:int64#num#(int64->byte)#int64)`) in
  let goal = mk_imp(list_mk_conj(laws::start::frame::run::extra),
                    mk_exists(p,list_mk_conj[prefix;rand(concl observed);terminal])) in
  GEN_ALL(prove(goal,
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "laws") (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    MP_TAC(REWRITE_RULE[DRV_SEM_APPEND] (ASSUME run)) THEN
    DISCH_THEN(X_CHOOSE_THEN p (CONJUNCTS_THEN2 (LABEL_TAC "prefix") (LABEL_TAC "rest"))) THEN
    EXISTS_TAC p THEN
    USE_THEN "laws" (fun admitted -> USE_THEN "prefix" (fun executed ->
      let checked = PROVE_HYP admitted (MP observed (CONJ (ASSUME start) executed)) in
      ASSUME_TAC checked THEN
      ASSUME_TAC(MATCH_MP (ASSUME frame)
        (last(CONJUNCTS(REWRITE_RULE[procedure_driver_observes] checked)))))) THEN
    ASM_CASES_TAC fired THENL
     [REMOVE_THEN "rest" (ASSUME_TAC o REWRITE_RULE[ASSUME fired]) THEN
      MP_TAC boundary THEN ASM_REWRITE_TAC[];
      REMOVE_THEN "rest" (ASSUME_TAC o REWRITE_RULE[ASSUME(mk_neg fired)]) THEN
      ASM_REWRITE_TAC[]]));;

let PROCEDURE_DRIVER_PREFIX_CALL_X86 =
  procedure_linked_call_driver `APPEND precode (CONS (out:int64 list) tail)`
    PROCEDURE_DRIVER_PREFIX_CALL;;

let PROCEDURE_CAPTURED_PREFIX_ENTERS = prove
 (`!call_tag fn invoke P b cap src st suffix i cw args clauses stack (s:A) used R raw m' request.
    let r = procedure_eval_exec call_tag fn invoke b src i cw s used in
    let cv = FST(SND(SND r)) in
    ALL (\step. val(EL 0 step) < call_tag) src /\
    procedure_driver_observes R raw r /\ FST raw = word 1 /\ val(EL 0 st) = call_tag /\
    val(drv_word m' (procedure_control_word request 7)) = val(EL 1 st) /\
    procedure_activation_read m' request 7 = procedure_args st cv
    ==> procedure_controller_path call_tag fn P b cap
      (ProcedureRun (ProcedureWorkFrame (APPEND src (CONS st suffix)) i cw args clauses),stack,s,used)
      (ProcedureEnter (val(drv_word m' (procedure_control_word request 7)))
         (procedure_activation_read m' request 7),
       CONS (ProcedureWorkFrame (CONS st suffix) (FST(SND raw)) cv args clauses) stack,
       FST(SND(SND(SND r))),val(SND(SND(SND raw))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `evaluated = procedure_eval_exec call_tag fn invoke b src i cw (s:A) used` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[procedure_driver_observes]
    (ASSUME `procedure_driver_observes R raw (evaluated:num#num#(num->num)#A#num)`)) THEN
  SUBGOAL_THEN `FST(evaluated:num#num#(num->num)#A#num) = 1` ASSUME_TAC THENL
   [(let returned = CONV_RULE WORD_REDUCE_CONV (AP_TERM `val:int64->num`
      (ASSUME `FST(raw:int64#num#(int64->byte)#int64) = word 1`)) in
    let logical = ASSUME `val(FST(raw:int64#num#(int64->byte)#int64)) =
        FST(evaluated:num#num#(num->num)#A#num)` in
    ACCEPT_TAC(TRANS (SYM logical) returned));
    ALL_TAC] THEN
  SUBGOAL_THEN `(evaluated:num#num#(num->num)#A#num) =
      (1,FST(SND evaluated),FST(SND(SND evaluated)),FST(SND(SND(SND evaluated))),SND(SND(SND(SND evaluated))))`
    (LABEL_TAC "complete") THENL
   [REWRITE_TAC[GSYM(ASSUME `FST(evaluated:num#num#(num->num)#A#num) = 1`);PAIR];
    ALL_TAC] THEN
  REMOVE_THEN "complete" (fun full ->
    let complete = TRANS
      (ASSUME `procedure_eval_exec call_tag fn invoke b src i cw (s:A) used = evaluated`) full in
    let enter = ISPECL [`src:(int64 list)list`;`call_tag:num`;
      `fn:num->int64 list->(num->num)->A->num->num#num#A#num`;
      `invoke:num->num list->A->num->num#num#A#num`;`P:(((int64 list)list)list)list`;
      `b:num`;`cap:num`;`st:int64 list`;`suffix:(int64 list)list`;`i:num`;
      `cw:num->num`;`args:num list`;`clauses:((int64 list)list)list`;
      `stack:procedure_work_frame list`;`s:A`;`used:num`;
      `FST(SND(evaluated:num#num#(num->num)#A#num))`;
      `FST(SND(SND(evaluated:num#num#(num->num)#A#num)))`;
      `FST(SND(SND(SND(evaluated:num#num#(num->num)#A#num))))`;
      `SND(SND(SND(SND(evaluated:num#num#(num->num)#A#num))))`] PROCEDURE_CONTROLLER_BATCH_CALL in
    MP_TAC(MP enter (end_itlist CONJ
      [ASSUME `ALL (\step. val(EL 0 step) < call_tag) (src:(int64 list)list)`;
       complete;
       ASSUME `val(EL 0 (st:int64 list)) = call_tag`]))) THEN
  ASM_REWRITE_TAC[]);;
