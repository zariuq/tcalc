(* The driver can run a consecutive prefix of primitive steps in one call. *)
needs "native/procedures/procedure_controller_runs.ml";;

let PROCEDURE_CONTROLLER_PRIMITIVE_BATCH = prove
 (`!prefix call_tag fn invoke P b cap suffix i cw args clauses stack (s:A) used.
    ALL (\st. val(EL 0 st) < call_tag) prefix ==>
    let r = procedure_eval_exec call_tag fn invoke b prefix i cw s used in
    let k = FST r in
    let next_cw = FST(SND(SND r)) in
    let phase =
      if k = 1 then ProcedureRun (ProcedureWorkFrame suffix (FST(SND r)) next_cw args clauses)
      else if k = 0 then procedure_controller_choose clauses args
      else ProcedureReturn k (next_cw 7) in
    procedure_controller_path call_tag fn P b cap
      (ProcedureRun (ProcedureWorkFrame (APPEND prefix suffix) i cw args clauses),stack,s,used)
      (phase,stack,FST(SND(SND(SND r))),SND(SND(SND(SND r))))`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[ALL;APPEND;LET_DEF;LET_END_DEF;procedure_eval_exec;FST;SND] THEN
    MATCH_ACCEPT_TAC(CONJUNCT1 procedure_controller_path_RULES);
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;APPEND;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  ABBREV_TAC `u = (fn:num->int64 list->(num->num)->A->num->num#num#A#num) b h cw s used` THEN
  ASM_SIMP_TAC[procedure_eval_exec;LET_DEF;LET_END_DEF;
    ARITH_RULE `(n:num) < c ==> ~(c < n) /\ ~(n = c)`] THEN
  ASM_CASES_TAC `FST(u:num#num#A#num) = 1` THEN ASM_REWRITE_TAC[FST;SND] THENL
   [PROCEDURE_CONTROLLER_TAKE_STEP_TAC
     `(ProcedureRun (ProcedureWorkFrame (APPEND t suffix) (i+1)
        (procedure_set cw (val(EL 17 (h:int64 list))) (FST(SND(u:num#num#A#num)))) args clauses),
        stack:procedure_work_frame list,FST(SND(SND u)):A,SND(SND(SND u)))` THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[];
    PROCEDURE_CONTROLLER_FINISH_TAC]);;

let PROCEDURE_CONTROLLER_BATCH_CALL = prove
 (`!prefix call_tag fn invoke P b cap st suffix i cw args clauses stack (s:A) used j cv s1 used1.
    ALL (\step. val(EL 0 step) < call_tag) prefix /\
    procedure_eval_exec call_tag fn invoke b prefix i cw s used = (1,j,cv,s1,used1) /\
    val(EL 0 st) = call_tag
    ==> procedure_controller_path call_tag fn P b cap
      (ProcedureRun (ProcedureWorkFrame (APPEND prefix (CONS st suffix)) i cw args clauses),stack,s,used)
      (ProcedureEnter (val(EL 1 st)) (procedure_args st cv),
       CONS (ProcedureWorkFrame (CONS st suffix) j cv args clauses) stack,s1,used1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC PROCEDURE_CONTROLLER_PATH_JOIN THEN
  EXISTS_TAC `(ProcedureRun (ProcedureWorkFrame (CONS st suffix) j cv args clauses),
    stack:procedure_work_frame list,s1:A,used1:num)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`prefix:(int64 list)list`;`call_tag:num`;
      `fn:num->int64 list->(num->num)->A->num->num#num#A#num`;
      `invoke:num->num list->A->num->num#num#A#num`;`P:(((int64 list)list)list)list`;
      `b:num`;`cap:num`;`CONS (st:int64 list) suffix`;`i:num`;`cw:num->num`;
      `args:num list`;`clauses:((int64 list)list)list`;`stack:procedure_work_frame list`;
      `s:A`;`used:num`] PROCEDURE_CONTROLLER_PRIMITIVE_BATCH) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;FST;SND;ARITH_EQ];
    MATCH_MP_TAC PROCEDURE_CONTROLLER_PATH_ONE THEN
    ASM_REWRITE_TAC[procedure_controller_edge;procedure_controller_step;FST;SND;LT_REFL]]);;

let PROCEDURE_CONTROLLER_BATCH_FINISH = prove
 (`!clause_steps call_tag fn invoke P b cap i cw args clauses stack (s:A) used j cv s1 used1.
    ALL (\step. val(EL 0 step) < call_tag) clause_steps /\
    procedure_eval_exec call_tag fn invoke b clause_steps i cw s used = (1,j,cv,s1,used1)
    ==> procedure_controller_path call_tag fn P b cap
      (ProcedureRun (ProcedureWorkFrame clause_steps i cw args clauses),stack,s,used)
      (ProcedureReturn 1 (cv 7),stack,s1,used1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC PROCEDURE_CONTROLLER_PATH_JOIN THEN
  EXISTS_TAC `(ProcedureRun (ProcedureWorkFrame [] j cv args clauses),
    stack:procedure_work_frame list,s1:A,used1:num)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`clause_steps:(int64 list)list`;`call_tag:num`;
      `fn:num->int64 list->(num->num)->A->num->num#num#A#num`;
      `invoke:num->num list->A->num->num#num#A#num`;`P:(((int64 list)list)list)list`;
      `b:num`;`cap:num`;`[]:(int64 list)list`;`i:num`;`cw:num->num`;
      `args:num list`;`clauses:((int64 list)list)list`;`stack:procedure_work_frame list`;
      `s:A`;`used:num`] PROCEDURE_CONTROLLER_PRIMITIVE_BATCH) THEN
    ASM_REWRITE_TAC[APPEND_NIL;LET_DEF;LET_END_DEF;FST;SND;ARITH_EQ];
    MATCH_MP_TAC PROCEDURE_CONTROLLER_PATH_ONE THEN
    REWRITE_TAC[procedure_controller_edge;procedure_controller_step;FST;SND]]);;
