(* Publication by the call marker can write the pending result slot.
   Resumption overwrites that slot with the callee's actual result. *)
needs "native/procedures/procedure_controller.ml";;

let procedure_suspended_frame = new_definition
 `procedure_suspended_frame actual suspended <=>
    ?st tail position current saved args clauses.
      actual = ProcedureWorkFrame (CONS st tail) position current args clauses /\
      suspended = ProcedureWorkFrame (CONS st tail) position saved args clauses /\
      !j. ~(j = val(EL 17 st)) ==> current j = saved j`;;

let PROCEDURE_SUSPENDED_FRAME_YIELD = prove
 (`!st tail position cw args clauses temporary.
    procedure_suspended_frame
      (ProcedureWorkFrame (CONS st tail) position (procedure_set cw (val(EL 17 st)) temporary)
        args clauses)
      (ProcedureWorkFrame (CONS st tail) position cw args clauses)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_suspended_frame] THEN
  MAP_EVERY EXISTS_TAC [`st:int64 list`;`tail:(int64 list)list`;`position:num`;
    `procedure_set cw (val(EL 17 (st:int64 list))) temporary`;`cw:num->num`;`args:num list`;
    `clauses:((int64 list)list)list`] THEN SIMP_TAC[procedure_set]);;

let PROCEDURE_SUSPENDED_FRAME_RESUME = prove
 (`!actual suspended k pay. procedure_suspended_frame actual suspended
    ==> procedure_controller_after actual k pay = procedure_controller_after suspended k pay`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_suspended_frame] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:int64 list` (X_CHOOSE_THEN `tail:(int64 list)list`
    (X_CHOOSE_THEN `position:num` (X_CHOOSE_THEN `current:num->num`
     (X_CHOOSE_THEN `saved:num->num` (X_CHOOSE_THEN `args:num list`
      (X_CHOOSE_THEN `clauses:((int64 list)list)list`
       (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))))))) THEN
  SUBGOAL_THEN `procedure_set current (val(EL 17 (st:int64 list))) pay =
                procedure_set saved (val(EL 17 st)) pay` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;procedure_set] THEN X_GEN_TAC `j:num` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[procedure_controller_after;LET_DEF;LET_END_DEF]]);;

let PROCEDURE_SUSPENDED_FRAME_WRONG_SLOT = prove
 (`!st tail position current saved args clauses j.
    ~(j = val(EL 17 st)) /\ ~(current j = saved j)
    ==> ~procedure_suspended_frame (ProcedureWorkFrame (CONS st tail) position current args clauses)
          (ProcedureWorkFrame (CONS st tail) position saved args clauses)`,
  REWRITE_TAC[procedure_suspended_frame;injectivity "procedure_work_frame";CONS_11] THEN
  MESON_TAC[]);;
