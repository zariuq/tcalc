(* Program-relative views of the existing controller's activation frames. *)
needs "native/procedures/procedure_controller.ml";;

let procedure_suffix = new_recursive_definition num_RECURSION
 `(procedure_suffix 0 (xs:A list) = xs) /\
  (procedure_suffix (SUC n) xs =
    if xs = [] then [] else procedure_suffix n (TL xs))`;;

let PROCEDURE_SUFFIX_END = prove
 (`!xs:A list. procedure_suffix (LENGTH xs) xs = []`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[procedure_suffix;LENGTH;TL;NOT_CONS_NIL]);;

let PROCEDURE_SUFFIX_STEP = prove
 (`!i. !xs:A list. i < LENGTH xs ==>
    procedure_suffix i xs = CONS (EL i xs) (procedure_suffix (SUC i) xs)`,
  INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[procedure_suffix;LENGTH;EL;HD;TL;LT_SUC;LT_0;
    CONJUNCT1 LT;NOT_CONS_NIL]);;

let procedure_cursor_valid = new_definition
 `procedure_cursor_valid (program:(((int64 list)list)list)list) pid clause position <=>
    pid < LENGTH program /\ clause < LENGTH(EL pid program) /\
    position <= LENGTH(EL clause (EL pid program))`;;

let procedure_cursor_frame = new_definition
 `procedure_cursor_frame (program:(((int64 list)list)list)list) pid clause position cw args =
    ProcedureWorkFrame
      (procedure_suffix position (EL clause (EL pid program))) position cw args
      (procedure_suffix (SUC clause) (EL pid program))`;;

let PROCEDURE_CURSOR_NEXT_VALID = prove
 (`!program pid clause position.
    procedure_cursor_valid program pid clause position /\
    position < LENGTH(EL clause (EL pid program)) ==>
    procedure_cursor_valid program pid clause (SUC position)`,
  REWRITE_TAC[procedure_cursor_valid] THEN ARITH_TAC);;

let PROCEDURE_CURSOR_RETRY_VALID = prove
 (`!program pid clause position.
    procedure_cursor_valid program pid clause position /\
    SUC clause < LENGTH(EL pid program) ==>
    procedure_cursor_valid program pid (SUC clause) 0`,
  REWRITE_TAC[procedure_cursor_valid] THEN ARITH_TAC);;

let PROCEDURE_CURSOR_FRAME_CONS = prove
 (`!program pid clause position cw args.
    position < LENGTH(EL clause (EL pid program)) ==>
    procedure_cursor_frame program pid clause position cw args =
      ProcedureWorkFrame
        (CONS (EL position (EL clause (EL pid program)))
          (procedure_suffix (SUC position) (EL clause (EL pid program))))
        position cw args (procedure_suffix (SUC clause) (EL pid program))`,
  SIMP_TAC[procedure_cursor_frame;PROCEDURE_SUFFIX_STEP]);;

let PROCEDURE_CURSOR_CHOOSE = prove
 (`!program pid clause args.
    clause < LENGTH(EL pid program) ==>
    procedure_controller_choose (procedure_suffix clause (EL pid program)) args =
      ProcedureRun (procedure_cursor_frame program pid clause 0 (procedure_frame args) args)`,
  SIMP_TAC[PROCEDURE_SUFFIX_STEP;procedure_controller_choose;
    procedure_cursor_frame;procedure_suffix]);;

let PROCEDURE_CURSOR_CHOOSE_END = prove
 (`!program pid args.
    procedure_controller_choose
      (procedure_suffix (LENGTH(EL pid program)) (EL pid program)) args =
    ProcedureReturn 3 0`,
  REWRITE_TAC[PROCEDURE_SUFFIX_END;procedure_controller_choose]);;

let PROCEDURE_CURSOR_AFTER_FIRED = prove
 (`!program pid clause position cw args pay.
    position < LENGTH(EL clause (EL pid program)) ==>
    procedure_controller_after (procedure_cursor_frame program pid clause position cw args) 1 pay =
      ProcedureRun (procedure_cursor_frame program pid clause (SUC position)
        (procedure_set cw (val(EL 17 (EL position (EL clause (EL pid program))))) pay) args)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[PROCEDURE_CURSOR_FRAME_CONS;procedure_controller_after;
    LET_DEF;LET_END_DEF;ARITH_EQ] THEN
  REWRITE_TAC[procedure_cursor_frame;ADD1]);;

let PROCEDURE_CURSOR_AFTER_REFUSED = prove
 (`!program pid clause position cw args pay.
    procedure_cursor_valid program pid clause position /\
    position < LENGTH(EL clause (EL pid program)) ==>
    procedure_controller_after (procedure_cursor_frame program pid clause position cw args) 0 pay =
      if SUC clause < LENGTH(EL pid program)
      then ProcedureRun (procedure_cursor_frame program pid (SUC clause) 0 (procedure_frame args) args)
      else ProcedureReturn 3 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PROCEDURE_CURSOR_FRAME_CONS;procedure_controller_after;
    LET_DEF;LET_END_DEF;ARITH_EQ] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[PROCEDURE_CURSOR_CHOOSE] THEN
  SUBGOAL_THEN `SUC clause = LENGTH(EL pid (program:(((int64 list)list)list)list))` SUBST1_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[procedure_cursor_valid]) THEN ASM_ARITH_TAC;
    REWRITE_TAC[PROCEDURE_CURSOR_CHOOSE_END]]);;

let PROCEDURE_CURSOR_AFTER_OTHER = prove
 (`!program pid clause position cw args k pay.
    position < LENGTH(EL clause (EL pid program)) /\ ~(k = 0) /\ ~(k = 1) ==>
    procedure_controller_after (procedure_cursor_frame program pid clause position cw args) k pay =
      ProcedureReturn k ((procedure_set cw (val(EL 17 (EL position (EL clause (EL pid program))))) pay) 7)`,
  SIMP_TAC[PROCEDURE_CURSOR_FRAME_CONS;procedure_controller_after;LET_DEF;LET_END_DEF]);;

let PROCEDURE_CURSOR_EMPTY_STEP = prove
 (`!program pid clause position cw args call_tag fn b cap stack (s:A) used.
    position = LENGTH(EL clause (EL pid program)) ==>
    procedure_controller_step call_tag fn program b cap
      (ProcedureRun (procedure_cursor_frame program pid clause position cw args)) stack s used =
    SOME(ProcedureReturn 1 (cw 7),stack,s,used)`,
  SIMP_TAC[procedure_cursor_frame;PROCEDURE_SUFFIX_END;procedure_controller_step]);;

let procedure_cursor_example_step = new_definition
 `procedure_cursor_example_step = MAP (word:num->int64)
    [0;0;0;0;0;0;0;0;0;0;8;9;10;11;12;13;14;7]`;;

let PROCEDURE_CURSOR_INHABITED = prove
 (`procedure_cursor_valid [[[procedure_cursor_example_step];[procedure_cursor_example_step]]] 0 0 0 /\
   procedure_cursor_valid [[[procedure_cursor_example_step];[procedure_cursor_example_step]]] 0 0 (SUC 0) /\
   procedure_cursor_valid [[[procedure_cursor_example_step];[procedure_cursor_example_step]]] 0 (SUC 0) 0 /\
   procedure_controller_after
     (procedure_cursor_frame [[[procedure_cursor_example_step];[procedure_cursor_example_step]]]
       0 0 0 (procedure_frame [1;2;3;4;5;6;7]) [1;2;3;4;5;6;7]) 0 9 =
     ProcedureRun (procedure_cursor_frame [[[procedure_cursor_example_step];[procedure_cursor_example_step]]]
       0 (SUC 0) 0 (procedure_frame [1;2;3;4;5;6;7]) [1;2;3;4;5;6;7])`,
  REWRITE_TAC[procedure_cursor_valid;procedure_cursor_frame;procedure_suffix;
    procedure_controller_after;procedure_controller_choose;LENGTH;NOT_CONS_NIL;
    EL;HD;TL;LET_DEF;LET_END_DEF;ARITH_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[procedure_suffix;TL;procedure_controller_after;procedure_controller_choose;
    NOT_CONS_NIL;LET_DEF;LET_END_DEF] THEN CONV_TAC NUM_REDUCE_CONV);;

let PROCEDURE_CURSOR_BAD_INDEX_CONTROL = prove
 (`~procedure_cursor_valid [[[]]] 1 0 0 /\
   ~procedure_cursor_valid [[[]]] 0 1 0 /\
   ~procedure_cursor_valid [[[]]] 0 0 1`,
  REWRITE_TAC[procedure_cursor_valid;LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let procedure_cursor_theorems =
 ["PROCEDURE_SUFFIX_END",PROCEDURE_SUFFIX_END;
  "PROCEDURE_SUFFIX_STEP",PROCEDURE_SUFFIX_STEP;
  "PROCEDURE_CURSOR_NEXT_VALID",PROCEDURE_CURSOR_NEXT_VALID;
  "PROCEDURE_CURSOR_RETRY_VALID",PROCEDURE_CURSOR_RETRY_VALID;
  "PROCEDURE_CURSOR_FRAME_CONS",PROCEDURE_CURSOR_FRAME_CONS;
  "PROCEDURE_CURSOR_CHOOSE",PROCEDURE_CURSOR_CHOOSE;
  "PROCEDURE_CURSOR_CHOOSE_END",PROCEDURE_CURSOR_CHOOSE_END;
  "PROCEDURE_CURSOR_AFTER_FIRED",PROCEDURE_CURSOR_AFTER_FIRED;
  "PROCEDURE_CURSOR_AFTER_REFUSED",PROCEDURE_CURSOR_AFTER_REFUSED;
  "PROCEDURE_CURSOR_AFTER_OTHER",PROCEDURE_CURSOR_AFTER_OTHER;
  "PROCEDURE_CURSOR_EMPTY_STEP",PROCEDURE_CURSOR_EMPTY_STEP;
  "PROCEDURE_CURSOR_INHABITED",PROCEDURE_CURSOR_INHABITED;
  "PROCEDURE_CURSOR_BAD_INDEX_CONTROL",PROCEDURE_CURSOR_BAD_INDEX_CONTROL];;
