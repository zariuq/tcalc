(* Compile the table at the same procedure, clause and step indices used by the controller. *)
needs "native/procedures/procedure_step_compile.ml";;
needs "native/procedures/procedure_control_count.ml";;

let procedure_compile_cons = define
 `(procedure_compile_cons NONE (rest:(A list)option) = NONE) /\
  (procedure_compile_cons (SOME (head:A)) NONE = NONE) /\
  (procedure_compile_cons (SOME (head:A)) (SOME tail) = SOME(CONS head tail))`;;

let procedure_compile_list = define
 `(procedure_compile_list (compile:A->B option) [] = SOME([]:B list)) /\
  (procedure_compile_list compile (CONS head tail) =
    procedure_compile_cons (compile head) (procedure_compile_list compile tail))`;;

let PROCEDURE_COMPILE_LIST_CONS = prove
 (`!compile head tail emitted.
     procedure_compile_list (compile:A->B option) (CONS head tail) = SOME emitted <=>
     ?first rest. compile head = SOME first /\ procedure_compile_list compile tail = SOME rest /\
                  emitted = CONS first rest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_compile_list] THEN
  STRUCT_CASES_TAC(ISPEC `(compile:A->B option) head` (cases "option")) THEN
  STRUCT_CASES_TAC(ISPEC `procedure_compile_list (compile:A->B option) tail` (cases "option")) THEN
  REWRITE_TAC[procedure_compile_cons;option_DISTINCT;option_INJ] THEN MESON_TAC[]);;

let PROCEDURE_COMPILE_LIST_FIELDS = prove
 (`!compile source emitted. procedure_compile_list (compile:A->B option) source = SOME emitted
     ==> LENGTH emitted = LENGTH source /\
         (!i. i < LENGTH source ==> compile (EL i source) = SOME(EL i emitted))`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN X_GEN_TAC `emitted:B list` THENL
   [REWRITE_TAC[procedure_compile_list;option_INJ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[LENGTH;CONJUNCT1 LT];
    REWRITE_TAC[PROCEDURE_COMPILE_LIST_CONS] THEN
    DISCH_THEN(X_CHOOSE_THEN `first:B` (X_CHOOSE_THEN `rest:B list`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    let tail = ASSUME `procedure_compile_list (compile:A->B option) (t:A list) = SOME(rest:B list)` in
    FIRST_ASSUM(fun ih -> STRIP_ASSUME_TAC(MP (SPEC `rest:B list` ih) tail)) THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[LENGTH];
      INDUCT_TAC THEN ASM_SIMP_TAC[LENGTH;EL;HD;TL;LT_SUC;LT_0]]]);;

let PROCEDURE_COMPILE_LIST_REJECTS = prove
 (`!compile source. procedure_compile_list (compile:A->B option) source = NONE <=>
                  EX (\x. compile x = NONE) source`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[procedure_compile_list;EX;option_DISTINCT];
    FIRST_ASSUM MP_TAC THEN REWRITE_TAC[procedure_compile_list;EX] THEN
    STRUCT_CASES_TAC(ISPEC `(compile:A->B option) h` (cases "option")) THEN
    STRUCT_CASES_TAC(ISPEC `procedure_compile_list (compile:A->B option) t` (cases "option")) THEN
    REWRITE_TAC[procedure_compile_cons;option_DISTINCT]]);;

let procedure_compile_program = new_definition
 `procedure_compile_program catalog table original source =
    procedure_compile_list (procedure_compile_list (procedure_compile_list
      (procedure_compile_step catalog table original (LENGTH source)))) source`;;

let PROCEDURE_COMPILE_PROGRAM_FIELDS = prove
 (`!catalog table original source emitted.
     procedure_compile_program catalog table original source = SOME emitted
     ==> LENGTH emitted = LENGTH source /\
         (!pid. pid < LENGTH source
           ==> LENGTH(EL pid emitted) = LENGTH(EL pid source) /\
               (!clause. clause < LENGTH(EL pid source)
                 ==> LENGTH(EL clause (EL pid emitted)) = LENGTH(EL clause (EL pid source)) /\
                     (!position. position < LENGTH(EL clause (EL pid source))
                       ==> procedure_compile_step catalog table original (LENGTH source)
                             (EL position (EL clause (EL pid source))) =
                           SOME(EL position (EL clause (EL pid emitted))))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_compile_program] THEN DISCH_THEN(fun compiled ->
    let procedures = MATCH_MP PROCEDURE_COMPILE_LIST_FIELDS compiled in
    CONJ_TAC THENL [ACCEPT_TAC(CONJUNCT1 procedures);ALL_TAC] THEN
    X_GEN_TAC `pid:num` THEN DISCH_THEN(fun pid ->
      let procedure = MP (SPEC `pid:num` (CONJUNCT2 procedures)) pid in
      let clauses = MATCH_MP PROCEDURE_COMPILE_LIST_FIELDS procedure in
      CONJ_TAC THENL [ACCEPT_TAC(CONJUNCT1 clauses);ALL_TAC] THEN
      X_GEN_TAC `clause:num` THEN DISCH_THEN(fun clause ->
        let selected = MP (SPEC `clause:num` (CONJUNCT2 clauses)) clause in
        ACCEPT_TAC(MATCH_MP PROCEDURE_COMPILE_LIST_FIELDS selected)))));;

let PROCEDURE_COMPILE_PROGRAM_REJECTS = prove
 (`!catalog table original source.
     procedure_compile_program catalog table original source = NONE <=>
     EX (EX (EX (\st. procedure_compile_step catalog table original (LENGTH source) st = NONE))) source`,
  REWRITE_TAC[procedure_compile_program;PROCEDURE_COMPILE_LIST_REJECTS;ETA_AX]);;

let PROCEDURE_COMPILE_LIST_MAX = prove
 (`!compile (measure:A->num) (measure':B->num) source emitted.
     procedure_compile_list compile source = SOME emitted /\
     (!x y. compile x = SOME y ==> measure' y = measure x)
     ==> ITLIST (\y n. MAX (measure' y) n) emitted 15 =
         ITLIST (\x n. MAX (measure x) n) source 15`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN X_GEN_TAC `emitted:B list` THENL
   [REWRITE_TAC[procedure_compile_list;option_INJ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN REWRITE_TAC[ITLIST];
    REWRITE_TAC[PROCEDURE_COMPILE_LIST_CONS] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `first:B` (X_CHOOSE_THEN `rest:B list`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) ASSUME_TAC) THEN
    SUBGOAL_THEN `(measure':B->num) first = (measure:A->num) h` ASSUME_TAC THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN
     `ITLIST (\y n. MAX ((measure':B->num) y) n) (rest:B list) 15 =
      ITLIST (\x n. MAX ((measure:A->num) x) n) (t:A list) 15` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o SPEC `rest:B list`) THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[ITLIST]]]);;

let PROCEDURE_COMPILE_STEP_CONTROL_COUNT = prove
 (`!catalog table original procedures st emitted.
     procedure_compile_step catalog table original procedures st = SOME emitted
     ==> procedure_step_control_count emitted = procedure_step_control_count st`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun admitted ->
    let fields = CONJUNCT2(MATCH_MP PROCEDURE_COMPILE_FIELDS admitted) in
    let control j =
      let field = SPEC (mk_small_numeral j) fields in
      MP field (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl field)))) in
    REWRITE_TAC([procedure_step_control_count;procedure_control_indices;ITLIST] @
                map control [10;11;12;13;14;15;16;17])));;

let PROCEDURE_COMPILE_PROGRAM_CONTROL_COUNT = prove
 (`!catalog table original source emitted.
     procedure_compile_program catalog table original source = SOME emitted
     ==> procedure_program_control_count emitted = procedure_program_control_count source`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_compile_program;procedure_program_control_count] THEN
  DISCH_TAC THEN
  let step = `procedure_compile_step catalog table original
               (LENGTH(source:(((int64 list)list)list)list))` in
  let list_compile f = mk_icomb(`procedure_compile_list`,f) in
  let fold compiler count =
    MATCH_MP_TAC(ISPECL [compiler;count;count] PROCEDURE_COMPILE_LIST_MAX) THEN ASM_REWRITE_TAC[] in
  fold (list_compile(list_compile step)) `procedure_body_control_count` THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[procedure_body_control_count] THEN
  fold (list_compile step) `procedure_plan_control_count` THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[procedure_plan_control_count] THEN
  fold step `procedure_step_control_count` THEN
  REPEAT GEN_TAC THEN DISCH_THEN(ACCEPT_TAC o MATCH_MP PROCEDURE_COMPILE_STEP_CONTROL_COUNT));;
