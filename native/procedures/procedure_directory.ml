(* Relative spans for the procedures and clauses of one packed plan. *)
needs "native/procedures/procedure_cursor.ml";;
needs "native/procedures/procedure_program_compile.ml";;

let procedure_pack_rows = define
 `(procedure_pack_rows base ([]:(A list)list) = ([],[])) /\
  (procedure_pack_rows base (CONS head tail) =
    let rest = procedure_pack_rows (base + LENGTH head) tail in
    (CONS (base,LENGTH head) (FST rest), APPEND head (SND rest)))`;;

let PROCEDURE_PACK_ROWS = prove
 (`!(blocks:(A list)list) base.
    let rows = FST(procedure_pack_rows base blocks) in
    let data = SND(procedure_pack_rows base blocks) in
    LENGTH rows = LENGTH blocks /\
    (!i. i < LENGTH blocks ==>
       let start = FST(EL i rows) in
       let count = SND(EL i rows) in
       base <= start /\ start - base + count <= LENGTH data /\ count = LENGTH(EL i blocks) /\
       (!j. j < count ==> EL (start - base + j) data = EL j (EL i blocks)))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[procedure_pack_rows;LET_DEF;LET_END_DEF;LENGTH;FST;SND;CONJUNCT1 LT];
    ALL_TAC] THEN
  X_GEN_TAC `base:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `base + LENGTH(h:A list)`) THEN
  REWRITE_TAC[procedure_pack_rows;LET_DEF;LET_END_DEF;LENGTH;LENGTH_APPEND;FST;SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tail")) THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN MP_TAC(SPEC `i:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `k:num` SUBST1_TAC)) THENL
   [REWRITE_TAC[EL;HD;FST;SND;ADD_CLAUSES;SUB_REFL;LE_REFL;LT_0;LE_ADD] THEN
    SIMP_TAC[EL_APPEND];
    REWRITE_TAC[LT_SUC;EL;TL] THEN DISCH_TAC] THEN
  REMOVE_THEN "tail" (MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `span = EL k (FST(procedure_pack_rows (base + LENGTH(h:A list)) (t:(A list)list)))` THEN
  ABBREV_TAC `flat = SND(procedure_pack_rows (base + LENGTH(h:A list)) (t:(A list)list))` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `FST(span:num#num) - base = LENGTH(h:A list) + (FST span - (base + LENGTH h))`
    ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(ASM_ARITH_TAC THEN NO_TAC) THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EL_APPEND;ARITH_RULE `~((n + i) + j < n) /\ ((n + i) + j) - n = i + j`]);;

let procedure_program_directory = new_definition
 `procedure_program_directory (program:(((int64 list)list)list)list) =
    let procedures = procedure_pack_rows 0 program in
    let clauses = procedure_pack_rows 0 (SND procedures) in
    (FST procedures,FST clauses,SND clauses)`;;

let procedure_directory_lookup = new_definition
 `procedure_directory_lookup (dir:(num#num)list#(num#num)list#(int64 list)list) pid clause position =
    let procedures = FST dir in
    let clauses = FST(SND dir) in
    let steps = SND(SND dir) in
    if pid < LENGTH procedures then
      let p = EL pid procedures in
      let i = FST p + clause in
      if clause < SND p /\ i < LENGTH clauses then
        let c = EL i clauses in
        if position <= SND c /\ FST c + SND c <= LENGTH steps
        then SOME(FST c + position,FST c + SND c) else NONE
      else NONE
    else NONE`;;

let PROCEDURE_DIRECTORY_LOOKUP = prove
 (`!program pid clause position.
    let dir = procedure_program_directory program in
    let steps = SND(SND dir) in
    let found = procedure_directory_lookup dir pid clause position in
    if procedure_cursor_valid program pid clause position then
      ?start finish. found = SOME(start,finish) /\ finish <= LENGTH steps /\
        finish - start = LENGTH(EL clause (EL pid program)) - position /\
        (!j. j < finish - start ==> EL (start + j) steps =
              EL (position + j) (EL clause (EL pid program)))
    else found = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;procedure_program_directory;
    procedure_directory_lookup;procedure_cursor_valid;FST;SND] THEN
  ABBREV_TAC `p = procedure_pack_rows 0 (program:(((int64 list)list)list)list)` THEN
  ABBREV_TAC `c = procedure_pack_rows 0 (SND(p:(num#num)list#((int64 list)list)list))` THEN
  MP_TAC(ISPECL [`program:(((int64 list)list)list)list`;`0`] PROCEDURE_PACK_ROWS) THEN
  MP_TAC(ISPECL [`SND(p:(num#num)list#((int64 list)list)list)`;`0`] PROCEDURE_PACK_ROWS) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;LE_0;SUB_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "clauses")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "procedures")) THEN
  ASM_CASES_TAC `(pid:num) < LENGTH(program:(((int64 list)list)list)list)` THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "procedures" (MP_TAC o SPEC `pid:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC `(clause:num) < LENGTH(EL (pid:num) (program:(((int64 list)list)list)list))` THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `i = FST(EL (pid:num) (FST(p:(num#num)list#((int64 list)list)list))) + clause` THEN
  SUBGOAL_THEN `(i:num) < LENGTH(SND(p:(num#num)list#((int64 list)list)list))` ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `EL (i:num) (SND(p:(num#num)list#((int64 list)list)list)) = EL clause (EL pid program)`
    ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REMOVE_THEN "clauses" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(position:num) <= LENGTH(EL clause (EL pid (program:(((int64 list)list)list)list)))` THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `span = EL (i:num) (FST(c:(num#num)list#(int64 list)list))` THEN
  MAP_EVERY EXISTS_TAC [`FST(span:num#num) + position`;`FST(span:num#num) + SND span`] THEN
  SUBGOAL_THEN `(FST(span:num#num) + SND span) - (FST span + position) = SND span - position`
    SUBST1_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `(n + i) + j = n + (i + j)`] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let PROCEDURE_DIRECTORY_BYTE_SPAN = prove
 (`!first count bytes. bytes < 2 EXP 64 ==>
    (first <= 128102389400760775 /\ count <= 128102389400760775 - first /\
     144 * (first + count) <= bytes <=> 144 * (first + count) <= bytes)`,
  ARITH_TAC);;

let PROCEDURE_COMPILED_DIRECTORY_LOOKUP = prove
 (`!catalog table original source emitted pid clause position.
    procedure_compile_program catalog table original source = SOME emitted ==>
    let dir = procedure_program_directory emitted in
    let steps = SND(SND dir) in
    let found = procedure_directory_lookup dir pid clause position in
    if procedure_cursor_valid source pid clause position then
      ?start finish. found = SOME(start,finish) /\ finish <= LENGTH steps /\
        finish - start = LENGTH(EL clause (EL pid source)) - position /\
        (!j. j < finish - start ==> procedure_compile_step catalog table original (LENGTH source)
            (EL (position + j) (EL clause (EL pid source))) = SOME(EL (start + j) steps))
    else found = NONE`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let compiled = MATCH_MP PROCEDURE_COMPILE_PROGRAM_FIELDS th in
    ASSUME_TAC(CONJUNCT1 compiled) THEN LABEL_TAC "compiled" (CONJUNCT2 compiled)) THEN
  MP_TAC(SPECL [`emitted:(((int64 list)list)list)list`;`pid:num`;`clause:num`;`position:num`]
    PROCEDURE_DIRECTORY_LOOKUP) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;procedure_cursor_valid] THEN
  ASM_CASES_TAC `pid < LENGTH(source:(((int64 list)list)list)list)` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "compiled" (fun th -> CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "clauses")
    (MP (SPEC `pid:num` th) (ASSUME `pid < LENGTH(source:(((int64 list)list)list)list)`))) THEN
  ASM_CASES_TAC `clause < LENGTH(EL pid (source:(((int64 list)list)list)list))` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "clauses" (fun th -> CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "steps")
    (MP (SPEC `clause:num` th) (ASSUME `clause < LENGTH(EL pid (source:(((int64 list)list)list)list))`))) THEN
  ASM_CASES_TAC `position <= LENGTH(EL clause (EL pid (source:(((int64 list)list)list)list)))` THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `start:num` (X_CHOOSE_THEN `finish:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`start:num`;`finish:num`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  USE_THEN "steps" (MP_TAC o SPEC `position + j`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `EL (start + j) (SND(SND(procedure_program_directory emitted))) =
                EL (position + j) (EL clause (EL pid emitted))` SUBST1_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;REWRITE_TAC[]]);;
