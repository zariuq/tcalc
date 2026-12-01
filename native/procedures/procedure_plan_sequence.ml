(* Split a bounded procedure run at a plan boundary, retaining partial effects. *)
needs "native/procedures/procedure_sem.ml";;

let PROCEDURE_EXEC_CONS = prove
 (`!tag L P b cap depth st sts i cw (s:A) used r.
    procedure_exec tag L P b cap depth (CONS st sts) i cw s used r <=>
    (val(EL 0 st) < tag /\
      ((?pay s1 used1. L b st cw s used 1 pay s1 used1 /\
          procedure_exec tag L P b cap depth sts (i + 1)
            (procedure_set cw (val(EL 17 st)) pay) s1 used1 r) \/
       (?k pay s1 used1. L b st cw s used k pay s1 used1 /\ ~(k = 1) /\
          r = (k,i,procedure_set cw (val(EL 17 st)) pay,s1,used1)))) \/
    (val(EL 0 st) = tag /\
      ((?pay s1 used1. procedure_call tag L P b cap depth (val(EL 1 st))
          (procedure_args st cw) s used (1,pay,s1,used1) /\
          procedure_exec tag L P b cap depth sts (i + 1)
            (procedure_set cw (val(EL 17 st)) pay) s1 used1 r) \/
       (?k pay s1 used1. procedure_call tag L P b cap depth (val(EL 1 st))
          (procedure_args st cw) s used (k,pay,s1,used1) /\ ~(k = 1) /\
          r = (k,i,procedure_set cw (val(EL 17 st)) pay,s1,used1)))) \/
    (tag < val(EL 0 st) /\ r = (3,i,cw,s,used))`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [PROCEDURE_EXEC_CASES] THEN
  REWRITE_TAC[GSYM NOT_CONS_NIL;NOT_CONS_NIL;CONS_11;PAIR_EQ] THEN MESON_TAC[]);;

let PROCEDURE_EXEC_PREFIX = prove
 (`!pre tag L P b cap depth tail i cw (s:A) used r.
    procedure_exec tag L P b cap depth (APPEND pre tail) i cw s used r
    ==> ?p. procedure_exec tag L P b cap depth pre i cw s used p /\
            (if FST p = 1
             then procedure_exec tag L P b cap depth tail (i + LENGTH pre)
                  (FST(SND(SND p))) (FST(SND(SND(SND p)))) (SND(SND(SND(SND p)))) r
             else r = p)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[APPEND;LENGTH;ADD_CLAUSES] THEN DISCH_TAC THEN
    EXISTS_TAC `(1,i:num,cw:num->num,s:A,used:num)` THEN REWRITE_TAC[FST;SND] THEN
    ASM_REWRITE_TAC[CONJUNCT1 procedure_RULES];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[APPEND;LENGTH;PROCEDURE_EXEC_CONS] THEN
  let via_prefix =
    FIRST_X_ASSUM(MP_TAC o ISPECL
      [`tag:num`;`L:num->int64 list->(num->num)->A->num->num->num->A->num->bool`;
       `P:(((int64 list)list)list)list`;`b:num`;`cap:num`;`depth:num`;`tail:(int64 list)list`;
       `i + 1`;`procedure_set cw (val(EL 17 (h:int64 list))) pay`;`s1:A`;`used1:num`;
       `r:num#num#(num->num)#A#num`] o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num#num#(num->num)#A#num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `p:num#num#(num->num)#A#num` THEN
    ASM_REWRITE_TAC[ARITH_RULE `i + SUC n = (i + 1) + n`] THEN ASM_MESON_TAC[] in
  let active =
    X_CHOOSE_THEN `pay:num` (X_CHOOSE_THEN `s1:A` (X_CHOOSE_THEN `used1:num` STRIP_ASSUME_TAC)) in
  let stopped =
    X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `pay:num` (X_CHOOSE_THEN `s1:A` (X_CHOOSE_THEN `used1:num`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) in
  let stopped_prefix =
    EXISTS_TAC `(k:num,i:num,procedure_set cw (val(EL 17 (h:int64 list))) pay,s1:A,used1:num)` THEN
    ASM_REWRITE_TAC[FST;SND] THEN ASM_MESON_TAC[] in
  DISCH_THEN(DISJ_CASES_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 active stopped))
    (DISJ_CASES_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 active stopped))
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THENL
   [via_prefix;stopped_prefix;via_prefix;stopped_prefix;
    EXISTS_TAC `(3,i:num,cw:num->num,s:A,used:num)` THEN ASM_REWRITE_TAC[FST;SND;ARITH_EQ]]);;
