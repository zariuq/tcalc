(* Type-list rows represent the arguments used by the HOLR typing rule. *)

needs "native/hol/plan_row_keys.ml";;
needs "native/hol/holfibre_rows.ml";;

let PL_TYIDS_TYPES = prove
 (`!ids nms tys extra i P.
      pl_tyids (APPEND tys extra) i ids /\
      ALL (\a. ?ty. fdty nms tys a ty /\ P ty) ids
      ==> ?args. fdtys nms (APPEND tys extra) i args /\
                 ALL2 (fdty nms tys) ids args /\ ALL P args`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[pl_tyids; ALL] THEN STRIP_TAC THEN
    EXISTS_TAC `[]:holtype list` THEN ASM_REWRITE_TAC[ALL; ALL2] THEN
    MATCH_MP_TAC (el 2 (CONJUNCTS(SPEC_ALL fdty_RULES))) THEN
    MAP_EVERY EXISTS_TAC [`0`; `0`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[pl_tyids; ALL] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:num` (CONJUNCTS_THEN ASSUME_TAC)))
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `ty:holtype` (CONJUNCTS_THEN ASSUME_TAC)) ASSUME_TAC)) THEN
  let tail = SPECL [`nms:string list`; `tys:(num#num#num)list`;
                     `extra:(num#num#num)list`; `b:num`; `P:holtype->bool`]
       (ASSUME `!nms tys extra i P.
          pl_tyids (APPEND tys extra) i t /\
          ALL (\a. ?ty. fdty nms tys a ty /\ P ty) t
          ==> ?args. fdtys nms (APPEND tys extra) i args /\
                     ALL2 (fdty nms tys) t args /\ ALL P args`) in
  MP_TAC(MP tail (CONJ (ASSUME `pl_tyids (APPEND tys extra) b t`)
    (ASSUME `ALL (\a. ?ty. fdty nms tys a ty /\ P ty) t`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `rest:holtype list` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  EXISTS_TAC `CONS (ty:holtype) rest` THEN ASM_REWRITE_TAC[ALL; ALL2] THEN
  MATCH_MP_TAC (el 3 (CONJUNCTS(SPEC_ALL fdty_RULES))) THEN
  MAP_EVERY EXISTS_TAC [`h:num`; `b:num`] THEN ASM_REWRITE_TAC[] THEN
  let grow = SPECL [`nms:string list`; `tys:(num#num#num)list`; `[]:string list`;
                    `extra:(num#num#num)list`] FDTY_EXTEND in
  MATCH_MP_TAC(REWRITE_RULE[APPEND_NIL] (CONJUNCT1 grow)) THEN ASM_REWRITE_TAC[]);;

let PL_TY_CELLS_TYPES = prove
 (`!nms tys extra (ok:num->bool) P.
      pl_ty_cells_new (LENGTH tys) (APPEND tys extra) ok /\
      (!a. ok a ==> ?ty. fdty nms tys a ty /\ P ty)
      ==> !i. LENGTH tys <= i /\ i < LENGTH(APPEND tys extra)
                ==> ?args. fdtys nms (APPEND tys extra) i args /\ ALL P args`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pl_ty_cells_new] THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  let bounds = ASSUME `LENGTH(tys:(num#num#num)list) <= i /\ i < LENGTH(APPEND tys extra)` in
  ASSUME_TAC(CONJUNCT2 bounds) THEN
  FIRST_ASSUM(MP_TAC o (fun th -> MP (SPEC `i:num` th) bounds) o check (fun th ->
    is_forall(concl th) && can(find_term ((=) `pl_tyids`)) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` (X_CHOOSE_THEN `ids:num list`
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
  MP_TAC(MP (SPEC `a:num` (ASSUME `!a. ok a ==> ?ty. fdty nms tys a ty /\ P ty`))
            (ASSUME `(ok:num->bool) a`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `ty:holtype` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `ALL (\a. ?ty. fdty nms tys a ty /\ P ty) ids` ASSUME_TAC THENL
   [MATCH_MP_TAC ALL_IMP THEN EXISTS_TAC `ok:num->bool` THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  let tails = SPECL [`ids:num list`; `nms:string list`; `tys:(num#num#num)list`;
                     `extra:(num#num#num)list`; `b:num`; `P:holtype->bool`] PL_TYIDS_TYPES in
  MP_TAC(MP tails (CONJ (ASSUME `pl_tyids (APPEND tys extra) b ids`)
    (ASSUME `ALL (\a. ?ty. fdty nms tys a ty /\ P ty) ids`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `rest:holtype list` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  EXISTS_TAC `CONS (ty:holtype) rest` THEN ASM_REWRITE_TAC[ALL] THEN
  MATCH_MP_TAC (el 3 (CONJUNCTS(SPEC_ALL fdty_RULES))) THEN
  MAP_EVERY EXISTS_TAC [`a:num`; `b:num`] THEN ASM_REWRITE_TAC[] THEN
  let grow = SPECL [`nms:string list`; `tys:(num#num#num)list`; `[]:string list`;
                    `extra:(num#num#num)list`] FDTY_EXTEND in
  MATCH_MP_TAC(REWRITE_RULE[APPEND_NIL] (CONJUNCT1 grow)) THEN ASM_REWRITE_TAC[]);;

let PL_TYAPP_TYPES = prove
 (`!ids nms tys extra i l name P.
      name < LENGTH nms /\ i < LENGTH(APPEND tys extra) /\
      EL i (APPEND tys extra) = (1,name,l) /\ pl_tyids (APPEND tys extra) l ids /\
      ALL (\a. ?ty. fdty nms tys a ty /\ P ty) ids
      ==> ?args. fdty nms (APPEND tys extra) i (TyApp (EL name nms) args) /\
                 ALL2 (fdty nms tys) ids args /\ ALL P args`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let args = SPECL [`ids:num list`; `nms:string list`; `tys:(num#num#num)list`;
                    `extra:(num#num#num)list`; `l:num`; `P:holtype->bool`] PL_TYIDS_TYPES in
  MP_TAC(MP args (CONJ (ASSUME `pl_tyids (APPEND tys extra) l ids`)
    (ASSUME `ALL (\a. ?ty. fdty nms tys a ty /\ P ty) ids`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `args:holtype list` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  EXISTS_TAC `args:holtype list` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC (el 1 (CONJUNCTS(SPEC_ALL fdty_RULES))) THEN
  EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[]);;
