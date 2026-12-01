(* The type-application rule on decoded rows. Loaded after plans_abs. *)
needs "native/hol/plan_type_lists.ml";;

let PL_TYAPP_LIST_OK = prove
 (`!ctx nms tys dbs mt ids.
     pl_tabs_ok ctx nms tys dbs /\
     pl_ty_cells_new (LENGTH tys) (APPEND tys mt) (\a. MEM a ids) /\
     ALL (\a. ?ty. fdty nms tys a ty /\ htype_ok (FST(hsigof ctx)) ty) ids /\
     keys_distinct (APPEND tys mt) /\ LENGTH(APPEND tys mt) < 2 EXP 60
     ==> pl_tabs_ok ctx nms (APPEND tys mt) dbs /\ nat_tys_ok ctx nms tys mt`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `nat_tys_ok ctx nms tys mt` ASSUME_TAC THENL
   [REWRITE_TAC[nat_tys_ok] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[fibre_ty_ok] THEN DISJ2_TAC THEN
    MP_TAC(SPECL [`nms:string list`;`tys:(num#num#num)list`;`mt:(num#num#num)list`;
                  `\a:num. MEM a ids`;`htype_ok (FST(hsigof ctx))`] PL_TY_CELLS_TYPES) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[ALL_MEM;LENGTH_APPEND] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[pl_tabs_ok]) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  REWRITE_TAC[pl_tabs_ok] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(MP_TAC(SPECL [`tys:(num#num#num)list`;`dbs:(num#num#num)list`;`mt:(num#num#num)list`;
                  `[]:(num#num#num)list`] NAT_KEYS_APPEND) THEN
    REWRITE_TAC[APPEND_NIL;LENGTH;LT] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    let row = SPEC `LENGTH(tys:(num#num#num)list) + d`
      (REWRITE_RULE[pl_ty_cells_new]
       (ASSUME `pl_ty_cells_new (LENGTH tys) (APPEND tys mt) (\a. MEM a ids)`)) in
    MP_TAC row THEN REWRITE_TAC[LENGTH_APPEND;LE_ADD;LT_ADD_LCANCEL] THEN
    ASM_REWRITE_TAC[EL_APPEND;ARITH_RULE `~(n + d < n) /\ (n + d) - n = d`] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
      (X_CHOOSE_THEN `tail:num list` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
    ASM_REWRITE_TAC[ty_key_ok;ARITH_EQ]);
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `i < LENGTH(tys:(num#num#num)list)` THENL
     [MATCH_MP_TAC FIBRE_TY_OK_EXTEND THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC(REWRITE_RULE[nat_tys_ok] (ASSUME `nat_tys_ok ctx nms tys mt`)) THEN
      UNDISCH_TAC `i < LENGTH(APPEND tys (mt:(num#num#num)list))` THEN
      REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC];
    ASM_MESON_TAC[PL_FDDB_TYS_APPEND]]);;

let PL_TYAPP_NATIVE_STEP =
  let mapped = prove
   (`!(f:A->B) (P:B->C->bool) xs ys.
       ALL2 P (MAP f xs) ys ==> LENGTH ys = LENGTH xs /\ ALL2 (\x y. P (f x) y) xs ys`,
    GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[MAP;ALL2;LENGTH;SUC_INJ] THEN ASM_MESON_TAC[]) in
  prove
   (`!ctx nms tys ntms dbs ths nmap ymap drops pol n ys l mt more y.
     nat_rows_ok (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) /\
     NAMES_INJ nms /\ pl_tabs_ok ctx nms tys dbs /\
     n < LENGTH nmap /\ hlookup (htype_list ctx) (EL (EL n nmap) nms) = SOME (LENGTH ys) /\
     ALL (\i. holr_live 1 i (LENGTH ymap) drops) ys /\
     pl_tyids (APPEND tys mt) l (MAP (\i. EL i ymap) ys) /\
     pl_ty_cells_new (LENGTH tys) (APPEND tys mt) (\a. MEM a (MAP (\i. EL i ymap) ys)) /\
     keys_distinct (APPEND tys mt) /\ LENGTH(APPEND tys mt) < 2 EXP 60 /\
     pl_interned (APPEND tys mt) (1,EL n nmap,l) y more
     ==> nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) (RTyApp n ys)
                  (ctx,nms,APPEND tys (APPEND mt more),ntms,dbs,ths,nmap,APPEND ymap [y],drops,pol) /\
         pl_tabs_ok ctx nms (APPEND tys (APPEND mt more)) dbs`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let rows = ASSUME `nat_rows_ok (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol)` in
  let n = ASSUME `n < LENGTH(nmap:num list)` in
  ASSUME_TAC(MATCH_MP NAT_OK_NAMEROW (CONJ rows n)) THEN
  let maps = CONJUNCT2(CONJUNCT2(REWRITE_RULE[nat_rows_ok] rows)) in
  let maps = REWRITE_RULE[GSYM ALL_EL] maps in
  ABBREV_TAC `ids:num list = MAP (\i. EL i (ymap:num list)) ys` THEN
  SUBGOAL_THEN `ALL (\a. ?ty. fdty nms tys a ty /\ htype_ok (FST(hsigof ctx)) ty) ids` ASSUME_TAC THENL
   [(EXPAND_TAC "ids" THEN REWRITE_TAC[ALL_MAP;o_DEF;GSYM ALL_MEM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
     SUBGOAL_THEN `i < LENGTH(ymap:num list)` ASSUME_TAC THENL
      [(let live = REWRITE_RULE[GSYM ALL_MEM;holr_live]
         (ASSUME `ALL (\i. holr_live 1 i (LENGTH(ymap:num list)) drops) ys`) in
       ACCEPT_TAC(CONJUNCT1(MP (SPEC `i:num` live) (ASSUME `MEM (i:num) ys`))));
       ALL_TAC] THEN
     let bound = ASSUME `i < LENGTH(ymap:num list)` in
     MP_TAC(MP (SPEC `i:num` maps) bound) THEN
     DISCH_THEN(X_CHOOSE_THEN `ty:holtype` ASSUME_TAC) THEN
     let typed = ASSUME `fdty nms tys (EL i ymap) ty` in
     let valid = MATCH_MP NAT_OK_TY (CONJ rows typed) in
     EXISTS_TAC `ty:holtype` THEN ACCEPT_TAC(CONJ typed (CONJUNCT2 valid)));
    ALL_TAC] THEN
  MP_TAC(SPECL [`ctx:hupdate list`;`nms:string list`;`tys:(num#num#num)list`;
                `dbs:(num#num#num)list`;`mt:(num#num#num)list`;`ids:num list`] PL_TYAPP_LIST_OK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`ids:num list`;`nms:string list`;`tys:(num#num#num)list`;
                `mt:(num#num#num)list`;`l:num`;`htype_ok (FST(hsigof ctx))`] PL_TYIDS_TYPES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `args:holtype list` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `LENGTH(args:holtype list) = LENGTH(ys:num list) /\
      ALL2 (\i ty. fdty nms tys (EL i ymap) ty) ys args` STRIP_ASSUME_TAC THENL
   [MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL [`\i:num. EL i (ymap:num list)`;`fdty nms tys`;
                         `ys:num list`;`args:holtype list`] mapped)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `l < LENGTH(APPEND tys (mt:(num#num#num)list))` ASSUME_TAC THENL
   [(let bound = CONJUNCT2(SPECL [`nms:string list`;`APPEND tys (mt:(num#num#num)list)`] FDTY_BOUND) in
    ACCEPT_TAC(MP (SPECL [`l:num`;`args:holtype list`] bound)
      (ASSUME `fdtys nms (APPEND tys mt) l args`)));
    ALL_TAC] THEN
  MP_TAC(SPECL [`ctx:hupdate list`;`nms:string list`;`APPEND tys (mt:(num#num#num)list)`;
                `dbs:(num#num#num)list`;`(1,EL n (nmap:num list),l:num)`;`y:num`;`more:(num#num#num)list`] PL_TY_STEP) THEN
  ASM_REWRITE_TAC[ty_key_ok;ARITH_EQ] THEN ANTS_TAC THENL
   [MATCH_MP_TAC(SPECL [`ctx:hupdate list`;`nms:string list`;
      `APPEND (APPEND tys mt) [(1,EL n (nmap:num list),l:num)]`;
      `LENGTH(APPEND tys (mt:(num#num#num)list))`;`EL n (nmap:num list)`;`l:num`;`args:holtype list`] FIBRE_TYAPP) THEN
    ASM_REWRITE_TAC[PL_EL_SNOC;hsigof;FST] THEN PL_EXT_TAC;
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] THEN
  REWRITE_TAC[APPEND_ASSOC] THEN ASM_REWRITE_TAC[] THEN
  let tabs = ASSUME `pl_tabs_ok ctx nms (APPEND (APPEND tys mt) more) dbs` in
  STRIP_ASSUME_TAC(REWRITE_RULE[pl_tabs_ok] tabs) THEN
  MP_TAC(SPECL [`ctx:hupdate list`;`nms:string list`;`tys:(num#num#num)list`;`ntms:(num#num#num#num#num)list`;
    `dbs:(num#num#num)list`;`ths:(num#num)list`;`nmap:num list`;`ymap:num list`;
    `drops:(num#num)list`;`pol:num`;`n:num`;`ys:num list`;`args:holtype list`;
    `APPEND mt more:(num#num#num)list`;`[]:(num#num#num)list`;`y:num`] (el 2 (CONJUNCTS nat_step_RULES))) THEN
  REWRITE_TAC[APPEND_NIL;APPEND_ASSOC] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[nat_ops_live;holr_operands;FST;SND;ALL] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NAT_TYS_OK_APPEND THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`nms:string list`;`tys:(num#num#num)list`;`dbs:(num#num#num)list`;
                  `APPEND mt more:(num#num#num)list`;`[]:(num#num#num)list`] NAT_KEYS_NEW_ROWS) THEN
    ASM_REWRITE_TAC[APPEND_NIL;LENGTH;ADD_CLAUSES;APPEND_ASSOC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
    MATCH_MP_TAC FDTY_TYAPP THEN EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN PL_EXT_TAC]);;
