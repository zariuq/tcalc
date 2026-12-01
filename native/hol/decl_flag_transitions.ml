(* Declaration rows cover the current theory's names. This gives a newly
   interned name its initial flags and justifies using a stored type row for
   the declared type of a constant. Loaded after the native Model world. *)
needs "native/hol/decl_flags.ml";;

let hol_decl_scope = new_definition
 `hol_decl_scope ctx nms <=>
    !x. ~MEM x nms
        ==> hlookup (htype_list ctx) x = NONE /\ hlookup (hconst_list ctx) x = NONE`;;

let HOL_DECL_SCOPE_BOOT = prove
 (`hol_decl_scope hinit_ctxt nat_boot_nms`,
  REWRITE_TAC[hol_decl_scope; HLOOKUP_NONE; htype_list; hconst_list;
    hinit_ctxt; nat_boot_nms; MAP; FST; hflat; htypes_of_upd; hconsts_of_upd; APPEND; MEM] THEN
  MESON_TAC[]);;

let HOL_DECL_SCOPE_APPEND = prove
 (`!ctx nms extra. hol_decl_scope ctx nms ==> hol_decl_scope ctx (APPEND nms extra)`,
  REWRITE_TAC[hol_decl_scope; MEM_APPEND] THEN MESON_TAC[]);;

let HOL_DECL_SCOPE_CONS = prove
 (`!ctx nms update.
     hol_decl_scope ctx nms /\
     (!x. MEM x (MAP FST (htypes_of_upd update)) \/ MEM x (MAP FST (hconsts_of_upd update))
          ==> MEM x nms)
     ==> hol_decl_scope (CONS update ctx) nms`,
  REWRITE_TAC[hol_decl_scope; HLOOKUP_NONE; htype_list; hconst_list; MAP; hflat; MAP_APPEND; MEM_APPEND] THEN
  MESON_TAC[]);;

let FDTM_EQUATION_VARIABLE_NAME =
  let comb = prove
   (`!nms tys ntms i s t. fdtm nms tys ntms i (TmComb s t)
       ==> (?a. fdtm nms tys ntms a s) /\ (?b. fdtm nms tys ntms b t)`,
    REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [fdtm_CASES] THEN
    REWRITE_TAC[holterm_DISTINCT; holterm_INJ] THEN MESON_TAC[]) in
  let var = prove
   (`!nms tys ntms i x ty. fdtm nms tys ntms i (TmVar x ty) ==> MEM x nms`,
    REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [fdtm_CASES] THEN
    REWRITE_TAC[holterm_DISTINCT; holterm_INJ] THEN MESON_TAC[MEM_EL]) in
  prove
   (`!nms tys ntms i x ty t. fdtm nms tys ntms i (TmVar x ty =:= t) ==> MEM x nms`,
    REWRITE_TAC[hequation] THEN MESON_TAC[comb;var]);;

let NAT_STEP_DECL_SCOPE = prove
 (`!s r s'. nat_step s r s'
     ==> nat_rows_ok s /\ hol_decl_scope (FST s) (FST(SND s))
         ==> hol_decl_scope (FST s') (FST(SND s'))`,
  MATCH_MP_TAC nat_step_INDUCT THEN REWRITE_TAC[FST; SND] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(MATCH_MP_TAC HOL_DECL_SCOPE_APPEND THEN FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC HOL_DECL_SCOPE_CONS THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[htypes_of_upd; hconsts_of_upd; MAP; FST; MEM; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[FST; MEM] THEN
  ASM_MESON_TAC[NAT_OK_NAMEROW; MEM_EL; FDTM_EQUATION_VARIABLE_NAME]);;

let NAT_RUN_DECL_SCOPE = prove
 (`!events s t.
     tc_path nat_step events s t /\ nat_ok s /\ (?hr. nat_sim s hr) /\
     hol_decl_scope (FST s) (FST(SND s))
     ==> hol_decl_scope (FST t) (FST(SND t))`,
  MP_TAC(ISPECL [`nat_step`;
    `\s:nstate. nat_ok s /\ (?hr. nat_sim s hr) /\ hol_decl_scope (FST s) (FST(SND s))`]
    TC_PATH_INVARIANT) THEN BETA_TAC THEN
  ANTS_TAC THENL [MESON_TAC[NAT_STEP_SIM; NAT_STEP_DECL_SCOPE; NAT_OK_ROWS]; MESON_TAC[]]);;

let NAT_BOOT_DECL_SCOPE = prove
 (`!recs pol ns. tc_path nat_step recs
       (hinit_ctxt,nat_boot_nms,nat_boot_tys,[],nat_boot_dbs,[],[],[],[],pol) ns
     ==> hol_decl_scope (FST ns) (FST(SND ns))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`nat_boot_nms`; `nat_boot_tys`; `nat_boot_dbs`; `pol:num`] NAT_BOOT) THEN
  REWRITE_TAC[NAT_BOOT_TYS_OK; NAT_BOOT_CANON] THEN STRIP_TAC THEN
  MATCH_MP_TAC NAT_RUN_DECL_SCOPE THEN
  MAP_EVERY EXISTS_TAC [`recs:holr_record list`;
    `(hinit_ctxt,nat_boot_nms,nat_boot_tys,[],nat_boot_dbs,[],[],[],[],pol):nstate`] THEN
  ASM_REWRITE_TAC[FST; SND; HOL_DECL_SCOPE_BOOT] THEN ASM_MESON_TAC[]);;

let HOL_DECL_FLAGS_APPEND_FRESH = prove
 (`!ctx nms tys extra fw.
     hol_decl_scope ctx nms /\ hol_decl_flags ctx nms tys fw /\
     (!x. MEM x extra ==> ~MEM x nms) /\
     (!w. 2 * LENGTH nms <= w /\ w < 2 * LENGTH(APPEND nms extra) ==> fw w = 0)
     ==> hol_decl_flags ctx (APPEND nms extra) tys fw`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hol_decl_flags] THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `i < LENGTH(nms:string list)` THENL
   [(let in_prefix = ASSUME `i < LENGTH(nms:string list)` in
    let flags = ASSUME `!i. i < LENGTH(nms:string list)
      ==> (fw:num->num) (2 * i) = hol_type_flag (hlookup (htype_list ctx) (EL i nms)) /\
          hol_const_flag nms tys (hlookup (hconst_list ctx) (EL i nms)) (fw (2 * i + 1))` in
    let old = MP (SPEC `i:num` flags) in_prefix in
    SIMP_TAC[EL_APPEND; in_prefix; CONJUNCT1 old] THEN MP_TAC(CONJUNCT2 old) THEN
    STRUCT_CASES_TAC(ISPEC `hlookup (hconst_list ctx) (EL i nms):holtype option` (cases "option")) THEN
    REWRITE_TAC[hol_const_flag] THEN
    MESON_TAC[CONJUNCT1(REWRITE_RULE[APPEND_NIL] (SPECL [`nms:string list`;`tys:(num#num#num)list`;
        `extra:string list`;`[]:(num#num#num)list`] FDTY_EXTEND))]);
    SUBGOAL_THEN `MEM (EL (i - LENGTH(nms:string list)) (extra:string list)) extra` ASSUME_TAC THENL
     [MATCH_MP_TAC MEM_EL THEN UNDISCH_TAC `i < LENGTH(APPEND nms (extra:string list))` THEN
      REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[EL_APPEND] THEN
      SUBGOAL_THEN `hlookup (htype_list ctx) (EL (i - LENGTH(nms:string list)) extra) = NONE /\
                    hlookup (hconst_list ctx) (EL (i - LENGTH(nms:string list)) extra) = NONE`
        STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[hol_decl_scope];
        ASM_REWRITE_TAC[hol_type_flag;hol_const_flag] THEN CONJ_TAC THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]]);;

let HOL_DECL_FLAGS_APPEND_NAMES = prove
 (`!ctx nms tys extra fw.
     hol_decl_scope ctx nms /\ hol_decl_flags ctx nms tys fw /\ nat_new_names nms extra /\
     (!w. 2 * LENGTH nms <= w /\ w < 2 * LENGTH(APPEND nms extra) ==> fw w = 0)
     ==> hol_decl_flags ctx (APPEND nms extra) tys fw`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HOL_DECL_FLAGS_APPEND_FRESH THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:string` THEN REWRITE_TAC[MEM_EXISTS_EL] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  let new_names = REWRITE_RULE[nat_new_names] (ASSUME `nat_new_names nms extra`) in
  MP_TAC(SPECL [`LENGTH(nms:string list) + i`; `j:num`] new_names) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EL_APPEND; ARITH_RULE `~(a + i < a) /\ (a + i) - a = i`] THEN
  ACCEPT_TAC(TRANS (SYM(ASSUME `x = EL j (nms:string list)`))
    (ASSUME `x = EL i (extra:string list)`)));;

let HOL_CONST_FLAG_DECODE = prove
 (`!ctx nms tys fw i. hol_decl_flags ctx nms tys fw /\ i < LENGTH nms
     ==> let flag = fw (2 * i + 1) in
         (flag = 0 <=> hlookup (hconst_list ctx) (EL i nms) = NONE) /\
         (~(flag = 0)
          ==> flag MOD 8 = 1 /\
              ?ty. hlookup (hconst_list ctx) (EL i nms) = SOME ty /\
                   fdty nms tys (flag DIV 8) ty)`,
  let packed = prove
   (`!row. ~(1 + 8 * row = 0) /\ (1 + 8 * row) MOD 8 = 1 /\ (1 + 8 * row) DIV 8 = row`,
    GEN_TAC THEN SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; ARITH_EQ; ARITH_RULE `~(1 + 8 * row = 0)`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ADD_CLAUSES]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[hol_decl_flags; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `i:num`) ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  STRUCT_CASES_TAC(ISPEC `hlookup (hconst_list ctx) (EL i nms):holtype option` (cases "option")) THEN
  REWRITE_TAC[hol_const_flag; option_DISTINCT; option_INJ] THEN
  DISCH_THEN(X_CHOOSE_THEN `row:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[packed] THEN ASM_MESON_TAC[]);;

let HOL_CONST_FLAG_CANONICAL = prove
 (`!ctx nms tys dbs fw i j ty.
      hol_decl_flags ctx nms tys fw /\ nat_canon nms tys dbs /\ i < LENGTH nms /\
      hlookup (hconst_list ctx) (EL i nms) = SOME ty /\ fdty nms tys j ty
      ==> fw (2 * i + 1) = 1 + 8 * j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let flags = REWRITE_RULE[hol_decl_flags] (ASSUME `hol_decl_flags ctx nms tys fw`) in
  MP_TAC(CONJUNCT2(MP (SPEC `i:num` flags) (ASSUME `i < LENGTH(nms:string list)`))) THEN
  ASM_REWRITE_TAC[hol_const_flag] THEN
  DISCH_THEN(X_CHOOSE_THEN `row:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `row = j:num` ASSUME_TAC THENL
   [(let canon = REWRITE_RULE[nat_canon] (ASSUME `nat_canon nms tys dbs`) in
    MATCH_MP_TAC(SPECL [`row:num`;`j:num`] (CONJUNCT1(CONJUNCT2(CONJUNCT2 canon)))) THEN
    REWRITE_TAC[fdty_same] THEN DISJ1_TAC THEN EXISTS_TAC `ty:holtype` THEN ASM_REWRITE_TAC[]);
    ASM_REWRITE_TAC[]]);;

let HOL_TYPE_FLAG_ZERO = prove
 (`!d. hol_type_flag d = 0 <=> d = NONE`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `d:num option` (cases "option")) THEN
  REWRITE_TAC[hol_type_flag;option_DISTINCT] THEN ARITH_TAC);;

let HOL_LOOKUP_DECLARE_TYPE = prove
 (`!ctx name a x.
     hlookup (htype_list (CONS (HNewType name a) ctx)) x =
       (if name = x then SOME a else hlookup (htype_list ctx) x) /\
     hlookup (hconst_list (CONS (HNewType name a) ctx)) x = hlookup (hconst_list ctx) x`,
  REWRITE_TAC[htype_list;hconst_list;MAP;hflat;htypes_of_upd;hconsts_of_upd;APPEND;hlookup]);;

let HOL_LOOKUP_DECLARE_CONSTANT = prove
 (`!ctx name ty x.
     hlookup (htype_list (CONS (HNewConst name ty) ctx)) x = hlookup (htype_list ctx) x /\
     hlookup (hconst_list (CONS (HNewConst name ty) ctx)) x =
       (if name = x then SOME ty else hlookup (hconst_list ctx) x)`,
  REWRITE_TAC[htype_list;hconst_list;MAP;hflat;htypes_of_upd;hconsts_of_upd;APPEND;hlookup]);;

let HOL_FLAG_FIELDS_DISJOINT = prove
 (`!i r. ~(2 * i + 1 = 2 * r) /\ ~(2 * i = 2 * r + 1)`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `ODD`) THEN
  REWRITE_TAC[ODD_ADD;ODD_MULT] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let HOL_DECL_FLAGS_WRITE_TYPE = prove
 (`!ctx nms tys dbs fw fw' r arity.
     nat_canon nms tys dbs /\ r < LENGTH nms /\ hol_decl_flags ctx nms tys fw /\
     (!j. j < 2 * LENGTH nms ==> fw' j = (if j = 2 * r then 1 + 8 * arity else fw j))
     ==> hol_decl_flags (CONS (HNewType (EL r nms) arity) ctx) nms tys fw'`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[hol_decl_flags;HOL_LOOKUP_DECLARE_TYPE] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(MP (SPEC `i:num` (REWRITE_RULE[hol_decl_flags]
    (ASSUME `hol_decl_flags ctx nms tys fw`))) (ASSUME `i < LENGTH(nms:string list)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(EL r nms = EL i nms <=> i = r) /\ 2 * i < 2 * LENGTH(nms:string list) /\
                2 * i + 1 < 2 * LENGTH nms` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN ASM_MESON_TAC[nat_canon]; ALL_TAC] THEN
  ASM_CASES_TAC `i = r:num` THENL [SUBST_ALL_TAC(ASSUME `i = r:num`);ALL_TAC] THEN
  ASM_SIMP_TAC[hol_type_flag;HOL_FLAG_FIELDS_DISJOINT;ARITH_RULE `2 * i = 2 * r <=> i = r`]);;

let HOL_DECL_FLAGS_WRITE_CONSTANT = prove
 (`!ctx nms tys dbs fw fw' r row ty.
     nat_canon nms tys dbs /\ r < LENGTH nms /\ hol_decl_flags ctx nms tys fw /\ fdty nms tys row ty /\
     (!j. j < 2 * LENGTH nms ==> fw' j = (if j = 2 * r + 1 then 1 + 8 * row else fw j))
     ==> hol_decl_flags (CONS (HNewConst (EL r nms) ty) ctx) nms tys fw'`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[hol_decl_flags;HOL_LOOKUP_DECLARE_CONSTANT] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(MP (SPEC `i:num` (REWRITE_RULE[hol_decl_flags]
    (ASSUME `hol_decl_flags ctx nms tys fw`))) (ASSUME `i < LENGTH(nms:string list)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(EL r nms = EL i nms <=> i = r) /\ 2 * i < 2 * LENGTH(nms:string list) /\
                2 * i + 1 < 2 * LENGTH nms` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN ASM_MESON_TAC[nat_canon]; ALL_TAC] THEN
  ASM_CASES_TAC `i = r:num` THENL [SUBST_ALL_TAC(ASSUME `i = r:num`);ALL_TAC] THEN
  ASM_SIMP_TAC[HOL_FLAG_FIELDS_DISJOINT;ARITH_RULE `2 * i + 1 = 2 * r + 1 <=> i = r`] THEN
  REWRITE_TAC[hol_const_flag] THEN EXISTS_TAC `row:num` THEN ASM_REWRITE_TAC[]);;
