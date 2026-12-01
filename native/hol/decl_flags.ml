(* Declaration flags are indexed by the published internal name rows.
   Loaded after the Model world and its native row decoders. *)

let hol_type_flag = define
 `(hol_type_flag NONE = 0) /\ (hol_type_flag (SOME arity) = 1 + 8 * arity)`;;

let HOL_TYPE_FLAG_MATCH = prove
 (`!decl arity. hol_type_flag decl = 1 + 8 * arity <=> decl = SOME arity`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `decl:num option` (cases "option")) THEN
  REWRITE_TAC[hol_type_flag;option_INJ;option_DISTINCT] THEN ARITH_TAC);;

let hol_const_flag = define
 `(hol_const_flag nms tys NONE v <=> v = 0) /\
  (hol_const_flag nms tys (SOME ty) v <=> ?i. fdty nms tys i ty /\ v = 1 + 8 * i)`;;

let hol_decl_flags = new_definition
 `hol_decl_flags ctx nms tys (fw:num->num) <=>
    !i. i < LENGTH nms
        ==> fw (2 * i) = hol_type_flag (hlookup (htype_list ctx) (EL i nms)) /\
            hol_const_flag nms tys (hlookup (hconst_list ctx) (EL i nms)) (fw (2 * i + 1))`;;

let HOL_DECL_FLAGS_EXTEND_TYPES = prove
 (`!ctx nms tys extra fw fw'.
     hol_decl_flags ctx nms tys fw /\
     (!i. i < 2 * LENGTH nms ==> fw' i = fw i)
     ==> hol_decl_flags ctx nms (APPEND tys extra) fw'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hol_decl_flags] THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `2 * i < 2 * LENGTH(nms:string list) /\ 2 * i + 1 < 2 * LENGTH nms`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(MP (SPEC `i:num` (ASSUME
   `!i. i < LENGTH(nms:string list)
       ==> (fw:num->num) (2 * i) = hol_type_flag (hlookup (htype_list ctx) (EL i nms)) /\
           hol_const_flag nms tys (hlookup (hconst_list ctx) (EL i nms)) (fw (2 * i + 1))`))
   (ASSUME `i < LENGTH(nms:string list)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  STRUCT_CASES_TAC(ISPEC `hlookup (hconst_list ctx) (EL i nms):holtype option` (cases "option")) THEN
  REWRITE_TAC[hol_const_flag] THEN
  MESON_TAC[REWRITE_RULE[APPEND_NIL] (SPECL [`nms:string list`;`tys:(num#num#num)list`;
                                           `[]:string list`;`extra:(num#num#num)list`] FDTY_EXTEND)]);;

let HOL_DECL_FLAGS_FRESH_NAME = prove
 (`!ctx nms tys name fw.
     hol_decl_flags ctx nms tys fw /\
     hlookup (htype_list ctx) name = NONE /\ hlookup (hconst_list ctx) name = NONE /\
     fw (2 * LENGTH nms) = 0 /\ fw (2 * LENGTH nms + 1) = 0
     ==> hol_decl_flags ctx (APPEND nms [name]) tys fw`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hol_decl_flags;LENGTH_APPEND;LENGTH] THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `i < LENGTH(nms:string list)` THENL
   [ASM_SIMP_TAC[EL_APPEND] THEN
    MP_TAC(MP (SPEC `i:num` (ASSUME
      `!i. i < LENGTH(nms:string list)
          ==> (fw:num->num) (2 * i) = hol_type_flag (hlookup (htype_list ctx) (EL i nms)) /\
              hol_const_flag nms tys (hlookup (hconst_list ctx) (EL i nms)) (fw (2 * i + 1))`))
      (ASSUME `i < LENGTH(nms:string list)`)) THEN
    STRUCT_CASES_TAC(ISPEC `hlookup (hconst_list ctx) (EL i nms):holtype option` (cases "option")) THEN
    REWRITE_TAC[hol_const_flag] THEN
    MESON_TAC[REWRITE_RULE[APPEND_NIL] (SPECL [`nms:string list`;`tys:(num#num#num)list`;
                                               `[name]:string list`;`[]:(num#num#num)list`] FDTY_EXTEND)];
    SUBGOAL_THEN `i = LENGTH(nms:string list)` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[EL_APPEND;LT_REFL;SUB_REFL;EL;HD;hol_type_flag;hol_const_flag]]);;

let hol_boot_flag_words = new_definition
 `hol_boot_flag_words:num list = [1;0;17;0;0;65;0;0]`;;

let HOL_DECL_FLAGS_BOOT =
  let nms = rand(concl nat_boot_nms) and tys = rand(concl nat_boot_tys) in
  let eq_ty = fdty_thm nms tys 8 in
  prove
 (`hol_decl_flags hinit_ctxt nat_boot_nms nat_boot_tys (\i. EL i hol_boot_flag_words)`,
  REWRITE_TAC[hol_decl_flags;nat_boot_nms;nat_boot_tys;hol_boot_flag_words;LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `i < 4 <=> i = 0 \/ i = 1 \/ i = 2 \/ i = 3`] THEN
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[hinit_ctxt;htype_list;hconst_list;MAP;hflat;htypes_of_upd;hconsts_of_upd;APPEND;hlookup] THEN
  CONV_TAC(DEPTH_CONV STRING_EQ_CONV) THEN REWRITE_TAC[hol_type_flag;hol_const_flag] THEN
  CONV_TAC NUM_REDUCE_CONV THEN EXISTS_TAC `8` THEN
  REWRITE_TAC[HFun;HBool;eq_ty] THEN CONV_TAC NUM_REDUCE_CONV);;
