needs "native/leaves/hyps_find/hyps_find_lookup.ml";;

(* The operand scan validates each term and chooses the largest image below the bound. *)


let hf_const_app name term =
  match fst(strip_comb term) with Const(head,_) -> head = name | _ -> false;;

let hf_scan_keeps = new_definition
 `hf_scan_keeps = [0; 8; 16; 24; 48; 56; 64; 88; 96; 104; 112; 144; 176]`;;

let hf_none = new_definition
 `hf_none t P i <=> !j. j < i ==> ~(hf_img t (hf_op t j) < P)`;;

let hf_best = new_definition
 `hf_best t P i b <=>
    b < P /\ (?j. j < i /\ hf_img t (hf_op t j) = b) /\
    (!j. j < i /\ hf_img t (hf_op t j) < P ==> hf_img t (hf_op t j) <= b)`;;

let hf_scan_inv = new_definition
 `hf_scan_inv t sb P i s <=>
    hf_ro t s /\ hf_keep hf_scan_keeps t sb s /\
    (!j. j < i ==> hf_valid t (hf_op t j) /\ hf_img t (hf_op t j) < 2 EXP 61) /\
    (hf_w t s 40 = word 0 /\ hf_none t P i \/
     hf_w t s 40 = word 1 /\ ?b. hf_w t s 32 = word b /\ hf_best t P i b)`;;

let hf_step_goal =
 `!t sb P i s.
     hf_ctx t /\ hf_ante t /\ hf_ro t sb /\
     hf_w t sb 0 = tisa_fword t 22 /\ hf_w t sb 112 = tisa_fword t 23 /\
     hf_w t sb 144 = tisa_read t (tisa_base t 4) 8 /\ hf_w t sb 24 = word P /\ P <= 2 EXP 61 /\
     i < val(tisa_fword t 23) /\
     hf_scan_inv t sb P i s /\ hf_w t s 120 = word i /\ tregs s 9 = word 1
     ==> tisa_wp hf_step
           (\s'. hf_w t s' 120 = word i /\ tisa_bool (tregs s' 9) /\
                 (tregs s' 9 = word 0 ==> F) /\
                 (~(tregs s' 9 = word 0) ==> hf_scan_inv t sb P (i + 1) s'))
           (hf_R t) s`;;

let HF_MEM_OPS = prove
 (`!t x. MEM x (hf_ops t) <=> ?j. j < val(tisa_fword t 23) /\ x = hf_op t j`,
  REWRITE_TAC[hf_ops; MEM_EXISTS_EL; LENGTH_LIST_OF_SEQ] THEN
  MESON_TAC[EL_LIST_OF_SEQ]);;

let HF_ALL_OPS = prove
 (`!t P. ALL P (hf_ops t) <=> !j. j < val(tisa_fword t 23) ==> P (hf_op t j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hf_ops; GSYM ALL_EL; LENGTH_LIST_OF_SEQ] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(a ==> (b <=> c)) ==> ((a ==> b) <=> (a ==> c))`) THEN
  SIMP_TAC[EL_LIST_OF_SEQ]);;

let HF_MEM_IMGS = prove
 (`!t y. MEM y (MAP (hf_img t) (hf_ops t)) <=>
         ?j. j < val(tisa_fword t 23) /\ y = hf_img t (hf_op t j)`,
  REWRITE_TAC[MEM_MAP; HF_MEM_OPS] THEN MESON_TAC[]);;

(* Under the condition, every operand is valid and its image below 2^61. *)
let HF_COND_VALID = prove
 (`!t j. hf_cond t /\ j < val(tisa_fword t 23) ==> hf_valid t (hf_op t j)`,
  SIMP_TAC[hf_cond; HF_ALL_OPS]);;

let HF_COND_IMG = prove
 (`!t j. hf_cond t /\ j < val(tisa_fword t 23) ==> hf_img t (hf_op t j) < 2 EXP 61`,
  REWRITE_TAC[hf_cond; hf_found] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP HF_LIST_ELEMENTS) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `hf_img t (hf_op t j)`) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[HF_MEM_IMGS] THEN ASM_MESON_TAC[]);;

(* A stop that refuses meets hf_R when the condition fails. *)
let HF_OP_READ = prove
 (`!t i. tisa_read t (word_add (tisa_base t 6) (word (8 * (val (tisa_fword t 22) + i)))) 8 =
         word(hf_op t i)`,
  REWRITE_TAC[hf_op; WORD_VAL]);;

let HF_OP_VAL = prove
 (`!t i. val(word(hf_op t i):int64) = hf_op t i`,
  REWRITE_TAC[hf_op; WORD_VAL]);;

let HF_FIVE = prove
 (`!x. 5 * x < 2 EXP 64 ==> val(word_add (word_shl (word x:int64) 2) (word x)) = 5 * x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word x:int64) = x` ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_shl (word x:int64) 2) = 4 * x` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`word x:int64`; `2`] TISA_VAL_SHL_EXACT) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`word_shl (word x:int64) 2`; `word x:int64`] TISA_VAL_ADD_EXACT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[] THEN ARITH_TAC]);;

(* A term row's words, as the generator addresses them. *)
let HF_ROW_ADDR = prove
 (`!x k. 8 * (5 * x + k) = 8 * (5 * x) + 8 * k`,
  ARITH_TAC);;

(* val(5 x) as the generator computes it (x << 2 plus x), exact. *)
let HF_FIVE_TAC : tactic = fun (asl,w) ->
  let pat t = match t with
      Comb(Const("val",_), Comb(Comb(Const("word_add",_),
             Comb(Comb(Const("word_shl",_), Comb(Const("word",_),x)), _)), Comb(Const("word",_),x')))
        -> x = x'
    | _ -> false in
  let ts = setify (itlist (fun (_,th) acc -> find_terms pat (concl th) @ acc) asl (find_terms pat w)) in
  if ts = [] then failwith "HF_FIVE_TAC: none" else
  let x = rand(rand(rand(hd ts))) in
  let bound = mk_comb(mk_comb(`(<):num->num->bool`, mk_comb(mk_comb(`( * ):num->num->num`, `5`), x)),
                      `2 EXP 64`) in
  (SUBGOAL_THEN bound (fun th -> HF_REWR_ALL (MATCH_MP HF_FIVE th)) THENL
    [LEAF_FOCUS_TAC TISA_ARITH_DECIDE_TAC; ALL_TAC]) (asl,w);;

(* Reads of s outside the work region as reads of t, the operand read as   *)
(* word (hf_op t i), and 5 x exact: repeat to a fixed point.                *)
let HF_N1_TAC : tactic =
  SUBGOAL_THEN `val(word_add (tisa_fword t 22) (word i):int64) = val(tisa_fword t 22) + i`
    (fun th -> HF_REWR_ALL th THEN ASSUME_TAC th) THENL
   [MP_TAC(ISPECL [`tisa_fword t 22`; `word i:int64`] TISA_VAL_ADD_EXACT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN LEAF_FOCUS_TAC TISA_ARITH_DECIDE_TAC;
    ALL_TAC];;

let HF_LEAF_NORM_TAC : tactic =
  HF_N1_TAC THEN
  REPEAT(HF_RO_ONE_TAC THEN HF_REWR_ALL HF_OP_READ THEN HF_REWR_ALL HF_OP_VAL THEN
         TRY HF_FIVE_TAC);;


(* Term-row reads as the generator addresses them. *)
let HF_IMG_READ = prove
 (`!t x. tisa_read t (word_add (tisa_base t 3) (word (8 * 5 * x + 32))) 8 = word(hf_img t x)`,
  REWRITE_TAC[hf_img; HF_ROW_ADDR; WORD_VAL] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let HF_IMG_VAL = prove
 (`!t x. val(word(hf_img t x):int64) = hf_img t x`,
  REWRITE_TAC[hf_img; WORD_VAL]);;

let HF_VALID_ALT = prove
 (`!t x. hf_valid t x <=>
         x < val(tisa_read t (tisa_base t 4) 8) /\
         tisa_read t (word_add (tisa_base t 5) (word (8 * x))) 8 = word 0 /\
         tisa_read t (word_add (tisa_base t 3) (word (8 * 5 * x + 24))) 8 = word 1`,
  REWRITE_TAC[hf_valid; HF_ROW_ADDR; MULT_CLAUSES; WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV);;

let HF_VAL_TOP = prove
 (`val(word 2305843009213693952:int64) = 2305843009213693952`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

let HF_BOOL_2 = prove
 (`~(word 0:int64 = word 1)`,
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD_1] THEN ARITH_TAC);;

(* After the reads are t's: images and the constants as numbers. *)
let HF_POSTNORM_TAC : tactic =
  HF_REWR_ALL HF_IMG_READ THEN HF_REWR_ALL HF_IMG_VAL THEN HF_REWR_ALL HF_VAL_TOP THEN
  FIRST_ASSUM(HF_REWR_ALL o check (fun th -> concl th = `val(word P:int64) = P`));;

(* Split the found/best disjunction of the scan's invariant, discarding the *)
(* branch the case taken refutes.                                             *)
let HF_FOUND_SPLIT_TAC : tactic =
  FIRST_X_ASSUM(DISJ_CASES_THEN (CONJUNCTS_THEN2
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; HF_BOOL_1; HF_BOOL_2]) THEN
                 REWRITE_TAC[th; HF_BOOL_1; HF_BOOL_2] THEN ASSUME_TAC th)
      STRIP_ASSUME_TAC) o
    check (fun th -> is_disj(concl th) && can (find_term ((=) `hf_none`)) (concl th))) THEN
  TRY(FIRST_ASSUM(CONTR_TAC o check (fun th -> concl th = `F`)));;

(* The scan's result from operand i to i + 1, v its image. *)
let HF_NONE_EXT = prove
 (`!t P i. hf_none t P i /\ ~(hf_img t (hf_op t i) < P) ==> hf_none t P (i + 1)`,
  REWRITE_TAC[hf_none] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `j:num = i` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HF_NONE_TO_BEST = prove
 (`!t P i. hf_none t P i /\ hf_img t (hf_op t i) < P
           ==> hf_best t P (i + 1) (hf_img t (hf_op t i))`,
  REWRITE_TAC[hf_none; hf_best] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [EXISTS_TAC `i:num` THEN REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `j:num = i` THENL [ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HF_BEST_EXT_NEW = prove
 (`!t P i b. hf_best t P i b /\ b < hf_img t (hf_op t i) /\ hf_img t (hf_op t i) < P
             ==> hf_best t P (i + 1) (hf_img t (hf_op t i))`,
  REWRITE_TAC[hf_best] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [EXISTS_TAC `i:num` THEN REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `j':num = i` THENL [ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j':num` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HF_BEST_EXT_KEEP = prove
 (`!t P i b. hf_best t P i b /\ (hf_img t (hf_op t i) < P ==> hf_img t (hf_op t i) <= b)
             ==> hf_best t P (i + 1) b`,
  REWRITE_TAC[hf_best] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `j':num = i` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j':num` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let HF_EX_WORD = prove
 (`!P x. P x ==> ?b. word x:int64 = word b /\ P b`,
  MESON_TAC[]);;

let HF_ALLVALID_TAC : tactic =
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_CASES_TAC `j:num = i` THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN REWRITE_TAC[HF_VALID_ALT] THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MATCH_MP_TAC o CONV_RULE NUM_REDUCE_CONV o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `hf_valid`)) (concl th))) THEN
    UNDISCH_TAC `j < i + 1` THEN UNDISCH_TAC `~(j:num = i)` THEN ARITH_TAC];;

(* A refused stop: an operand invalid or an image too big refutes the condition. *)
let HF_STEP_REFUSED_TAC : tactic =
  MATCH_MP_TAC HF_R_REFUSED THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`t:tisa_state`; `i:num`] HF_COND_VALID) THEN
  MP_TAC(SPECL [`t:tisa_state`; `i:num`] HF_COND_IMG) THEN
  REWRITE_TAC[HF_VALID_ALT] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];;

(* b, the best so far, as a number, and the best word as word b. *)
let HF_BEST_NORM_TAC : tactic =
  FIRST_ASSUM(HF_REWR_ALL o check (fun th -> is_eq(concl th) &&
     lhand(concl th) = `tisa_read s (word_add (tisa_base t 7) (word 32)) 8`)) THEN
  FIRST_ASSUM((fun th ->
     let b = rand(concl th) in
     SUBGOAL_THEN (mk_eq(mk_comb(`val:int64->num`, mk_comb(`word:num->int64`, b)), b))
       (fun th' -> HF_REWR_ALL th') THENL
      [MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN MP_TAC(CONJUNCT1(REWRITE_RULE[hf_best] th)) THEN
       FIRST_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) && is_comb(rator(concl th)) &&
         rator(rator(concl th)) = `(<=):num->num->bool` && lhand(concl th) = `P:num`)) THEN
       CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC; ALL_TAC]) o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "hf_best" with _ -> false));;

(* A step that goes on: the invariant for i + 1. *)
let HF_STEP_CONT_TAC : tactic =
  LEAF_FOCUS_TAC TISA_STATE_NORM_TAC THEN HF_FOUND_SPLIT_TAC THEN TRY HF_BEST_NORM_TAC THEN HF_POSTNORM_TAC THEN
  REWRITE_TAC[HF_BOOL_1] THEN REPEAT CONJ_TAC THEN
  FIRST [HF_RO_CHAIN_TAC;
         LEAF_FOCUS_TAC TISA_STATE_NORM_TAC THEN NO_TAC;
         HF_ALLVALID_TAC;
         MATCH_MP_TAC HF_EX_WORD THEN
           FIRST [MATCH_MP_TAC HF_NONE_TO_BEST THEN ASM_REWRITE_TAC[] THEN NO_TAC;
                  MATCH_MP_TAC HF_BEST_EXT_NEW THEN EXISTS_TAC `b:num` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
                  MATCH_MP_TAC HF_BEST_EXT_KEEP THEN ASM_REWRITE_TAC[GSYM NOT_LT] THEN NO_TAC];
         MATCH_MP_TAC HF_NONE_EXT THEN ASM_REWRITE_TAC[] THEN NO_TAC];;

(* Stop symbolic execution at the operand, liveness, and image boundaries.
   The decomposition below is an equation of weakest preconditions for the
   existing program. It changes neither a guard nor a register assignment. *)
let hf_scan_read,hf_scan_live,hf_scan_image,hf_scan_select =
  let seq = `TSeq:tisa_stmt->tisa_stmt->tisa_stmt` in
  let rec take n code =
    if n = 0 then [],code else
    match strip_comb code with
    | h,[first;rest] when h = seq ->
        let block,tail = take (n - 1) rest in first :: block,tail
    | _ -> failwith "hypothesis scan composition" in
  let define name code = new_definition(mk_eq(mk_var(name,type_of code),code)) in
  let block name steps = define name (end_itlist (fun a b -> list_mk_comb(seq,[a;b])) steps) in
  let read,rest = take 7 (rhs(concl hf_step)) in
  let live,rest = take 10 rest in
  let image,select = take 10 rest in
  block "hf_scan_read" read,block "hf_scan_live" live,
  block "hf_scan_image" image,define "hf_scan_select" select;;

let HF_SCAN_STEP_SPLIT = prove
 (`!Q R s. tisa_wp hf_step Q R s <=>
          tisa_wp hf_scan_read
            (\u. tisa_wp hf_scan_live
                   (\v. tisa_wp hf_scan_image (\w. tisa_wp hf_scan_select Q R w) R v) R u) R s`,
  REWRITE_TAC[hf_step;hf_scan_read;hf_scan_live;hf_scan_image;hf_scan_select;TISA_WP_SEQ]);;

let hf_scan_inputs = new_definition
 `hf_scan_inputs t sb P i <=>
    hf_ctx t /\ hf_ante t /\ hf_ro t sb /\
    hf_w t sb 0 = tisa_fword t 22 /\ hf_w t sb 112 = tisa_fword t 23 /\
    hf_w t sb 144 = tisa_read t (tisa_base t 4) 8 /\ hf_w t sb 24 = word P /\
    P <= 2 EXP 61 /\ i < val(tisa_fword t 23)`;;

let hf_scan_stable = new_definition
 `hf_scan_stable t sb P i s <=>
    hf_scan_inv t sb P i s /\ hf_w t s 120 = word i /\ tregs s 9 = word 1`;;

let HF_SCAN_STABLE_SETREG = prove
 (`!t sb P i s r v. hf_scan_stable t sb P i s /\ ~(r = 0) /\ ~(r = 9)
      ==> hf_scan_stable t sb P i (tisa_setreg r v s)`,
  REWRITE_TAC[hf_scan_stable;hf_scan_inv;hf_keep;HF_W_SETREG;TISA_TREGS_SETREG] THEN
  MESON_TAC[HF_RO_SETREG]);;

let HF_SCAN_STABLE_STORE = prove
 (`!t sb P i s off v. hf_ctx t /\ hf_scan_stable t sb P i s /\ (off = 160 \/ off = 168)
      ==> hf_scan_stable t sb P i (tisa_store (word_add (tisa_base t 7) (word off)) 8 v s)`,
  let reads = [0;8;16;24;32;40;48;56;64;88;96;104;112;120;144;176] in
  let defs = [hf_scan_stable;hf_scan_inv;hf_scan_keeps;TISA_TREGS_STORE] @ HF_KEEP_EXPAND in
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    (DISJ_CASES_THEN SUBST1_TAC))) THENL
  [HF_WORD_FRAME_TAC 160 reads defs;HF_WORD_FRAME_TAC 168 reads defs]);;

let HF_SCAN_FRAME_TAC : tactic =
  REPEAT((MATCH_MP_TAC HF_SCAN_STABLE_SETREG THEN REWRITE_TAC[ARITH_EQ]) ORELSE
         (MATCH_MP_TAC HF_SCAN_STABLE_STORE THEN ASM_REWRITE_TAC[ARITH_EQ])) THEN
  FIRST_ASSUM ACCEPT_TAC;;

let HF_SCAN_BLOCK_PREP_TAC : tactic =
  FIRST_ASSUM((REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) o
    REWRITE_RULE([hf_scan_stable;hf_scan_inv;hf_scan_keeps] @ HF_KEEP_EXPAND) o
    check (hf_const_app "hf_scan_stable" o concl)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hf_w;WORD_ADD_0]) THEN HF_PREP_TAC `s:tisa_state`;;

let HF_SCAN_READ_WP = prove
 (`!t sb P i s. hf_scan_inputs t sb P i /\ hf_scan_stable t sb P i s
      ==> tisa_wp hf_scan_read
          (\u. hf_scan_stable t sb P i u /\ tregs u 10 = word(hf_op t i)) (hf_R t) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hf_scan_inputs] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN HF_SCAN_BLOCK_PREP_TAC THEN
  SUBGOAL_THEN `val(word i:int64) = i` ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN
    MP_TAC(ISPEC `tisa_fword t 23` VAL_BOUND_64) THEN UNDISCH_TAC `i < val(tisa_fword t 23)` THEN ARITH_TAC;
    ALL_TAC] THEN
  HF_N1_TAC THEN REWRITE_TAC[hf_scan_read] THEN LEAF_FOCUS_TAC TISA_VCG_TAC THEN
  REPEAT HF_RO_ONE_TAC THEN ASM_REWRITE_TAC[HF_OP_READ] THEN
  REPEAT CONJ_TAC THEN FIRST [HF_SCAN_FRAME_TAC;ASM_REWRITE_TAC[]]);;

let HF_SCAN_LIVE_WP = prove
 (`!t sb P i s. hf_scan_inputs t sb P i /\ hf_scan_stable t sb P i s /\
       tregs s 10 = word(hf_op t i)
      ==> tisa_wp hf_scan_live
          (\u. hf_scan_stable t sb P i u /\ tregs u 10 = word(hf_op t i) /\
               hf_op t i < val(tisa_read t (tisa_base t 4) 8) /\
               tisa_read t (word_add (tisa_base t 5) (word(8 * hf_op t i))) 8 = word 0) (hf_R t) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hf_scan_inputs] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN HF_SCAN_BLOCK_PREP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HF_OP_VAL]) THEN
  REWRITE_TAC[hf_scan_live] THEN LEAF_FOCUS_TAC TISA_VCG_TAC THEN
  REPEAT HF_RO_ONE_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[HF_OP_VAL]) THEN REWRITE_TAC[HF_OP_VAL] THEN
  FIRST [HF_STEP_REFUSED_TAC THEN NO_TAC;
         REPEAT CONJ_TAC THEN FIRST [HF_SCAN_FRAME_TAC;
           ASM_REWRITE_TAC[TISA_TREGS_SETREG;TISA_TREGS_STORE;ARITH_EQ] THEN NO_TAC]]);;

let HF_SCAN_IMAGE_WP = prove
 (`!t sb P i s. hf_scan_inputs t sb P i /\ hf_scan_stable t sb P i s /\
       tregs s 10 = word(hf_op t i) /\ hf_op t i < val(tisa_read t (tisa_base t 4) 8) /\
       tisa_read t (word_add (tisa_base t 5) (word(8 * hf_op t i))) 8 = word 0
      ==> tisa_wp hf_scan_image
          (\u. hf_scan_stable t sb P i u /\ hf_valid t (hf_op t i) /\
               hf_img t (hf_op t i) < 2 EXP 61 /\ tregs u 10 = word(hf_img t (hf_op t i))) (hf_R t) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hf_scan_inputs] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN HF_SCAN_BLOCK_PREP_TAC THEN
  SUBGOAL_THEN `val(word_add (word_shl (word(hf_op t i):int64) 2) (word(hf_op t i))) = 5 * hf_op t i`
    (LABEL_TAC "scaled-operand") THENL
   [MATCH_MP_TAC HF_FIVE THEN MP_TAC(ISPEC `tisa_len t 3` VAL_BOUND_64) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[hf_scan_image] THEN LEAF_FOCUS_TAC TISA_VCG_TAC THEN
  REPEAT HF_RO_ONE_TAC THEN USE_THEN "scaled-operand" HF_REWR_ALL THEN
  HF_REWR_ALL HF_IMG_READ THEN HF_REWR_ALL HF_IMG_VAL THEN HF_REWR_ALL HF_VAL_TOP THEN
  FIRST [HF_STEP_REFUSED_TAC THEN NO_TAC;
         REWRITE_TAC[HF_VALID_ALT] THEN CONV_TAC NUM_REDUCE_CONV THEN
         REPEAT CONJ_TAC THEN FIRST [HF_SCAN_FRAME_TAC;
           ASM_REWRITE_TAC[TISA_TREGS_SETREG;TISA_TREGS_STORE;ARITH_EQ;HF_IMG_READ] THEN NO_TAC]]);;

let hf_select_prepare,hf_select_branch =
  let seq = `TSeq:tisa_stmt->tisa_stmt->tisa_stmt` in
  let rec take left program =
    if left = 0 then [],program else
    match strip_comb program with
    | h,[first;rest] when h = seq ->
        let portion,tail = take (left - 1) rest in first :: portion,tail
    | _ -> failwith "selection prefix" in
  let steps,branch = take 4 (rhs(concl hf_scan_select)) in
  let prepare = end_itlist (fun a b -> list_mk_comb(seq,[a;b])) steps in
  new_definition(mk_eq(`hf_select_prepare:tisa_stmt`,prepare)),
  new_definition(mk_eq(`hf_select_branch:tisa_stmt`,branch));;

let HF_SELECT_WP_SPLIT = prove
 (`!Q R s. tisa_wp hf_scan_select Q R s <=>
     tisa_wp hf_select_prepare (\u. tisa_wp hf_select_branch Q R u) R s`,
  REWRITE_TAC[hf_scan_select;hf_select_prepare;hf_select_branch;TISA_WP_SEQ]);;

let HF_SELECT_PREPARE_WP = prove
 (`!t sb P i s. hf_scan_inputs t sb P i /\ hf_scan_stable t sb P i s /\
       hf_img t (hf_op t i) < 2 EXP 61 /\ tregs s 10 = word(hf_img t (hf_op t i))
       ==> tisa_wp hf_select_prepare
          (\u. hf_scan_stable t sb P i u /\ tregs u 10 = word(hf_img t (hf_op t i)) /\
               tregs u 11 = (if hf_img t (hf_op t i) < P then word 1 else word 0)) (hf_R t) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hf_scan_inputs] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN HF_SCAN_BLOCK_PREP_TAC THEN
  SUBGOAL_THEN `val(word P:int64) = P /\ val(word(hf_img t (hf_op t i)):int64) = hf_img t (hf_op t i)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[hf_select_prepare] THEN LEAF_FOCUS_TAC TISA_VCG_TAC THEN
  REPEAT CONJ_TAC THEN FIRST
   [HF_SCAN_FRAME_TAC THEN NO_TAC;
    ASM_REWRITE_TAC[TISA_TREGS_SETREG;TISA_TREGS_STORE;ARITH_EQ]]);;

let HF_WORK_ACCESS = prove
 (`!t s p off.
     hf_ctx t /\ hf_ro t s /\ tregs s p = tisa_base t 7 /\ off + 8 <= 256
     ==> tisa_inside s 7 (tisa_ea s p (&off)) 8`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let context = ASSUME `hf_ctx t` in
  let region = MP (SPECL [`t:tisa_state`;`s:tisa_state`;`7`] HF_RO_REGION)
    (end_itlist CONJ [context;ASSUME `hf_ro t s`;ARITH_RULE `7 < 8`]) in
  let span = find (fun th -> concl th = `256 <= val(tisa_len t 7)`)
    (CONJUNCTS(MATCH_MP HF_EXPAND_CTX context)) in
  REWRITE_TAC[tisa_inside;tisa_ea;region;ASSUME `tregs s p = tisa_base t 7`;
              INT_OF_NUM_ADD;INT_OF_NUM_LE] THEN
  MP_TAC span THEN ASM_ARITH_TAC);;

let HF_WORK_LOAD_BASE_INSTR = prove
 (`!t s d. hf_ctx t /\ hf_ro t s
     ==> tisa_instr (TLoadFrame TyPtr d 14) s = TCont(tisa_setreg d (tisa_base t 7) s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  let pre = ASSUME `hf_ctx t /\ hf_ro t s` in
  let region = MP (SPECL [`t:tisa_state`;`s:tisa_state`;`7`] HF_RO_REGION)
    (end_itlist CONJ [CONJUNCT1 pre;CONJUNCT2 pre;ARITH_RULE `7 < 8`]) in
  let base = CONV_RULE NUM_REDUCE_CONV (SPECL [`s:tisa_state`;`7`] tisa_base) in
  REWRITE_TAC[tisa_instr;tisa_norm;TISA_TY_DISTINCT_ALL;GSYM base;region]);;

let HF_WORK_LOAD_INSTR = prove
 (`!t s d p off.
     hf_ctx t /\ hf_ro t s /\ tregs s p = tisa_base t 7 /\ off + 8 <= 256
     ==> tisa_instr (TLoad TyU64 8 7 d p (&off)) s =
         TCont(tisa_setreg d (hf_w t s off) s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  let pre = ASSUME `hf_ctx t /\ hf_ro t s /\ tregs s p = tisa_base t 7 /\ off + 8 <= 256` in
  let inside = MP (SPECL [`t:tisa_state`;`s:tisa_state`;`p:num`;`off:num`] HF_WORK_ACCESS) pre in
  REWRITE_TAC[tisa_instr;inside;TISA_TY_DISTINCT_ALL;tisa_norm;tisa_ea;
    CONJUNCT1(CONJUNCT2(CONJUNCT2 pre));TISA_IWORD_OFFSET;hf_w]);;

let HF_WORK_STORE_INSTR = prove
 (`!t s p off v.
     hf_ctx t /\ hf_ro t s /\ tregs s p = tisa_base t 7 /\ off + 8 <= 256
     ==> tisa_instr (TStore 8 7 p (&off) v) s =
         TCont(tisa_store (word_add (tisa_base t 7) (word off)) 8 (tregs s v) s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  let pre = ASSUME `hf_ctx t /\ hf_ro t s /\ tregs s p = tisa_base t 7 /\ off + 8 <= 256` in
  let inside = MP (SPECL [`t:tisa_state`;`s:tisa_state`;`p:num`;`off:num`] HF_WORK_ACCESS) pre in
  REWRITE_TAC[tisa_instr;inside;tisa_ea;CONJUNCT1(CONJUNCT2(CONJUNCT2 pre));TISA_IWORD_OFFSET]);;

(* Resolve only concrete reads and stores in the already validated work span. *)
let HF_WORK_READS_TAC (asl,w) =
  let context = ASSUME `hf_ctx t` in
  let bounds = MATCH_MP HF_CTX_W context in
  let read_step term =
    match strip_comb term with
    | h,[refst;st;off] when h = `hf_w` && refst = `t:tisa_state` && is_numeral off ->
        (match strip_comb st with
        | f,[a;n;v;old] when f = `tisa_store` && n = `8` ->
            let off' = match strip_comb a with
              | g,[b;k] when g = `word_add:int64->int64->int64` && b = `tisa_base t 7` ->
                  let wh,args = strip_comb k in
                  if wh = `word:num->int64` && length args = 1 && is_numeral(hd args)
                  then hd args else failwith "work address"
              | _ -> failwith "work address" in
            let law = if off = off' then
                SPECL [refst;old;off;v] HF_W_STORE_SAME
              else SPECL [refst;old;off;off';v] HF_W_STORE_APART in
            let geometry = EQT_ELIM(NUM_REDUCE_CONV(rand(lhand(concl law)))) in
            MP law (CONJ bounds geometry)
        | _ -> failwith "work store")
    | _ -> failwith "work read" in
  CONV_TAC(TOP_DEPTH_CONV(REWR_CONV HF_W_SETREG ORELSEC read_step)) (asl,w);;

let HF_WORK_NORM_TAC =
  REWRITE_TAC[TISA_TREGS_SETREG;TISA_TREGS_STORE;ARITH_EQ] THEN HF_WORK_READS_TAC THEN
  ASM_REWRITE_TAC[TISA_BOOL_COND01;TISA_COND01_EQ_0;HF_BOOL_1;HF_BOOL_2;
                  VAL_WORD_0;VAL_WORD_1;HF_IMG_VAL];;

let rec HF_WORK_EXEC_TAC (asl,w) =
  let head,args = strip_comb w in
  if is_cond w then
    let test = fst(dest_cond w) in
    (ASM_CASES_TAC test THEN ASM_REWRITE_TAC[] THEN HF_WORK_EXEC_TAC) (asl,w)
  else if head <> `tisa_wp` then ALL_TAC (asl,w)
  else
    let cmd,parts = strip_comb(hd args) and st = last args in
    if cmd = `TSeq` then (GEN_REWRITE_TAC I [TISA_WP_SEQ] THEN HF_WORK_EXEC_TAC) (asl,w)
    else if cmd = `TSkip` then (GEN_REWRITE_TAC I [TISA_WP_SKIP] THEN BETA_TAC) (asl,w)
    else if cmd = `TIf` then
      (GEN_REWRITE_TAC I [TISA_WP_IF] THEN HF_WORK_NORM_TAC THEN HF_WORK_EXEC_TAC) (asl,w)
    else if cmd = `TInstr` then
      let instr,ops = strip_comb(hd parts) in
      let t = `t:tisa_state` in
      let offset tm = match strip_comb tm with
        | h,[i] when h = `int_of_num` && is_numeral i -> i
        | _ -> failwith "nonconstant work offset" in
      let step law =
        SUBGOAL_THEN (lhand(concl law))
          (fun th -> GEN_REWRITE_TAC I [TISA_WP_INSTR] THEN
                     REWRITE_TAC[MP law th;TISA_RWP_CONT] THEN BETA_TAC) THENL
         [HF_WORK_NORM_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN HF_RO_CHAIN_TAC;
          HF_WORK_EXEC_TAC] in
      (match instr,ops with
       | h,[ty;d;n] when h = `TLoadFrame` && ty = `TyPtr` && n = `14` ->
           step(SPECL [t;st;d] HF_WORK_LOAD_BASE_INSTR)
       | h,[ty;w;r;d;p;off] when h = `TLoad` && ty = `TyU64` && w = `8` && r = `7` ->
           step(SPECL [t;st;d;p;offset off] HF_WORK_LOAD_INSTR)
       | h,[w;r;p;off;v] when h = `TStore` && w = `8` && r = `7` ->
           step(SPECL [t;st;p;offset off;v] HF_WORK_STORE_INSTR)
       | h,_ when mem h [`TImm`;`TCmp`;`TShift`;`TBin`] ->
           GEN_REWRITE_TAC I [TISA_WP_INSTR] THEN
           REWRITE_TAC([tisa_instr;TISA_RWP_CONT] @ TISA_INSTR_REWRS) THEN
           BETA_TAC THEN HF_WORK_EXEC_TAC
       | _ -> failwith "unexpected instruction in work-span proof") (asl,w)
    else failwith "unexpected statement in work-span proof";;

let hf_select_view = new_definition
 `hf_select_view t P i s u <=>
    hf_ro t u /\ hf_keep hf_scan_keeps t s u /\
    hf_w t u 120 = hf_w t s 120 /\ tregs u 9 = tregs s 9 /\
    (if hf_img t (hf_op t i) < P /\
          (hf_w t s 40 = word 0 \/ val(hf_w t s 32) < hf_img t (hf_op t i))
     then hf_w t u 40 = word 1 /\ hf_w t u 32 = word(hf_img t (hf_op t i))
     else hf_w t u 40 = hf_w t s 40 /\ hf_w t u 32 = hf_w t s 32)`;;

let HF_SELECT_BRANCH_VIEW_WP = prove
 (`!t sb P i s.
     hf_ctx t /\ hf_scan_stable t sb P i s /\
     tregs s 10 = word(hf_img t (hf_op t i)) /\
     tregs s 11 = (if hf_img t (hf_op t i) < P then word 1 else word 0)
     ==> tisa_wp hf_select_branch (hf_select_view t P i s) (hf_R t) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let stable = REWRITE_RULE[hf_scan_stable;hf_scan_inv] (ASSUME `hf_scan_stable t sb P i s`) in
  let facts = CONJUNCTS(CONJUNCT1 stable) in
  let geometry = CONJUNCTS(MATCH_MP HF_EXPAND_CTX (ASSUME `hf_ctx t`)) in
  MAP_EVERY (fun wanted -> ASSUME_TAC(find (fun th -> concl th = wanted) geometry))
    [`256 <= val(tisa_len t 7)`;`val(tisa_base t 7) + val(tisa_len t 7) < 2 EXP 64`] THEN
  ASSUME_TAC(hd facts) THEN
  DISJ_CASES_THEN (ASSUME_TAC o CONJUNCT1) (last facts) THEN
  ASM_CASES_TAC `hf_img t (hf_op t i) < P` THEN
  ASM_CASES_TAC `val(hf_w t s 32) < hf_img t (hf_op t i)` THEN
  REWRITE_TAC[hf_select_branch] THEN HF_WORK_EXEC_TAC THEN
  REWRITE_TAC([hf_select_view;hf_scan_keeps] @ HF_KEEP_EXPAND) THEN HF_WORK_NORM_TAC THEN
  HF_RO_CHAIN_TAC);;

let HF_SELECT_BEST_NEXT = prove
 (`!t P i (f:int64) (w:int64) (f':int64) (w':int64).
     P <= 2 EXP 61 /\
     (f = word 0 /\ hf_none t P i \/ f = word 1 /\ ?b. w = word b /\ hf_best t P i b) /\
     (if hf_img t (hf_op t i) < P /\
           (f = word 0 \/ val w < hf_img t (hf_op t i))
      then f' = word 1 /\ w' = word(hf_img t (hf_op t i))
      else f' = f /\ w' = w)
     ==> f' = word 0 /\ hf_none t P (i + 1) \/
         f' = word 1 /\ ?b'. w' = word b' /\ hf_best t P (i + 1) b'`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (DISJ_CASES_THEN2 (CONJUNCTS_THEN ASSUME_TAC)
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:num` (CONJUNCTS_THEN ASSUME_TAC))))
    MP_TAC)) THENL
   [ASM_CASES_TAC `hf_img t (hf_op t i) < P` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THENL
     [DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `hf_img t (hf_op t i)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HF_NONE_TO_BEST THEN ASM_REWRITE_TAC[];
      DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HF_NONE_EXT THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `val(word b:int64) = b` ASSUME_TAC THENL
     [MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN
      MP_TAC(CONJUNCT1(REWRITE_RULE[hf_best] (ASSUME `hf_best t P i b`))) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `hf_img t (hf_op t i) < P /\ b < hf_img t (hf_op t i)` THEN
    ASM_REWRITE_TAC[HF_BOOL_1] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THENL
     [DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `hf_img t (hf_op t i)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HF_BEST_EXT_NEW THEN ASM_MESON_TAC[];
      DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `b:num` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HF_BEST_EXT_KEEP THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[NOT_LT]]]);;

let HF_SELECT_KEEP_TRANS = prove
 (`!t sb s u. hf_keep hf_scan_keeps t sb s /\ hf_keep hf_scan_keeps t s u
      ==> hf_keep hf_scan_keeps t sb u`,
  REWRITE_TAC[hf_keep] THEN MESON_TAC[]);;

let HF_SELECT_VALID_APPEND = prove
 (`!t i.
     (!j. j < i ==> hf_valid t (hf_op t j) /\ hf_img t (hf_op t j) < 2 EXP 61) /\
     hf_valid t (hf_op t i) /\ hf_img t (hf_op t i) < 2 EXP 61
     ==> !j. j < i + 1 ==> hf_valid t (hf_op t j) /\ hf_img t (hf_op t j) < 2 EXP 61`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `j:num = i` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN ASM_ARITH_TAC);;

let HF_SELECT_VIEW_NEXT = prove
 (`!t sb P i s u.
     P <= 2 EXP 61 /\ hf_scan_stable t sb P i s /\
     hf_valid t (hf_op t i) /\ hf_img t (hf_op t i) < 2 EXP 61 /\ hf_select_view t P i s u
     ==> hf_w t u 120 = word i /\ tisa_bool (tregs u 9) /\
         (tregs u 9 = word 0 ==> F) /\
         (~(tregs u 9 = word 0) ==> hf_scan_inv t sb P (i + 1) u)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let state = CONJUNCTS(REWRITE_RULE[hf_scan_stable] (ASSUME `hf_scan_stable t sb P i s`)) in
  let prior = CONJUNCTS(REWRITE_RULE[hf_scan_inv] (hd state)) in
  let view = CONJUNCTS(REWRITE_RULE[hf_select_view] (ASSUME `hf_select_view t P i s u`)) in
  let keep = MP (SPECL [`t:tisa_state`;`sb:tisa_state`;`s:tisa_state`;`u:tisa_state`] HF_SELECT_KEEP_TRANS)
    (CONJ (el 1 prior) (el 1 view)) in
  let valid = MP (SPECL [`t:tisa_state`;`i:num`] HF_SELECT_VALID_APPEND)
    (end_itlist CONJ [el 2 prior;ASSUME `hf_valid t (hf_op t i)`;
                      ASSUME `hf_img t (hf_op t i) < 2 EXP 61`]) in
  let choice = MP (SPECL [`t:tisa_state`;`P:num`;`i:num`;`hf_w t s 40`;`hf_w t s 32`;
    `hf_w t u 40`;`hf_w t u 32`] HF_SELECT_BEST_NEXT)
    (end_itlist CONJ [ASSUME `P <= 2 EXP 61`;last prior;last view]) in
  REWRITE_TAC[hf_scan_inv;HF_BOOL_1;TRANS (el 2 view) (el 1 state);
    TRANS (el 3 view) (el 2 state);hd view;keep;valid;choice]);;

let HF_SCAN_CONTINUE name rule : tactic = fun (asl,goal) ->
  let continuation = el 1 (snd(strip_comb goal)) in
  let step = SPEC continuation (MATCH_MP HF_WP_POST rule) in
  try (MATCH_MP_TAC step THEN BETA_TAC) (asl,goal) with Failure cause ->
    failwith (name ^ ": " ^ cause ^ "\n" ^ string_of_term goal);;

let HF_SCAN_SELECT_WP = prove
 (`!t sb P i s. hf_scan_inputs t sb P i /\ hf_scan_stable t sb P i s /\
       hf_valid t (hf_op t i) /\ hf_img t (hf_op t i) < 2 EXP 61 /\
       tregs s 10 = word(hf_img t (hf_op t i))
      ==> tisa_wp hf_scan_select
          (\u. hf_w t u 120 = word i /\ tisa_bool (tregs u 9) /\
               (tregs u 9 = word 0 ==> F) /\
               (~(tregs u 9 = word 0) ==> hf_scan_inv t sb P (i + 1) u)) (hf_R t) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let ctx = CONJUNCTS(REWRITE_RULE[hf_scan_inputs] (ASSUME `hf_scan_inputs t sb P i`)) in
  let head = MP
    (SPECL [`t:tisa_state`;`sb:tisa_state`;`P:num`;`i:num`;`s:tisa_state`] HF_SELECT_PREPARE_WP)
    (end_itlist CONJ (map ASSUME [`hf_scan_inputs t sb P i`;`hf_scan_stable t sb P i s`;
      `hf_img t (hf_op t i) < 2 EXP 61`;`tregs s 10 = word(hf_img t (hf_op t i))`])) in
  REWRITE_TAC[HF_SELECT_WP_SPLIT] THEN
  HF_SCAN_CONTINUE "selection preparation" head THEN
  X_GEN_TAC `prepared:tisa_state` THEN DISCH_THEN(fun facts ->
    let branch = MP
      (SPECL [`t:tisa_state`;`sb:tisa_state`;`P:num`;`i:num`;`prepared:tisa_state`]
        HF_SELECT_BRANCH_VIEW_WP) (CONJ (hd ctx) facts) in
    HF_SCAN_CONTINUE "selection branch" branch THEN
    X_GEN_TAC `u:tisa_state` THEN DISCH_THEN(fun view ->
      let next = SPECL [`t:tisa_state`;`sb:tisa_state`;`P:num`;`i:num`;
        `prepared:tisa_state`;`u:tisa_state`] HF_SELECT_VIEW_NEXT in
      let facts = end_itlist CONJ [el 7 ctx;CONJUNCT1 facts;
        ASSUME `hf_valid t (hf_op t i)`;ASSUME `hf_img t (hf_op t i) < 2 EXP 61`;view] in
      let result = MP next facts in
      (fun ((_,goal) as gl) ->
        try ACCEPT_TAC(REWRITE_RULE[] result) gl with Failure _ ->
          failwith("selection result: " ^ string_of_term goal ^
            "\nproved: " ^ string_of_term(concl result))))));;

let HF_STEP_WP = prove
 (hf_step_goal,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `hf_scan_inputs t sb P i /\ hf_scan_stable t sb P i s` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[hf_scan_inputs;hf_scan_stable];ALL_TAC] THEN
  REWRITE_TAC[HF_SCAN_STEP_SPLIT] THEN
  MP_TAC(SPECL [`t:tisa_state`;`sb:tisa_state`;`P:num`;`i:num`;`s:tisa_state`] HF_SCAN_READ_WP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(HF_SCAN_CONTINUE "read operand") THEN
  X_GEN_TAC `u:tisa_state` THEN BETA_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t:tisa_state`;`sb:tisa_state`;`P:num`;`i:num`;`u:tisa_state`] HF_SCAN_LIVE_WP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(HF_SCAN_CONTINUE "check operand liveness") THEN
  X_GEN_TAC `v:tisa_state` THEN BETA_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t:tisa_state`;`sb:tisa_state`;`P:num`;`i:num`;`v:tisa_state`] HF_SCAN_IMAGE_WP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(HF_SCAN_CONTINUE "read operand image") THEN
  X_GEN_TAC `w:tisa_state` THEN BETA_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[] HF_SCAN_SELECT_WP) THEN ASM_REWRITE_TAC[]);;

let HF_SCAN_INV_SETREG = prove
 (`!t sb P i s x v. hf_scan_inv t sb P i s /\ ~(x = 0) ==> hf_scan_inv t sb P i (tisa_setreg x v s)`,
  REWRITE_TAC[hf_scan_inv;hf_keep;HF_W_SETREG] THEN MESON_TAC[HF_RO_SETREG]);;

let HF_SCAN_INV_STORE = prove
 (`!t sb P i s v. hf_ctx t /\ hf_scan_inv t sb P i s
      ==> hf_scan_inv t sb P i (tisa_store (word_add (tisa_base t 7) (word 120)) 8 v s)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  HF_WORD_FRAME_TAC 120 [0;8;16;24;32;40;48;56;64;88;96;104;112;144;176]
    ([hf_scan_inv;hf_scan_keeps] @ HF_KEEP_EXPAND));;

let HF_SCAN_INV_RO = prove
 (`!t sb P i s. hf_scan_inv t sb P i s ==> hf_ro t s /\ hf_w t s 112 = hf_w t sb 112`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  let inv = REWRITE_RULE[hf_scan_inv] (ASSUME `hf_scan_inv t sb P i s`) in
  let keep = SPEC `112` (REWRITE_RULE[hf_keep] (CONJUNCT1(CONJUNCT2 inv))) in
  REWRITE_TAC[CONJUNCT1 inv] THEN MATCH_MP_TAC keep THEN
  REWRITE_TAC[hf_scan_keeps;MEM] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let hf_scan_keeps0 = new_definition
 `hf_scan_keeps0 = [0; 8; 16; 24; 48; 56; 64; 88; 96; 104; 144; 176]`;;

(* What a scan that goes on leaves: every operand checked, found/best for   *)
(* all n operands, the words it keeps.                                        *)
let hf_scan_post = new_definition
 `hf_scan_post t sa P s <=>
    hf_ro t s /\ hf_keep hf_scan_keeps0 t sa s /\
    (!j. j < val(tisa_fword t 23) ==> hf_valid t (hf_op t j) /\ hf_img t (hf_op t j) < 2 EXP 61) /\
    (hf_w t s 40 = word 0 /\ hf_none t P (val(tisa_fword t 23)) \/
     hf_w t s 40 = word 1 /\ ?b. hf_w t s 32 = word b /\ hf_best t P (val(tisa_fword t 23)) b)`;;

let hf_scan_goal =
 `!t sa P Q.
     hf_ctx t /\ hf_ante t /\ hf_ro t sa /\
     hf_w t sa 0 = tisa_fword t 22 /\ hf_w t sa 8 = tisa_fword t 23 /\
     hf_w t sa 144 = tisa_read t (tisa_base t 4) 8 /\ hf_w t sa 24 = word P /\ P <= 2 EXP 61 /\
     (!s. hf_scan_post t sa P s ==> Q s)
     ==> tisa_wp hf_scan Q (hf_R t) sa`;;

(* A goal on a symbolic state: prove facts of it, then name it. *)
let HF_NAME_STATE_TAC (v:term) (facts:term) (prove_tac:tactic) : tactic = fun (asl,w) ->
  let st = rand w in
  (SUBGOAL_THEN (vsubst [st, v] facts) MP_TAC THENL
    [prove_tac; SPEC_TAC(st, v) THEN GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)])
  (asl,w);;

(* The scan: n steps under the big-while rule; a scan that goes on leaves   *)
(* hf_scan_post.                                                             *)
let HF_SCAN_WP = prove
 (hf_scan_goal,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "Q" o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `hf_scan_post`)) (concl th))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hf_w]) THEN HF_PREP_TAC `sa:tisa_state` THEN
  REWRITE_TAC[hf_scan] THEN LEAF_FOCUS_TAC TISA_VCG_TAC THEN
  HF_NAME_STATE_TAC `sb:tisa_state`
   `hf_ro t sb /\ hf_w t sb 40 = word 0 /\ hf_w t sb 112 = tisa_fword t 23 /\
    hf_w t sb 0 = tisa_fword t 22 /\ hf_w t sb 144 = tisa_read t (tisa_base t 4) 8 /\
    hf_w t sb 24 = word P /\ hf_keep hf_scan_keeps0 t sa sb`
   (REWRITE_TAC([hf_scan_keeps0; hf_w] @ HF_KEEP_EXPAND) THEN REWRITE_TAC[WORD_ADD_0] THEN
    REPEAT CONJ_TAC THEN TRY HF_RO_CHAIN_TAC THEN LEAF_FOCUS_TAC TISA_STATE_NORM_TAC) THEN
  MP_TAC(ISPECL [`t:tisa_state`; `112`; `120`; `hf_step`; `\i s. hf_scan_inv t sb P i s`;
                 `\s:tisa_state. F`; `hf_R t`; `sb:tisa_state`; `val(tisa_fword t 23)`] HF_BIG_W_B) THEN
  BETA_TAC THEN REWRITE_TAC[WORD_VAL] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPEC `tisa_len t 6` VAL_BOUND_64) THEN
      UNDISCH_TAC `8 * (val (tisa_fword t 22) + val (tisa_fword t 23)) <= val (tisa_len t 6)` THEN
      ARITH_TAC;
      REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HF_SCAN_INV_RO) THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HF_SCAN_INV_SETREG THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HF_SCAN_INV_STORE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[hf_scan_inv; hf_keep; hf_none; LT] THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`t:tisa_state`; `sb:tisa_state`; `P:num`; `i:num`; `s:tisa_state`] HF_STEP_WP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o MATCH_MP HF_WP_POST) THEN
      REWRITE_TAC[] THEN MESON_TAC[]];
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP HF_WP_POST) THEN X_GEN_TAC `s:tisa_state` THEN
    BETA_TAC THEN DISCH_TAC THEN REMOVE_THEN "Q" MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "hf_scan_inv"
                                            with _ -> false)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "hf_keep"
                                            with _ -> false)) THEN
    REWRITE_TAC([hf_scan_post; hf_scan_inv; hf_scan_keeps; hf_scan_keeps0] @ HF_KEEP_EXPAND) THEN
    REPEAT STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[hf_w; WORD_ADD_0]) THEN
    ASM_SIMP_TAC[hf_w; WORD_ADD_0] THEN
    TRY(DISJ2_TAC THEN EXISTS_TAC `b:num` THEN ASM_REWRITE_TAC[])]);;
