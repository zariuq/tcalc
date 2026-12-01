needs "native/leaves/hyps_find/hyps_find_program.ml";;
needs "native/leaves/hyps_find/hyps_find_lookup.ml";;
needs "native/leaves/hyps_find/hyps_find_scan.ml";;
needs "native/hol/tisa_receipt.ml";;

(* The outer walk has already built precisely the images at or above the
   current bound. Prepending the greatest image below it lowers the bound. *)
let hf_suffix = new_definition
 `hf_suffix (images:num list) bound ids <=>
    PAIRWISE (<) ids /\ (!x. MEM x ids <=> MEM x images /\ bound <= x)`;;

let HF_SUFFIX_INITIAL = prove
 (`!images bound. (!x. MEM x images ==> x < bound) ==> hf_suffix images bound []`,
  REWRITE_TAC[hf_suffix;PAIRWISE;MEM] THEN MESON_TAC[NOT_LE]);;

let HF_SUFFIX_EXTEND = prove
 (`!images bound ids best.
     hf_suffix images bound ids /\ best < bound /\ MEM best images /\
     (!x. MEM x images /\ x < bound ==> x <= best)
     ==> hf_suffix images best (CONS best ids)`,
  REWRITE_TAC[hf_suffix;PAIRWISE;GSYM ALL_MEM;MEM] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_MESON_TAC[LE_REFL;NOT_LT;LE_ANTISYM;
    ARITH_RULE `b < p /\ p <= x ==> b < x`;ARITH_RULE `b < p /\ p <= x ==> b <= x`]);;

let HF_SUFFIX_COMPLETE = prove
 (`!images bound ids.
     hf_suffix images bound ids /\ (!x. MEM x images ==> bound <= x)
     ==> hf_suffix images 0 ids`,
  REWRITE_TAC[hf_suffix;LE_0] THEN MESON_TAC[]);;

let HF_SUFFIX_BOUND = prove
 (`!images bound ids next.
     hf_suffix images bound ids /\ MEM next images /\ next < bound
     ==> LENGTH ids < LENGTH images`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hf_suffix] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`CONS next (ids:num list)`;`images:num list`] HF_DISTINCT_LENGTH) THEN
  REWRITE_TAC[PAIRWISE;GSYM ALL_MEM;MEM;LENGTH] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `n < b /\ b <= x ==> n < x`];ARITH_TAC]);;

let HF_LIST_ROW_BOUND = prove
 (`!t ids row. hf_list t row ids ==> row < val(intern_count t)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[hf_list] THEN MESON_TAC[]);;

let HF_CONS_KEY = prove
 (`!t row head ids. hf_list t row (CONS head ids) <=>
     row < val(intern_count t) /\ head < 2 EXP 61 /\
     ?tail. intern_has t row (word(6 + 8 * head)) (word tail) /\ hf_list t tail ids`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hf_list;intern_has] THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `val(intern_word t (2 * row + 1))` THEN ASM_REWRITE_TAC[WORD_VAL];
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `tail:num` STRIP_ASSUME_TAC o check (is_exists o concl)) THEN
    ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `val(word tail:int64) = tail` SUBST1_TAC THENL
     [MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN
      MP_TAC(MATCH_MP HF_LIST_ROW_BOUND (ASSUME `hf_list t tail ids`)) THEN
      MP_TAC(ISPEC `intern_count t:int64` VAL_BOUND_64) THEN ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC]]);;

(* A missing cell is decisive. Every representation of the complete answer
   contains the required suffix, and interning fixes its tail's row ID. *)
let HF_SUFFIX_KEY_PRESENT = prove
 (`!t images head ids tail result whole.
     intern_ok t /\ hf_list t tail ids /\ hf_suffix images head (CONS head ids) /\
     hf_list t result whole /\ hf_suffix images 0 whole
     ==> ?row. row < val(intern_count t) /\
               intern_has t row (word(6 + 8 * head)) (word tail)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hf_suffix;LE_0] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`whole:num list`;`head:num`;`ids:num list`] HF_SORTED_SUFFIX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `pre:num list` SUBST_ALL_TAC) THEN
  let whole_list = ASSUME `hf_list t result (APPEND (pre:num list) (CONS head ids))` in
  MP_TAC(MATCH_MP HF_LIST_APPEND whole_list) THEN
  DISCH_THEN(X_CHOOSE_THEN `row:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `tail':num` STRIP_ASSUME_TAC)) o REWRITE_RULE[HF_CONS_KEY])) THEN
  SUBGOAL_THEN `tail':num = tail` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC HF_LIST_UNIQUE THEN MAP_EVERY EXISTS_TAC [`t:tisa_state`;`ids:num list`] THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `row:num` THEN ASM_REWRITE_TAC[]]);;

let hf_round_images = new_definition
 `hf_round_images t = MAP (hf_img t) (hf_ops t)`;;

let hf_round_fixed = new_definition
 `hf_round_fixed t s <=>
    hf_ro t s /\ hf_w t s 0 = tisa_fword t 22 /\ hf_w t s 8 = tisa_fword t 23 /\
    hf_w t s 88 = intern_count t /\ hf_w t s 96 = word(val(tisa_fword t 23) + 2) /\
    hf_w t s 144 = tisa_read t (tisa_base t 4) 8`;;

let hf_round_suffix = new_definition
 `hf_round_suffix t bound ids <=>
    bound <= 2 EXP 61 /\ PAIRWISE (<) ids /\ ALL (\x. MEM x (hf_round_images t)) ids /\
    ((!x. MEM x (hf_round_images t) ==> x < 2 EXP 61)
     ==> hf_suffix (hf_round_images t) bound ids)`;;

(* Before the initial nil lookup, no images have been read. After any
   successful scan the recorded suffix contains precisely the images at or
   above the bound. Every recorded image is already an operand's image. *)
let hf_round_state = new_definition
 `hf_round_state t i s <=>
     hf_round_fixed t s /\
     (if i = 0 then hf_w t s 176 = word 0 /\ hf_w t s 24 = word(2 EXP 61)
      else hf_w t s 176 = word 1 /\
           ?ids row bound. i = LENGTH ids + 1 /\ hf_round_suffix t bound ids /\
              hf_w t s 16 = word row /\ hf_w t s 24 = word bound /\ hf_list t row ids)`;;

let hf_round_done = new_definition
 `hf_round_done t s <=>
     hf_ro t s /\ hf_cond t /\ hf_found t (val(hf_w t s 16))`;;

let HF_ROUND_LIMIT = prove
 (`!t. hf_ante t ==> val(tisa_fword t 23) + 2 < 2 EXP 62`,
  GEN_TAC THEN REWRITE_TAC[hf_ante] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `tisa_len t 6` VAL_BOUND_64) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let HF_ROUND_STATE_BEFORE_LIMIT = prove
 (`!t i s. hf_round_state t i s ==> i < val(tisa_fword t 23) + 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hf_round_state;hf_round_suffix] THEN ASM_CASES_TAC `i = 0` THEN
  ASM_REWRITE_TAC[] THENL [ARITH_TAC;ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `ids:num list` (X_CHOOSE_THEN `row:num`
    (X_CHOOSE_THEN `bound:num` STRIP_ASSUME_TAC)) o check (is_exists o concl)) THEN
  MP_TAC(SPECL [`ids:num list`;`hf_round_images t`] HF_DISTINCT_LENGTH) THEN
  ASM_REWRITE_TAC[hf_round_images;hf_ops;LENGTH_MAP;LENGTH_LIST_OF_SEQ] THEN ASM_ARITH_TAC);;

let HF_CONDITION_NEEDS_NIL = prove
 (`!t. hf_cond t ==> ?row. row < val(intern_count t) /\ intern_has t row (word 5) (word 0)`,
  GEN_TAC THEN REWRITE_TAC[hf_cond;hf_found] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `l:num` (X_CHOOSE_THEN `ids:num list` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`t:tisa_state`;`ids:num list`;`[]:num list`;`l:num`] HF_LIST_APPEND) THEN
  ASM_REWRITE_TAC[APPEND_NIL;hf_list;intern_has]);;

let HF_ROUND_ENV = prove
 (`!t i s. hf_round_state t i s
           ==> hf_ro t s /\ hf_w t s 96 = word(val(tisa_fword t 23) + 2)`,
  SIMP_TAC[hf_round_state;hf_round_fixed]);;

let HF_ROUND_SETREG = prove
 (`!t i s x v. hf_round_state t i s /\ ~(x = 0)
               ==> hf_round_state t i (tisa_setreg x v s)`,
  REWRITE_TAC[hf_round_state;hf_round_fixed;HF_W_SETREG] THEN MESON_TAC[HF_RO_SETREG]);;

let HF_ROUND_DONE_SETREG = prove
 (`!t s x v. hf_round_done t s /\ ~(x = 0) ==> hf_round_done t (tisa_setreg x v s)`,
  REWRITE_TAC[hf_round_done;HF_W_SETREG] THEN MESON_TAC[HF_RO_SETREG]);;

let HF_ROUND_COUNTER_TAC =
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  HF_WORD_FRAME_TAC 104 [0;8;16;24;88;96;144;176] [hf_round_state;hf_round_fixed;hf_round_done];;

let HF_ROUND_COUNTER = prove
 (`!t i s v. hf_ctx t /\ hf_round_state t i s
       ==> hf_round_state t i (tisa_store (word_add (tisa_base t 7) (word 104)) 8 v s)`,
  HF_ROUND_COUNTER_TAC);;

let HF_ROUND_DONE_COUNTER = prove
 (`!t s v. hf_ctx t /\ hf_round_done t s
       ==> hf_round_done t (tisa_store (word_add (tisa_base t 7) (word 104)) 8 v s)`,
  HF_ROUND_COUNTER_TAC);;

(* The outer loop cannot take its counted-limit exit with a partial list.
   Its continuation invariant records one distinct image per round after nil. *)
let HF_ROUNDS_FROM_ROUND = prove
 (`(!t i s. hf_ctx t /\ hf_ante t /\ i < val(tisa_fword t 23) + 2 /\ hf_round_state t i s /\
       hf_w t s 104 = word i /\ tregs s 9 = word 1
       ==> tisa_wp hf_round
          (\s'. hf_w t s' 104 = word i /\ tisa_bool (tregs s' 9) /\
                (tregs s' 9 = word 0 ==> hf_round_done t s') /\
                (~(tregs s' 9 = word 0) ==> hf_round_state t (i + 1) s'))
          (hf_R t) s)
     ==> !t s. hf_ctx t /\ hf_ante t /\ hf_round_state t 0 s
       ==> tisa_wp (hf_big 1 2 3 4 96 104 hf_round) (hf_round_done t) (hf_R t) s`,
  DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASSUME_TAC(MATCH_MP HF_ROUND_LIMIT (ASSUME `hf_ante t`)) THEN
  STRIP_ASSUME_TAC(MATCH_MP HF_ROUND_ENV (ASSUME `hf_round_state t 0 s`)) THEN
  MP_TAC(ISPECL [`t:tisa_state`;`96`;`104`;`hf_round`;`hf_round_state t`;
     `hf_round_done t`;`hf_R t`;`s:tisa_state`;`val(tisa_fword t 23) + 2`] HF_BIG_W_A) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ANTS_TAC THENL
   [ASM_MESON_TAC[HF_ROUND_ENV;HF_ROUND_SETREG;HF_ROUND_COUNTER;hf_round_done;
                   HF_ROUND_DONE_SETREG;HF_ROUND_DONE_COUNTER];
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP HF_WP_POST) THEN
    BETA_TAC THEN MESON_TAC[HF_ROUND_STATE_BEFORE_LIMIT;LT_REFL]]);;

let hf_finish =
  let _,prog = strip_comb(rhs(concl hyps_find)) in
  let rest node = match strip_comb node with
    | h,[_;b] when h = `TSeq` -> b
    | _ -> failwith "hyps_find phase sequence" in
  new_definition(mk_eq(`hf_finish:tisa_stmt`,rest(rest(last prog))));;

let HYPS_FIND_PHASES = prove
 (`tisa_root hyps_find = TSeq hf_start (TSeq (hf_big 1 2 3 4 96 104 hf_round) hf_finish)`,
  REWRITE_TAC[hyps_find;tisa_root;hf_finish]);;

let HF_START_WP = prove
 (`!t Q. hf_ctx t /\ hf_ante t /\ (!s. hf_round_state t 0 s ==> Q s)
           ==> tisa_wp hf_start Q (hf_R t) t`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASSUME_TAC(SPEC `t:tisa_state` HF_RO_REFL) THEN
  MP_TAC(MATCH_MP HF_EXPAND_CTX (ASSUME `hf_ctx t`)) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(REWRITE_RULE[hf_ante] (ASSUME `hf_ante t`)) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "initial-post" o
    check (fun th -> is_forall(concl th) && can(find_term ((=) `hf_round_state`)) (concl th))) THEN
  REWRITE_TAC[hf_start] THEN LEAF_FOCUS_TAC TISA_VCG_TAC THEN
  USE_THEN "initial-post" MATCH_MP_TAC THEN
  REWRITE_TAC[hf_round_state;hf_round_fixed;hf_w;intern_count;ARITH_EQ;WORD_ADD_0] THEN
  let at_base = GEN_ALL(REWRITE_RULE[WORD_ADD_0;ARITH_RULE `0 + 8 <= 256`]
    (SPECL [`t:tisa_state`;`s:tisa_state`;`0`;`v:int64`] HF_RO_STORE_W)) in
  REPEAT CONJ_TAC THEN FIRST
   [REPEAT (FIRST
      [MATCH_MP_TAC HF_RO_SETREG THEN CONJ_TAC THENL [ALL_TAC;CONV_TAC NUM_REDUCE_CONV];
       MATCH_MP_TAC HF_RO_STORE_W THEN REPEAT CONJ_TAC THENL
        [ALL_TAC;CONV_TAC NUM_REDUCE_CONV;FIRST_ASSUM ACCEPT_TAC;FIRST_ASSUM ACCEPT_TAC];
       MATCH_MP_TAC at_base THEN REPEAT CONJ_TAC THENL
        [ALL_TAC;FIRST_ASSUM ACCEPT_TAC;FIRST_ASSUM ACCEPT_TAC]]) THEN
    FIRST_ASSUM ACCEPT_TAC THEN NO_TAC;
    LEAF_FOCUS_TAC TISA_STATE_NORM_TAC THEN ASM_REWRITE_TAC[WORD_ADD;WORD_VAL]]);;

let HF_FINISH_WP = prove
 (`!t s. hf_ctx t /\ hf_ante t /\ hf_round_done t s
           ==> tisa_wp hf_finish (\s'. F) (hf_R t) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hf_round_done] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hf_w]) THEN HF_PREP_TAC `s:tisa_state` THEN
  REWRITE_TAC[hf_finish] THEN LEAF_FOCUS_TAC TISA_VCG_TAC THEN
  REWRITE_TAC[hf_R] THEN ASM_REWRITE_TAC[] THEN LEAF_FOCUS_TAC TISA_STATE_NORM_TAC THEN ASM_REWRITE_TAC[]);;

let HYPS_FIND_FUNCTION_FROM_ROUNDS = prove
 (`(!t s. hf_ctx t /\ hf_ante t /\ hf_round_state t 0 s
       ==> tisa_wp (hf_big 1 2 3 4 96 104 hf_round) (hf_round_done t) (hf_R t) s)
     ==> !t k u. tisa_entry_ok hyps_find t /\ tisa_run hyps_find t = TStop k u /\ hf_ante t
          ==> if hf_cond t then k = 1 /\ hf_found t (val(tisa_fword u 19)) else k = 0`,
  DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `hf_ctx t` ASSUME_TAC THENL [ASM_MESON_TAC[HYPS_FIND_ENTRY];ALL_TAC] THEN
  SUBGOAL_THEN `tisa_wp (tisa_root hyps_find) (\s. F) (hf_R t) t` MP_TAC THENL
   [REWRITE_TAC[HYPS_FIND_PHASES;TISA_WP_SEQ] THEN MATCH_MP_TAC HF_START_WP THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
    X_GEN_TAC `s:tisa_state` THEN DISCH_TAC THEN
    MATCH_MP_TAC TISA_WP_MONO THEN MAP_EVERY EXISTS_TAC [`hf_round_done t`;`hf_R t`] THEN
    ASM_MESON_TAC[HF_FINISH_WP];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`hyps_find:tisa_prog`;`t:tisa_state`;`hf_R t`] LEAF_RUN_BY_WP) THEN
    ASM_REWRITE_TAC[hf_R] THEN ASM_MESON_TAC[]]);;

(* Split the exported round at the nil test, scan result and lookup result. *)
let hf_round_head,hf_round_nil,hf_round_after_scan,hf_round_publish =
  let seq = `TSeq:tisa_stmt->tisa_stmt->tisa_stmt` and branch = `TIf` in
  let sequence tm =
    match strip_comb tm with
    | c,[a;b] when c = seq -> a,b
    | _ -> failwith "hyps_find round sequence" in
  let choice r tm =
    match strip_comb tm with
    | c,[i;a;b] when c = branch && i = mk_small_numeral r -> a,b
    | _ -> failwith "hyps_find round branch" in
  let a,tail = sequence(rhs(concl hf_round)) in
  let b,tail = sequence tail in
  let c,tail = sequence tail in
  let select,apply = sequence tail in
  let nil,scan = choice 10 select and lookup,off = choice 9 apply in
  let scan_code,after_scan = sequence scan and lookup_code,publish = sequence lookup in
  if scan_code <> `hf_scan` || lookup_code <> `hf_lookup` || off <> `TSkip`
  then failwith "hyps_find round calls";
  let make name stmt = new_definition(mk_eq(mk_var(name,`:tisa_stmt`),stmt)) in
  make "hf_round_head" (end_itlist (fun l r -> list_mk_comb(seq,[l;r])) [a;b;c]),
  make "hf_round_nil" nil,make "hf_round_after_scan" after_scan,make "hf_round_publish" publish;;

let HF_ROUND_WP_SPLIT = prove
 (`!Q R s. tisa_wp hf_round Q R s <=>
     tisa_wp hf_round_head
       (\u. tisa_wp (TIf 10 hf_round_nil (TSeq hf_scan hf_round_after_scan))
         (\v. tisa_wp (TIf 9 (TSeq hf_lookup hf_round_publish) TSkip) Q R v) R u) R s`,
  REWRITE_TAC[hf_round;hf_round_head;hf_round_nil;hf_round_after_scan;hf_round_publish;TISA_WP_SEQ]);;

let hf_round_key = new_definition
 `hf_round_key t (k0:int64) (k1:int64) ids <=>
     (hf_cond t ==> ?r. r < val(intern_count t) /\ intern_has t r k0 k1) /\
     (!r. r < val(intern_count t) /\ intern_has t r k0 k1 ==> hf_list t r ids)`;;

let hf_round_ready = new_definition
 `hf_round_ready t i s <=>
    hf_round_fixed t s /\ hf_w t s 104 = word i /\ hf_w t s 176 = word 1 /\
    ?bound ids. LENGTH ids = i /\ hf_round_suffix t bound ids /\ hf_w t s 24 = word bound /\
        hf_round_key t (hf_w t s 48) (hf_w t s 56) ids`;;

let HF_ROUND_KEY_NIL = prove
 (`!t. hf_round_key t (word 5) (word 0) []`,
  REWRITE_TAC[hf_round_key;hf_list;intern_has] THEN MESON_TAC[REWRITE_RULE[intern_has] HF_CONDITION_NEEDS_NIL]);;

let HF_ROUND_SUFFIX_NIL = prove
 (`!t. hf_round_suffix t (2 EXP 61) []`,
  REWRITE_TAC[hf_round_suffix;PAIRWISE;ALL;LE_REFL] THEN MESON_TAC[HF_SUFFIX_INITIAL]);;

let HF_ROUND_BEST = prove
 (`!t bound b. hf_best t bound (val(tisa_fword t 23)) b
    ==> b < bound /\ MEM b (hf_round_images t) /\
        (!x. MEM x (hf_round_images t) /\ x < bound ==> x <= b)`,
  REWRITE_TAC[hf_best;hf_round_images;HF_MEM_IMGS] THEN MESON_TAC[]);;

let HF_ROUND_SCAN_VALID = prove
 (`!t a bound b. hf_scan_post t a bound b
    ==> ALL (hf_valid t) (hf_ops t) /\ (!x. MEM x (hf_round_images t) ==> x < 2 EXP 61)`,
  REWRITE_TAC[hf_scan_post;hf_round_images;HF_ALL_OPS;HF_MEM_IMGS] THEN MESON_TAC[]);;

let HF_ROUND_NONE = prove
 (`!t bound. hf_none t bound (val(tisa_fword t 23))
    ==> !x. MEM x (hf_round_images t) ==> bound <= x`,
  REWRITE_TAC[hf_none;hf_round_images;HF_MEM_IMGS] THEN MESON_TAC[NOT_LT]);;

let HF_ROUND_SUFFIX_EXTEND = prove
 (`!t bound b ids.
     hf_round_suffix t bound ids /\ (!x. MEM x (hf_round_images t) ==> x < 2 EXP 61) /\
     hf_best t bound (val(tisa_fword t 23)) b
     ==> hf_round_suffix t b (CONS b ids) /\ hf_suffix (hf_round_images t) b (CONS b ids)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun prem ->
    let prior = CONJUNCTS(REWRITE_RULE[hf_round_suffix] (CONJUNCT1 prem)) in
    let valid,best = CONJ_PAIR(CONJUNCT2 prem) in
    let maximum = MATCH_MP HF_ROUND_BEST best in
    let extended = MP (SPECL [`hf_round_images t`;`bound:num`;`ids:num list`;`b:num`] HF_SUFFIX_EXTEND)
      (CONJ (MP (last prior) valid) maximum) in
    let limit = MATCH_MP (ARITH_RULE `b < bound /\ bound <= 2 EXP 61 ==> b <= 2 EXP 61`)
      (CONJ (CONJUNCT1 maximum) (hd prior)) in
    let ordered,present = CONJ_PAIR(REWRITE_RULE[hf_suffix] extended) in
    REWRITE_TAC[hf_round_suffix;extended;limit;ordered;GSYM ALL_MEM] THEN
    BETA_TAC THEN REWRITE_TAC[present] THEN MESON_TAC[]));;

let HF_ROUND_KEY_CELL = prove
 (`!t b ids row.
     intern_ok t /\ b < 2 EXP 61 /\ hf_list t row ids /\
     hf_suffix (hf_round_images t) b (CONS b ids)
     ==> hf_round_key t (word(6 + 8 * b)) (word row) (CONS b ids)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[hf_round_key] THEN CONJ_TAC THENL
   [REWRITE_TAC[hf_cond;hf_found;GSYM hf_round_images] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `whole_row:num`
      (X_CHOOSE_THEN `whole:num list` STRIP_ASSUME_TAC))) THEN
    MATCH_MP_TAC HF_SUFFIX_KEY_PRESENT THEN
    MAP_EVERY EXISTS_TAC [`hf_round_images t`;`ids:num list`;`whole_row:num`;`whole:num list`] THEN
    ASM_REWRITE_TAC[hf_suffix;LE_0];
    REWRITE_TAC[HF_CONS_KEY] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `row:num` THEN ASM_REWRITE_TAC[]]);;

let hf_round_post = new_definition
 `hf_round_post t i u <=>
    hf_w t u 104 = word i /\ tisa_bool(tregs u 9) /\
    (tregs u 9 = word 0 ==> hf_round_done t u) /\
    (~(tregs u 9 = word 0) ==> hf_round_state t (i + 1) u)`;;

let HF_ROUND_POST_FUN = prove
 (`!t i. hf_round_post t i =
    (\u. hf_w t u 104 = word i /\ tisa_bool(tregs u 9) /\
      (tregs u 9 = word 0 ==> hf_round_done t u) /\
      (~(tregs u 9 = word 0) ==> hf_round_state t (i + 1) u))`,
  REWRITE_TAC[FUN_EQ_THM;hf_round_post]);;

let hf_round_publishable = new_definition
 `hf_round_publishable t i u <=>
    hf_round_fixed t u /\ hf_w t u 104 = word i /\ hf_w t u 176 = word 1 /\
    ?bound ids row. LENGTH ids = i /\ hf_round_suffix t bound ids /\
       hf_w t u 24 = word bound /\ hf_w t u 64 = word row /\ hf_list t row ids`;;

let HF_ROUND_LOOKUP_ARGS = prove
 (`!t i s. hf_round_ready t i s
     ==> hf_ro t s /\ hf_w t s 88 = intern_count t /\
        ((!r. r < val(intern_count t) ==> ~intern_has t r (hf_w t s 48) (hf_w t s 56))
         ==> ~hf_cond t)`,
  REWRITE_TAC[hf_round_ready;hf_round_fixed;hf_round_key] THEN MESON_TAC[]);;

let HF_ROUND_LOOKUP_FOUND = prove
 (`!t i s u. hf_round_ready t i s /\ hf_look_found t s (hf_w t s 48) (hf_w t s 56) u
             ==> hf_round_publishable t i u`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC([hf_round_ready;hf_look_found;hf_look_keeps;hf_round_publishable;hf_round_fixed] @ HF_KEEP_EXPAND) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `bound:num` (X_CHOOSE_THEN `ids:num list` STRIP_ASSUME_TAC) o
    check (fun th -> is_exists(concl th) && can(find_term ((=) `hf_round_key`)) (concl th))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `row:num` STRIP_ASSUME_TAC o
    check (fun th -> is_exists(concl th) && can(find_term ((=) `intern_has`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`bound:num`;`ids:num list`;`row:num`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[hf_round_key]);;

let HF_ROUND_MACHINE_TAC =
  FIRST [HF_RO_CHAIN_TAC THEN NO_TAC;
    LEAF_FOCUS_TAC TISA_STATE_NORM_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
    ASM_REWRITE_TAC[WORD_ADD;WORD_VAL;WORD_ADD_0] THEN
    CONV_TAC(NUM_REDUCE_CONV THENC DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]];;

let HF_ROUND_HEAD_WP = prove
 (`!t i s Q.
     hf_ctx t /\ hf_ante t /\ hf_round_state t i s /\ hf_w t s 104 = word i /\ tregs s 9 = word 1 /\
     (!u. hf_round_state t i u /\ hf_w t u 104 = word i /\ tregs u 9 = word 1 /\
        tregs u 10 = (if i = 0 then word 1 else word 0) ==> Q u)
     ==> tisa_wp hf_round_head Q (hf_R t) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(LABEL_TAC "head" o check (fun th -> is_forall(concl th) && can(find_term ((=) `Q:tisa_state->bool`)) (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[hf_round_state;hf_round_fixed] o check (hf_const_app "hf_round_state" o concl)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hf_w]) THEN HF_PREP_TAC `s:tisa_state` THEN
  ASM_CASES_TAC `i = 0` THEN
  FIRST_ASSUM((fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) o
    check (fun th -> concl th = `i = 0` || concl th = `~(i = 0)`)) THEN
  REWRITE_TAC[hf_round_head] THEN LEAF_FOCUS_TAC TISA_VCG_TAC THEN
  USE_THEN "head" MATCH_MP_TAC THEN
  REWRITE_TAC[hf_round_state;hf_round_fixed;hf_w] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN HF_ROUND_MACHINE_TAC);;

let HF_ROUND_NIL_WP = prove
 (`!t s Q.
     hf_ctx t /\ hf_ante t /\ hf_round_state t 0 s /\ hf_w t s 104 = word 0 /\ tregs s 9 = word 1 /\
     (!u. hf_round_ready t 0 u /\ tregs u 9 = word 1 ==> Q u)
     ==> tisa_wp hf_round_nil Q (hf_R t) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(LABEL_TAC "nil-post" o check (fun th -> is_forall(concl th) && can(find_term ((=) `Q:tisa_state->bool`)) (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[hf_round_state;hf_round_fixed;ARITH_EQ] o check (hf_const_app "hf_round_state" o concl)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hf_w]) THEN HF_PREP_TAC `s:tisa_state` THEN
  REWRITE_TAC[hf_round_nil] THEN LEAF_FOCUS_TAC TISA_VCG_TAC THEN
  USE_THEN "nil-post" MATCH_MP_TAC THEN
  REWRITE_TAC[hf_round_ready;hf_round_fixed;hf_w] THEN
  REPEAT CONJ_TAC THEN TRY HF_ROUND_MACHINE_TAC THEN
  MAP_EVERY EXISTS_TAC [`2 EXP 61`;`[]:num list`] THEN
  REWRITE_TAC[LENGTH;HF_ROUND_SUFFIX_NIL] THEN LEAF_FOCUS_TAC TISA_STATE_NORM_TAC THEN
  ASM_REWRITE_TAC[HF_ROUND_KEY_NIL]);;

let HF_ROUND_PUBLISH_WP = prove
 (`!t i s. hf_ctx t /\ hf_ante t /\ hf_round_publishable t i s
       ==> tisa_wp hf_round_publish (hf_round_post t i) (hf_R t) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o REWRITE_RULE[hf_round_publishable;hf_round_fixed] o
    check (hf_const_app "hf_round_publishable" o concl)) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `bound:num` (X_CHOOSE_THEN `ids:num list`
    (X_CHOOSE_THEN `row:num` STRIP_ASSUME_TAC)) o check (is_exists o concl)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hf_w]) THEN HF_PREP_TAC `s:tisa_state` THEN
  REWRITE_TAC[hf_round_publish] THEN LEAF_FOCUS_TAC TISA_VCG_TAC THEN
  REWRITE_TAC[hf_round_post;hf_round_state;hf_round_fixed;hf_w;
    ARITH_RULE `~(i + 1 = 0)`] THEN
  LEAF_FOCUS_TAC TISA_STATE_NORM_TAC THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  ASM_REWRITE_TAC[tisa_bool;VAL_WORD_0;VAL_WORD_1;ARITH_EQ;LE_REFL] THEN
  REPEAT CONJ_TAC THEN TRY(HF_ROUND_MACHINE_TAC THEN NO_TAC) THEN
  MAP_EVERY EXISTS_TAC [`ids:num list`;`row:num`;`bound:num`] THEN ASM_REWRITE_TAC[]);;

let HF_ROUND_LOOKUP_WP = prove
 (`!t i s. hf_ctx t /\ hf_ante t /\ hf_round_ready t i s
       ==> tisa_wp (TSeq hf_lookup hf_round_publish) (hf_round_post t i) (hf_R t) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STRIP_ASSUME_TAC(MATCH_MP HF_ROUND_LOOKUP_ARGS (ASSUME `hf_round_ready t i s`)) THEN
  REWRITE_TAC[TISA_WP_SEQ] THEN
  MP_TAC(ISPECL [`t:tisa_state`;`s:tisa_state`;`hf_w t s 48`;`hf_w t s 56`;
     `\u. tisa_wp hf_round_publish (hf_round_post t i) (hf_R t) u`] HF_LOOKUP_WP) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[HF_ROUND_LOOKUP_FOUND;HF_ROUND_PUBLISH_WP]);;

let hf_round_selection = new_definition
 `hf_round_selection t i u <=>
    (tregs u 9 = word 0 /\ hf_w t u 104 = word i /\ hf_round_done t u) \/
    (tregs u 9 = word 1 /\ hf_round_ready t i u)`;;

let HF_ROUND_SCAN_RETAINED = prove
 (`!t i s bound u.
      hf_round_state t i s /\ hf_w t s 104 = word i /\ hf_w t s 24 = word bound /\
      hf_scan_post t s bound u
      ==> hf_round_state t i u /\ hf_w t u 104 = word i /\ hf_w t u 24 = word bound`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC([hf_round_state;hf_round_fixed;hf_scan_post;hf_scan_keeps0] @ HF_KEEP_EXPAND) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

let HF_ROUND_SCAN_COMPLETE = prove
 (`!t bound row ids.
     hf_round_suffix t bound ids /\ hf_list t row ids /\ ALL (hf_valid t) (hf_ops t) /\
     (!x. MEM x (hf_round_images t) ==> x < 2 EXP 61) /\
     hf_none t bound (val(tisa_fword t 23))
     ==> hf_cond t /\ hf_found t row`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `hf_suffix (hf_round_images t) 0 ids` ASSUME_TAC THENL
   [MATCH_MP_TAC HF_SUFFIX_COMPLETE THEN EXISTS_TAC `bound:num` THEN
    ASM_MESON_TAC[hf_round_suffix;HF_ROUND_NONE];
    REWRITE_TAC[hf_cond] THEN SUBGOAL_THEN `hf_found t row` ASSUME_TAC THENL
     [REWRITE_TAC[hf_found;GSYM hf_round_images] THEN EXISTS_TAC `ids:num list` THEN
      ASM_MESON_TAC[hf_suffix;LE_0];ASM_MESON_TAC[]]]);;

let HF_ROUND_BOUND_EQ = prove
 (`!a b. a <= 2 EXP 61 /\ b <= 2 EXP 61 /\ (word a:int64) = word b ==> a = b`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun facts ->
    let exact th = MATCH_MP TISA_VAL_WORD_EXACT
      (MATCH_MP (ARITH_RULE `i <= 2 EXP 61 ==> i < 2 EXP 64`) th) in
    let a = exact(CONJUNCT1 facts) and b = exact(CONJUNCT1(CONJUNCT2 facts)) in
    let eq = AP_TERM `val:int64->num` (CONJUNCT2(CONJUNCT2 facts)) in
    ACCEPT_TAC(REWRITE_RULE[a;b] eq)));;

let HF_ROUND_LIST_WORD = prove
 (`!t row ids. hf_list t row ids ==> val(word row:int64) = row`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN
  MP_TAC(MATCH_MP HF_LIST_ROW_BOUND (ASSUME `hf_list t row ids`)) THEN
  MP_TAC(ISPEC `intern_count t` VAL_BOUND_64) THEN ARITH_TAC);;

let HF_ROUND_CONS_WORD = prove
 (`!b. b < 2 EXP 61 ==> word_add (word_shl (word b) 3) (word 6) = word(6 + 8 * b):int64`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word b:int64) = b` ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[word_shl;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    AP_TERM_TAC THEN ARITH_TAC]);;

let HF_ROUND_AFTER_SCAN_WP = prove
 (`!t i bound s u.
     hf_ctx t /\ hf_ante t /\ ~(i = 0) /\ bound <= 2 EXP 61 /\
     hf_round_state t i s /\ hf_w t s 104 = word i /\ hf_w t s 24 = word bound /\
     hf_scan_post t s bound u
     ==> tisa_wp hf_round_after_scan (hf_round_selection t i) (hf_R t) u`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let scan = ASSUME `hf_scan_post t s bound u` in
  STRIP_ASSUME_TAC(MATCH_MP HF_ROUND_SCAN_VALID scan) THEN
  MP_TAC(SPECL [`t:tisa_state`;`i:num`;`s:tisa_state`;`bound:num`;`u:tisa_state`] HF_ROUND_SCAN_RETAINED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[hf_round_state;hf_round_fixed] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `ids:num list` (X_CHOOSE_THEN `row:num` (X_CHOOSE_THEN `saved_bound:num`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) o
    check (fun th -> is_exists(concl th) && can(find_term ((=) `hf_round_suffix`)) (concl th))) THEN
  SUBGOAL_THEN `saved_bound:num = bound` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC HF_ROUND_BOUND_EQ THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[hf_round_suffix];
    ALL_TAC] THEN
  MP_TAC(last(CONJUNCTS(REWRITE_RULE[hf_scan_post] scan))) THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC))) THENL
   [SUBGOAL_THEN `hf_cond t /\ hf_found t row` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC HF_ROUND_SCAN_COMPLETE THEN MAP_EVERY EXISTS_TAC [`bound:num`;`ids:num list`] THEN ASM_REWRITE_TAC[];
      ASSUME_TAC(MATCH_MP HF_ROUND_LIST_WORD (ASSUME `hf_list t row ids`))];
    SUBGOAL_THEN `hf_round_suffix t b (CONS b ids) /\
      hf_round_key t (word(6 + 8 * b)) (word row) (CONS b ids) /\ b < 2 EXP 61`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
     [MP_TAC(SPECL [`t:tisa_state`;`bound:num`;`b:num`;`ids:num list`] HF_ROUND_SUFFIX_EXTEND) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `b < 2 EXP 61` ASSUME_TAC THENL
       [ASM_MESON_TAC[HF_ROUND_BEST];ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HF_ROUND_KEY_CELL THEN ASM_MESON_TAC[hf_ante]];
      ALL_TAC]] THEN
  let geometry = CONJUNCTS(MATCH_MP HF_EXPAND_CTX (ASSUME `hf_ctx t`)) in
  MAP_EVERY (fun target -> ASSUME_TAC(find (fun th -> concl th = target) geometry))
    [`256 <= val(tisa_len t 7)`;`val(tisa_base t 7) + val(tisa_len t 7) < 2 EXP 64`] THEN
  REWRITE_TAC[hf_round_after_scan] THEN HF_WORK_EXEC_TAC THEN
  REWRITE_TAC[hf_round_selection;hf_round_done;hf_round_ready;hf_round_fixed] THEN
  HF_WORK_NORM_TAC THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(HF_RO_CHAIN_TAC THEN NO_TAC) THEN
  MAP_EVERY EXISTS_TAC [`b:num`;`CONS b (ids:num list)`] THEN
  HF_WORK_NORM_TAC THEN ASM_SIMP_TAC[HF_ROUND_CONS_WORD;LENGTH;ADD1]);;

let HF_ROUND_SELECT_WP = prove
 (`!t i s.
     hf_ctx t /\ hf_ante t /\ hf_round_state t i s /\ hf_w t s 104 = word i /\ tregs s 9 = word 1 /\
     tregs s 10 = (if i = 0 then word 1 else word 0)
     ==> tisa_wp (TIf 10 hf_round_nil (TSeq hf_scan hf_round_after_scan))
             (hf_round_selection t i) (hf_R t) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[TISA_WP_IF] THEN ASM_CASES_TAC `i = 0` THEN
  ASM_REWRITE_TAC[tisa_bool;VAL_WORD_0;VAL_WORD_1;LE_REFL;LE_0] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[TISA_WP_SEQ] THENL
   [MATCH_MP_TAC HF_ROUND_NIL_WP THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[hf_round_selection];
    let state = REWRITE_RULE[hf_round_state;hf_round_fixed;ASSUME `~(i = 0)`]
      (ASSUME `hf_round_state t i s`) in
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) state THEN
    FIRST_ASSUM(X_CHOOSE_THEN `ids:num list` (X_CHOOSE_THEN `row:num`
      (X_CHOOSE_THEN `bound:num` STRIP_ASSUME_TAC)) o check (is_exists o concl)) THEN
    MP_TAC(ISPECL [`t:tisa_state`;`s:tisa_state`;`bound:num`;
       `\u. tisa_wp hf_round_after_scan (hf_round_selection t i) (hf_R t) u`] HF_SCAN_WP) THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[hf_round_suffix;HF_ROUND_AFTER_SCAN_WP];
      SIMP_TAC[]]]);;

let HF_ROUND_COMMIT_WP = prove
 (`!t i u.
     hf_ctx t /\ hf_ante t /\ hf_round_selection t i u
     ==> tisa_wp (TIf 9 (TSeq hf_lookup hf_round_publish) TSkip) (hf_round_post t i) (hf_R t) u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hf_round_selection] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[TISA_WP_IF;tisa_bool;VAL_WORD_0;VAL_WORD_1;LE_REFL;LE_0] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[] THENL
   [ASM_REWRITE_TAC[TISA_WP_SKIP;hf_round_post;tisa_bool;VAL_WORD_0;LE_0];
    MATCH_MP_TAC HF_ROUND_LOOKUP_WP THEN ASM_REWRITE_TAC[]]);;

let HF_ROUND_WP = prove
 (`!t i s. hf_ctx t /\ hf_ante t /\ i < val(tisa_fword t 23) + 2 /\ hf_round_state t i s /\
     hf_w t s 104 = word i /\ tregs s 9 = word 1
     ==> tisa_wp hf_round (hf_round_post t i) (hf_R t) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[HF_ROUND_WP_SPLIT] THEN
  (fun ((_,goal) as gl) ->
    let continuation = el 1 (snd(strip_comb goal)) in
    MATCH_MP_TAC(ISPECL [`t:tisa_state`;`i:num`;`s:tisa_state`;continuation] HF_ROUND_HEAD_WP) gl) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s0:tisa_state` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC TISA_WP_MONO THEN MAP_EVERY EXISTS_TAC [`hf_round_selection t i`;`hf_R t`] THEN
  ASM_MESON_TAC[HF_ROUND_SELECT_WP;HF_ROUND_COMMIT_WP]);;

let HYPS_FIND_FUNCTION = MP HYPS_FIND_FUNCTION_FROM_ROUNDS
 (MP HF_ROUNDS_FROM_ROUND (REWRITE_RULE[HF_ROUND_POST_FUN] HF_ROUND_WP));;

let HYPS_FIND_FUND_FREE = prove
 (`tisa_fund_free (tisa_root hyps_find)`,
  REWRITE_TAC[HYPS_FIND_TERM;tisa_root;tisa_fund_free]);;

let HYPS_FIND_POST_FROM_FUNCTION = prove
 (`!t k u.
      tisa_entry_ok hyps_find t /\ tisa_run hyps_find t = TStop k u /\
      (hf_ante t ==> if hf_cond t then k = 1 /\ hf_found t (val(tisa_fword u 19)) else k = 0)
      ==> hyps_find_post t k u`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let run = ASSUME `tisa_run hyps_find t = TStop k u` in
  ASSUME_TAC(CONJUNCT1(MATCH_MP TISA_RUN_STATUS run)) THEN
  MP_TAC(SPECL [`hyps_find:tisa_prog`;`t:tisa_state`;`k:num`;`u:tisa_state`] TISA_FUND_FREE_RUN) THEN
  ASM_REWRITE_TAC[HYPS_FIND_FUND_FREE;HYPS_FIND_LEAF_WF;hyps_find_post]);;

let HYPS_FIND_RUN = prove
 (`!t k u. tisa_entry_ok hyps_find t /\ tisa_run hyps_find t = TStop k u
       ==> hyps_find_post t k u`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun run ->
    let args = [`t:tisa_state`;`k:num`;`u:tisa_state`] in
    let admitted = `hf_ante t` in
    let reached = [CONJUNCT1 run;CONJUNCT2 run] in
    let function_result = DISCH admitted
      (MP (SPECL args HYPS_FIND_FUNCTION) (end_itlist CONJ (reached @ [ASSUME admitted]))) in
    ACCEPT_TAC(MP (SPECL args HYPS_FIND_POST_FROM_FUNCTION)
      (end_itlist CONJ (reached @ [function_result])))));;
