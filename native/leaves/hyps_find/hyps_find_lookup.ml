needs "native/leaves/hyps_find/hyps_find_program.ml";;

(* Read-only lookup state and the word/address rules used by its probes. *)

let HF_RO_FWORD = prove
 (`!t s i. hf_ctx t /\ hf_ro t s /\ i < 24 ==> tisa_fword s i = tisa_fword t i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hf_ctx] THEN STRIP_TAC THEN
  REWRITE_TAC[tisa_fword; tisa_frame] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1(GEN_REWRITE_RULE I [hf_ro] th)]) THEN
  MATCH_MP_TAC HF_RO_READ THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`tregs t 0`; `8 * i`] TISA_VAL_OFFSET) THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC]));;

let HF_RO_REGION = prove
 (`!t s r. hf_ctx t /\ hf_ro t s /\ r < 8
           ==> tisa_base s r = tisa_base t r /\ tisa_len s r = tisa_len t r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tisa_base; tisa_len] THEN
  MATCH_MP_TAC HF_RO_FWORD THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let hf_R = new_definition
 `hf_R t k (s:tisa_state) <=>
    (hf_ante t ==> if hf_cond t then k = 1 /\ hf_found t (val(tisa_fword s 19)) else k = 0)`;;

let HF_KEEP_EXPAND = [hf_keep; MEM; TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
                      FORALL_AND_THM; FORALL_UNWIND_THM2];;

let HF_PREP_TAC (s:term) : tactic =
  FIRST_ASSUM(MP_TAC o MATCH_MP HF_EXPAND_CTX o check (fun th -> concl th = `hf_ctx t`)) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY (fun r -> MP_TAC(SPECL [`t:tisa_state`; s; mk_small_numeral r] HF_RO_REGION) THEN
                      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
                      DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)) [0;1;2;3;4;5;6;7] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hf_ro] o
    check (fun th -> concl th = mk_comb(`hf_ro t`, s))) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [hf_ante] o check (fun th -> concl th = `hf_ante t`)) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES; WORD_ADD_0]) THEN REWRITE_TAC[WORD_ADD_0];;

let HF_R_REFUSED = prove
 (`!t s. (hf_ante t ==> ~hf_cond t) ==> hf_R t 0 s`,
  REWRITE_TAC[hf_R] THEN MESON_TAC[ARITH_RULE `~(0 = 1)`]);;

let HF_RO_ONE_TAC : tactic = fun (asl,w) ->
  let ros = mapfilter (fun (_,th) -> match concl th with
              Comb(Comb(Const("hf_ro",_),t),s) when is_var s -> (t,s) | _ -> failwith "") asl in
  if ros = [] then failwith "HF_RO_ONE_TAC: no hf_ro" else
  let work_addr t a =
    let b7 = list_mk_comb(`tisa_base`, [t; `7`]) in
    a = b7 || (is_comb a && is_comb (rator a) && rator(rator a) = `word_add:int64->int64->int64` &&
               rand(rator a) = b7) in
  let sread tm = match tm with
      Comb(Comb(Comb(Const("tisa_read",_),s),a),_) -> exists (fun (_,s') -> s' = s) ros
    | _ -> false in
  let cand tm = sread tm &&
    (let s = rand(rator(rator tm)) and a = rand(rator tm) in
     let t = fst(find (fun (_,s') -> s' = s) ros) in
     not (work_addr t a) && not (can (find_term sread) a)) in
  let reads = setify (itlist (fun (_,th) acc -> find_terms cand (concl th) @ acc) asl (find_terms cand w)) in
  let try_one tm =
    let s = rand(rator(rator tm)) and a = rand(rator tm) and wd = rand tm in
    let t = fst(find (fun (_,s') -> s' = s) ros) in
    let eq = mk_eq(tm, list_mk_comb(`tisa_read`, [t; a; wd])) in
    SUBGOAL_THEN eq (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC HF_RO_READ THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THEN LEAF_FOCUS_TAC TISA_ARITH_DECIDE_TAC;
      ALL_TAC] in
  FIRST (map try_one reads) (asl,w);;

let HF_REWR_ALL th = RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th];;

let HF_RO_STORE_W = prove
 (`!t s off (v:int64).
     hf_ro t s /\ off + 8 <= 256 /\ 256 <= val(tisa_len t 7) /\
     val(tisa_base t 7) + val(tisa_len t 7) < 2 EXP 64
     ==> hf_ro t (tisa_store (word_add (tisa_base t 7) (word off)) 8 v s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HF_RO_STORE THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`tisa_base t 7`; `off:num`] TISA_VAL_OFFSET) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC]);;

let HF_RO_CHAIN_TAC : tactic =
  REPEAT((MATCH_MP_TAC HF_RO_SETREG THEN CONJ_TAC THENL [ALL_TAC; CONV_TAC NUM_REDUCE_CONV]) ORELSE
         (MATCH_MP_TAC HF_RO_STORE_W THEN REPEAT CONJ_TAC THENL
           [ALL_TAC; CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC])) THEN
  FIRST_ASSUM ACCEPT_TAC;;

let HF_W_SETREG = prove
 (`!t s x v off. hf_w t (tisa_setreg x v s) off = hf_w t s off`,
  REWRITE_TAC[hf_w; TISA_READ_SETREG]);;

let HF_W_STORE_SAME = prove
 (`!t s off (v:int64).
     val(tisa_base t 7) + 256 <= 2 EXP 64 /\ off + 8 <= 256
     ==> hf_w t (tisa_store (word_add (tisa_base t 7) (word off)) 8 v s) off = v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hf_w] THEN MATCH_MP_TAC TISA_READ_STORE_SAME THEN
  MP_TAC(SPECL [`tisa_base t 7`; `off:num`] TISA_VAL_OFFSET) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC]);;

let HF_W_STORE_APART = prove
 (`!t s off off' (v:int64).
     val(tisa_base t 7) + 256 <= 2 EXP 64 /\ off + 8 <= 256 /\ off' + 8 <= 256 /\
     (off + 8 <= off' \/ off' + 8 <= off)
     ==> hf_w t (tisa_store (word_add (tisa_base t 7) (word off')) 8 v s) off = hf_w t s off`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[hf_w] THEN MATCH_MP_TAC TISA_READ_STORE_APART THEN
  MP_TAC(SPECL [`tisa_base t 7`; `off:num`] TISA_VAL_OFFSET) THEN
  MP_TAC(SPECL [`tisa_base t 7`; `off':num`] TISA_VAL_OFFSET) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN ASM_ARITH_TAC);;

let HF_CTX_W = prove
 (`!t. hf_ctx t ==> val(tisa_base t 7) + 256 <= 2 EXP 64`,
  REWRITE_TAC[hf_ctx] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `7` o check (fun th -> is_forall(concl th) &&
    not(can (find_term ((=) `tregs`)) (concl th)) && can (find_term ((=) `2 EXP 64`)) (concl th))) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let hf_look_keeps = new_definition
 `hf_look_keeps = [0; 8; 16; 24; 32; 40; 48; 56; 88; 96; 104; 112; 120; 144; 176]`;;

let hf_look_inv = new_definition
 `hf_look_inv t sl k0 k1 d s <=>
    hf_ro t s /\ hf_keep hf_look_keeps t sl s /\
    hf_w t s 80 = intern_hash k0 k1 /\ hf_w t s 128 = intern_slots t /\
    hf_w t s 152 = word_sub (intern_slots t) (word 1) /\ hf_w t s 72 = word 0 /\
    (!e. e < d ==> hf_probed t k0 k1 e)`;;

let hf_look_found = new_definition
 `hf_look_found t sl k0 k1 s <=>
    hf_ro t s /\ hf_keep hf_look_keeps t sl s /\ hf_w t s 72 = word 1 /\
    ?i. i < val(intern_count t) /\ intern_has t i k0 k1 /\ hf_w t s 64 = word i`;;

let hf_probe_goal =
 `!t sl k0 k1 d s.
     hf_ctx t /\ hf_ante t /\
     hf_w t sl 48 = k0 /\ hf_w t sl 56 = k1 /\ hf_w t sl 88 = intern_count t /\
     ((!i. i < val(intern_count t) ==> ~intern_has t i k0 k1) ==> ~hf_cond t) /\
     d < val(intern_slots t) /\
     hf_look_inv t sl k0 k1 d s /\ hf_w t s 136 = word d /\ tregs s 9 = word 1
     ==> tisa_wp hf_probe
           (\s'. hf_w t s' 136 = word d /\ tisa_bool (tregs s' 9) /\
                 (tregs s' 9 = word 0 ==> hf_look_found t sl k0 k1 s') /\
                 (~(tregs s' 9 = word 0) ==> hf_look_inv t sl k0 k1 (d + 1) s'))
           (hf_R t) s`;;

let HF_POS = prove
 (`!t h d. word_and (word_add (word d) h) (word_sub (intern_slots t) (word 1)) =
           intern_pos t h d`,
  REWRITE_TAC[intern_pos] THEN MESON_TAC[WORD_ADD_SYM]);;

let HF_SLOT_READ = prove
 (`!t p. tisa_read t (word_add (tisa_base t 1) (word (8 * val p))) 8 = intern_slot t p`,
  REWRITE_TAC[intern_slot]);;

let HF_ROW_K0 = prove
 (`!t i. tisa_read t (word_add (tisa_base t 0) (word (8 * (2 * i)))) 8 = intern_word t (2 * i)`,
  REWRITE_TAC[intern_word]);;

let HF_ROW_K1 = prove
 (`!t i. tisa_read t (word_add (tisa_base t 0) (word (8 * (2 * i) + 8))) 8 = intern_word t (2 * i + 1)`,
  REWRITE_TAC[intern_word; ARITH_RULE `8 * (2 * i + 1) = 8 * (2 * i) + 8`]);;

let HF_DOUBLE = prove
 (`!x:int64. 2 * val x < 2 EXP 64 ==> val(word_shl x 1) = 2 * val x`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(CONV_RULE NUM_REDUCE_CONV (ISPECL [`x:int64`; `1`] TISA_VAL_SHL_EXACT)) THEN
  UNDISCH_TAC `2 * val(x:int64) < 2 EXP 64` THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let HF_INTERN_BOUNDS = prove
 (`!t. 8 <= val(tisa_len t 1) /\ intern_ok t
       ==> 16 * val(intern_count t) <= val(tisa_len t 0) /\
           8 * val(intern_slots t) <= val(tisa_len t 1) /\ 1 <= val(intern_slots t) /\
           val(intern_slots t) < 2 EXP 61`,
  GEN_TAC THEN REWRITE_TAC[intern_ok; intern_slots; VAL_WORD_USHR] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`val(tisa_len t 1)`; `8`] DIVISION) THEN
  MP_TAC(ISPEC `tisa_len t 1` VAL_BOUND_64) THEN
  MP_TAC(SPECL [`16`; `val(tisa_len t 0)`; `val(intern_count t)`] LE_RDIV_EQ) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let HF_LOOK_INV_SETREG = prove
 (`!t sl k0 k1 d s x v. hf_look_inv t sl k0 k1 d s /\ ~(x = 0)
          ==> hf_look_inv t sl k0 k1 d (tisa_setreg x v s)`,
  REWRITE_TAC[hf_look_inv; hf_keep; HF_W_SETREG] THEN MESON_TAC[HF_RO_SETREG]);;

let HF_LOOK_FOUND_SETREG = prove
 (`!t sl k0 k1 s x v. hf_look_found t sl k0 k1 s /\ ~(x = 0)
          ==> hf_look_found t sl k0 k1 (tisa_setreg x v s)`,
  REWRITE_TAC[hf_look_found; hf_keep; HF_W_SETREG] THEN MESON_TAC[HF_RO_SETREG]);;

let HF_LOOK_INV_SCRATCH = prove
 (`!t sl k0 k1 d s off v.
     hf_ctx t /\ hf_look_inv t sl k0 k1 d s /\ (off = 136 \/ off = 160 \/ off = 168)
     ==> hf_look_inv t sl k0 k1 d (tisa_store (word_add (tisa_base t 7) (word off)) 8 v s)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HF_CTX_W) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HF_EXPAND_CTX) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC([hf_look_inv; hf_look_keeps] @ HF_KEEP_EXPAND) THEN
  ASM_SIMP_TAC[HF_W_STORE_APART; ARITH] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HF_RO_STORE_W THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let HF_LOOK_FOUND_STORE = prove
 (`!t sl k0 k1 s v. hf_ctx t /\ hf_look_found t sl k0 k1 s
          ==> hf_look_found t sl k0 k1 (tisa_store (word_add (tisa_base t 7) (word 136)) 8 v s)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HF_CTX_W) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HF_EXPAND_CTX) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC([hf_look_found; hf_look_keeps] @ HF_KEEP_EXPAND) THEN
  ASM_SIMP_TAC[HF_W_STORE_APART; ARITH] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HF_RO_STORE_W THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

(* Instantiate the frame rule only at the words the invariant reads. *)
let HF_WORD_FRAME_TAC offset reads definitions =
  let context = ASSUME `hf_ctx t` in
  let bounds = MATCH_MP HF_CTX_W context in
  let at = mk_small_numeral offset in
  let keep off =
    let law = SPECL [`t:tisa_state`;`s:tisa_state`;mk_small_numeral off;at;`v:int64`] HF_W_STORE_APART in
    let rest = EQT_ELIM(NUM_REDUCE_CONV(rand(lhand(concl law)))) in
    MP law (CONJ bounds rest) in
  let fields = CONJUNCTS(MATCH_MP HF_EXPAND_CTX context) in
  let field wanted = find (fun th -> concl th = wanted) fields in
  let span = field `256 <= val(tisa_len t 7)`
  and add = field `val(tisa_base t 7) + val(tisa_len t 7) < 2 EXP 64`
  and old = `hf_ro t s` in
  let law = SPECL [`t:tisa_state`;`s:tisa_state`;at;`v:int64`] HF_RO_STORE_W in
  let width = EQT_ELIM(NUM_REDUCE_CONV(el 1 (conjuncts(lhand(concl law))))) in
  let ro = DISCH old (MP law (end_itlist CONJ [ASSUME old;width;span;add])) in
  REWRITE_TAC(definitions @ map keep reads) THEN MP_TAC ro THEN FIRST
    [MATCH_ACCEPT_TAC(TAUT `(p ==> q) ==> (p /\ r ==> q /\ r)`);
     MATCH_ACCEPT_TAC(TAUT `(p ==> q) ==> ((p /\ r) /\ s ==> (q /\ r) /\ s)`)];;

(* Counted, early-exit iteration over the actual two-level p1 loop. *)

let hf_big_template =
 `!wN wJ body (Inv:num->tisa_state->bool) (Ex:tisa_state->bool) R s0 N.
     wN + 8 <= 256 /\ wJ + 8 <= 256 /\ (wN + 8 <= wJ \/ wJ + 8 <= wN) /\
     val(tregs s0 0) + 192 <= 2 EXP 64 /\
     val(tisa_base s0 7) + val(tisa_len s0 7) < 2 EXP 64 /\ 256 <= val(tisa_len s0 7) /\
     (val(tisa_base s0 7) + val(tisa_len s0 7) <= val(tregs s0 0) \/
      val(tregs s0 0) + 192 <= val(tisa_base s0 7)) /\
     tisa_read s0 (word_add (tisa_base s0 7) (word wN)) 8 = word N /\ N < 2 EXP 62 /\
     (!i s. Inv i s ==> tregs s 0 = tregs s0 0 /\ tisa_base s 7 = tisa_base s0 7 /\
                        tisa_len s 7 = tisa_len s0 7 /\
                        tisa_read s (word_add (tisa_base s0 7) (word wN)) 8 = word N) /\
     (!i s x v. Inv i s /\ ~(x = 0) ==> Inv i (tisa_setreg x v s)) /\
     (!i s v. Inv i s ==> Inv i (tisa_store (word_add (tisa_base s0 7) (word wJ)) 8 v s)) /\
     (!s. Ex s ==> tregs s 0 = tregs s0 0 /\ tisa_base s 7 = tisa_base s0 7 /\
                   tisa_len s 7 = tisa_len s0 7) /\
     (!s x v. Ex s /\ ~(x = 0) ==> Ex (tisa_setreg x v s)) /\
     (!s v. Ex s ==> Ex (tisa_store (word_add (tisa_base s0 7) (word wJ)) 8 v s)) /\
     Inv 0 s0 /\
     (!i s. i < N /\ Inv i s /\
            tisa_read s (word_add (tisa_base s0 7) (word wJ)) 8 = word i /\ tregs s 9 = word 1
            ==> tisa_wp body
                  (\s'. tisa_read s' (word_add (tisa_base s0 7) (word wJ)) 8 = word i /\
                        tisa_bool (tregs s' 9) /\
                        (tregs s' 9 = word 0 ==> Ex s') /\
                        (~(tregs s' 9 = word 0) ==> Inv (i + 1) s'))
                  R s)
     ==> tisa_wp (hf_big QQ NQQ RR NRR wN wJ body) (\s. Inv N s \/ Ex s) R s0`;;

let hf_big_goal (q,nq,r,nr) =
  subst [mk_small_numeral q,`QQ:num`; mk_small_numeral nq,`NQQ:num`;
         mk_small_numeral r,`RR:num`; mk_small_numeral nr,`NRR:num`] hf_big_template;;

(* A BOOL word that is not 0 is 1. *)
let LEAF_BOOL_NZ = prove
 (`!w:int64. tisa_bool w /\ ~(w = word 0) ==> w = word 1`,
  GEN_TAC THEN REWRITE_TAC[tisa_bool; GSYM VAL_EQ; VAL_WORD_0; VAL_WORD_1] THEN ARITH_TAC);;

(* Helpers for the big-while rule. *)
let HF_NQ = prove
 (`!N. N < 2 EXP 62
       ==> val(word_add (word_ushr (word N:int64) 31) (word 1)) = N DIV 2147483648 + 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word N:int64) = N` ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN
    UNDISCH_TAC `N < 2 EXP 62` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `2147483648`] DIVISION) THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_USHR; VAL_WORD_1; DIMINDEX_64] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `N < 2 EXP 62` THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let HF_DIV31 = prove
 (`!N. N < N DIV 2147483648 * 2147483648 + 2147483648 /\ N DIV 2147483648 * 2147483648 <= N`,
  GEN_TAC THEN MP_TAC(SPECL [`N:num`; `2147483648`] DIVISION) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let HF_BOOL_1 = prove
 (`tisa_bool (word 1) /\ tisa_bool (word 0) /\ ~(word 1:int64 = word 0)`,
  REWRITE_TAC[tisa_bool; GSYM VAL_EQ; VAL_WORD_0; VAL_WORD_1] THEN ARITH_TAC);;

(* A predicate kept through register writes (not register 0) and stores at  *)
(* one address: close P st by peeling st down to a state P holds of.         *)
let HF_CHAIN_TAC : tactic =
  REPEAT(CONJ_TAC ORELSE (CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) ORELSE
         FIRST_ASSUM ACCEPT_TAC ORELSE FIRST_ASSUM MATCH_MP_TAC);;

let hf_is_inv_frame th = let c = concl th in
  is_forall c && length(fst(strip_forall c)) = 2 &&
  not(can (find_term ((=) `tisa_wp`)) c) && can (find_term ((=) `tisa_len`)) c;;
let hf_is_ex_frame th = let c = concl th in
  is_forall c && length(fst(strip_forall c)) = 1 && can (find_term ((=) `tisa_len`)) c;;
let hf_is_body th = let c = concl th in
  is_forall c && can (find_term ((=) `tisa_wp`)) c;;

(* The frame facts of a state the invariant (i) or the exit predicate holds of. *)
let HF_INV_FACTS_TAC i s =
  FIRST_ASSUM(MP_TAC o SPECL [i; s] o check hf_is_inv_frame) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)];;
let HF_EX_FACTS_TAC s =
  FIRST_ASSUM(MP_TAC o SPEC s o check hf_is_ex_frame) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)];;

let HF_WP_POST = prove
 (`!S Q R st. tisa_wp S Q R st ==> !Q'. (!s. Q s ==> Q' s) ==> tisa_wp S Q' R st`,
  MESON_TAC[TISA_WP_MONO]);;

(* The body's specification at index i, at the goal's state; leaves its      *)
(* premises, then the continuation from a state s3 its post holds of.       *)
let HF_BODY_TAC i : tactic = fun (asl,w) ->
  let st = rand w in
  (FIRST_ASSUM(MP_TAC o SPECL [i; st] o check hf_is_body) THEN ANTS_TAC THENL
    [ALL_TAC;
     DISCH_THEN(MATCH_MP_TAC o MATCH_MP HF_WP_POST) THEN X_GEN_TAC `s3:tisa_state` THEN
     BETA_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)]) (asl,w);;

(* ========================================================================= *)
(* The big-while rule: hf_big runs BODY for j = 0, 1, ... while j < N and   *)
(* the flag (register 9) is 1, j and N in work words wJ and wN, as an early- *)
(* exit loop of N DIV 2^31 + 1 chunks around one of 2^31 steps. From Inv 0, *)
(* a body that keeps j and goes from Inv i to Inv (i + 1) (flag 1) or to Ex *)
(* (flag 0), every run ends in Inv N or Ex, or stops as R allows.           *)
(* ========================================================================= *)

let hf_oi = `\NQ qq (s:tisa_state). NQ = N DIV 2147483648 + 1 /\ qq * 2147483648 <= N /\
     tisa_read s (word_add (tisa_base s0 7) (word wJ)) 8 = word(qq * 2147483648) /\
     (Inv:num->tisa_state->bool) (qq * 2147483648) s /\ tregs s 9 = word 1`;;

let hf_ii = `\NR rr (s:tisa_state). NR = 2147483648 /\ qq * 2147483648 + rr <= N /\
     tisa_read s (word_add (tisa_base s0 7) (word wJ)) 8 = word(qq * 2147483648 + rr) /\
     (Inv:num->tisa_state->bool) (qq * 2147483648 + rr) s /\ tregs s 9 = word 1`;;

let HF_BIG_RULE_TAC : tactic =
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REWRITE_TAC[hf_big] THEN
  SUBGOAL_THEN `wN + 8 <= val(tisa_len s0 7) /\ wJ + 8 <= val(tisa_len s0 7) /\ val(word N:int64) = N /\
                (val(tisa_base s0 7) + wN + 8 <= val(tisa_base s0 7) + wJ \/
                 val(tisa_base s0 7) + wJ + 8 <= val(tisa_base s0 7) + wN)`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
  [REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC;
     MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]; ALL_TAC] THEN
  TISA_VCG_TAC THEN
  MATCH_MP_TAC (ISPEC hf_oi TISA_WP_EARLY_LOOP) THEN BETA_TAC THEN REPEAT CONJ_TAC THENL
  [(* the chunk count is within the cap *)
   REWRITE_TAC[TISA_TREGS_SETREG; TISA_TREGS_STORE] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
   ASM_SIMP_TAC[HF_NQ] THEN MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN
   MP_TAC(SPECL [`N:num`; `2147483648`] DIVISION) THEN
   UNDISCH_TAC `N < 2 EXP 62` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
   (* the outer invariant at entry *)
   DISCH_TAC THEN REWRITE_TAC[TISA_TREGS_SETREG; TISA_TREGS_STORE] THEN CONV_TAC NUM_REDUCE_CONV THEN
   REWRITE_TAC[] THEN ASM_SIMP_TAC[HF_NQ] THEN REWRITE_TAC[MULT_CLAUSES; LE_0] THEN
   CONJ_TAC THENL [TISA_STATE_NORM_TAC; HF_CHAIN_TAC];
   (* a chunk *)
   MAP_EVERY X_GEN_TAC [`NQ:num`; `qq:num`; `s1:tisa_state`] THEN
   DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
   HF_INV_FACTS_TAC `qq * 2147483648` `s1:tisa_state` THEN
   REWRITE_TAC[TISA_TREGS_SETREG] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[HF_BOOL_1] THEN
   TISA_VCG_TAC THEN
   MATCH_MP_TAC (ISPEC hf_ii TISA_WP_EARLY_LOOP) THEN BETA_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TISA_TREGS_SETREG] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    DISCH_TAC THEN REWRITE_TAC[TISA_TREGS_SETREG] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64; ADD_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [TISA_STATE_NORM_TAC; HF_CHAIN_TAC];
    (* a step *)
    MAP_EVERY X_GEN_TAC [`NR:num`; `rr:num`; `s2:tisa_state`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    HF_INV_FACTS_TAC `qq * 2147483648 + rr` `s2:tisa_state` THEN
    SUBGOAL_THEN `val(word(qq * 2147483648 + rr):int64) = qq * 2147483648 + rr` ASSUME_TAC THENL
     [MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN UNDISCH_TAC `N < 2 EXP 62` THEN
      UNDISCH_TAC `qq * 2147483648 + rr <= N` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[TISA_TREGS_SETREG] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[HF_BOOL_1] THEN
    TISA_VCG_TAC THENL
    [(* j < N: the body, then j + 1 *)
     HF_BODY_TAC `qq * 2147483648 + rr` THENL
     [REPEAT CONJ_TAC THENL [TISA_ARITH_TAC; HF_CHAIN_TAC; TISA_STATE_NORM_TAC; TISA_STATE_NORM_TAC];
      ASM_CASES_TAC `tregs (s3:tisa_state) 9 = word 0:int64` THENL
      [SUBGOAL_THEN `(Ex:tisa_state->bool) s3` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
       HF_EX_FACTS_TAC `s3:tisa_state` THEN TISA_VCG_TAC THEN
       REWRITE_TAC[HF_BOOL_1] THEN DISJ2_TAC THEN HF_CHAIN_TAC;
       FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) && is_neg(lhand(concl th)) &&
          can (find_term ((=) `tregs`)) (lhand(concl th)))) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
       SUBGOAL_THEN `tregs (s3:tisa_state) 9 = word 1` ASSUME_TAC THENL
        [MATCH_MP_TAC LEAF_BOOL_NZ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
       HF_INV_FACTS_TAC `(qq * 2147483648 + rr) + 1` `s3:tisa_state` THEN TISA_VCG_TAC THEN
       REWRITE_TAC[HF_BOOL_1; ADD_ASSOC] THEN
       REPEAT CONJ_TAC THENL [TISA_ARITH_TAC; REWRITE_TAC[GSYM WORD_ADD]; HF_CHAIN_TAC]]];
     (* j = N: the flag cleared, Inv N *)
     REWRITE_TAC[HF_BOOL_1] THEN DISJ1_TAC THEN
     SUBGOAL_THEN `qq * 2147483648 + rr = N` (SUBST1_TAC o SYM) THENL
      [UNDISCH_TAC `qq * 2147483648 + rr <= N` THEN
       UNDISCH_TAC `~(val (word (qq * 2147483648 + rr):int64) < val (word N:int64))` THEN
       UNDISCH_TAC `val (word (qq * 2147483648 + rr):int64) = qq * 2147483648 + rr` THEN
       UNDISCH_TAC `val(word N:int64) = N` THEN ARITH_TAC;
       HF_CHAIN_TAC]];
    (* a chunk done *)
    MAP_EVERY X_GEN_TAC [`NR:num`; `s2:tisa_state`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `NR = 2147483648`)) THEN
    REWRITE_TAC[TISA_TREGS_SETREG] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[HF_BOOL_1] THEN
    REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [TISA_STATE_NORM_TAC; HF_CHAIN_TAC]];
   (* every chunk done: impossible, N DIV 2^31 + 1 chunks exceed N *)
   MAP_EVERY X_GEN_TAC [`NQ:num`; `s1:tisa_state`] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
   MATCH_MP_TAC(TAUT `F ==> p`) THEN
   UNDISCH_TAC `NQ * 2147483648 <= N` THEN UNDISCH_TAC `NQ = N DIV 2147483648 + 1` THEN
   MP_TAC(SPEC `N:num` HF_DIV31) THEN ARITH_TAC];;

let HF_BIG_RULE_B = prove(hf_big_goal (5,6,7,8), HF_BIG_RULE_TAC);;
let HF_BIG_RULE_A = prove(hf_big_goal (1,2,3,4), HF_BIG_RULE_TAC);;

let hf_big_w_template =
 `!t wN wJ body (Inv:num->tisa_state->bool) (Ex:tisa_state->bool) R s0 N.
     hf_ctx t /\ hf_ro t s0 /\ wN + 8 <= 256 /\ wJ + 8 <= 256 /\ (wN + 8 <= wJ \/ wJ + 8 <= wN) /\
     hf_w t s0 wN = word N /\ N < 2 EXP 62 /\
     (!i s. Inv i s ==> hf_ro t s /\ hf_w t s wN = word N) /\
     (!i s x v. Inv i s /\ ~(x = 0) ==> Inv i (tisa_setreg x v s)) /\
     (!i s v. Inv i s ==> Inv i (tisa_store (word_add (tisa_base t 7) (word wJ)) 8 v s)) /\
     (!s. Ex s ==> hf_ro t s) /\
     (!s x v. Ex s /\ ~(x = 0) ==> Ex (tisa_setreg x v s)) /\
     (!s v. Ex s ==> Ex (tisa_store (word_add (tisa_base t 7) (word wJ)) 8 v s)) /\
     Inv 0 s0 /\
     (!i s. i < N /\ Inv i s /\ hf_w t s wJ = word i /\ tregs s 9 = word 1
            ==> tisa_wp body
                  (\s'. hf_w t s' wJ = word i /\ tisa_bool (tregs s' 9) /\
                        (tregs s' 9 = word 0 ==> Ex s') /\
                        (~(tregs s' 9 = word 0) ==> Inv (i + 1) s'))
                  R s)
     ==> tisa_wp (hf_big QQ NQQ RR NRR wN wJ body) (\s. Inv N s \/ Ex s) R s0`;;

let hf_big_w_goal (q,nq,r,nr) =
  subst [mk_small_numeral q,`QQ:num`; mk_small_numeral nq,`NQQ:num`;
         mk_small_numeral r,`RR:num`; mk_small_numeral nr,`NRR:num`] hf_big_w_template;;

let HF_BIG_W_TAC rule : tactic =
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`t:tisa_state`; `s0:tisa_state`; `7`] HF_RO_REGION) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HF_EXPAND_CTX) THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `tregs s0 0 = tregs t 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[hf_ro]; ALL_TAC] THEN
  MATCH_MP_TAC rule THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hf_w]) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `s:tisa_state`] o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      not(can (find_term ((=) `tisa_wp`)) (concl th)) && can (find_term ((=) `hf_ro`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`t:tisa_state`; `s:tisa_state`; `7`] HF_RO_REGION) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[hf_ro];
    GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:tisa_state` o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      can (find_term ((=) `hf_ro`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`t:tisa_state`; `s:tisa_state`; `7`] HF_RO_REGION) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[hf_ro]];;

let HF_BIG_W_B = prove(hf_big_w_goal (5,6,7,8), HF_BIG_W_TAC HF_BIG_RULE_B);;
let HF_BIG_W_A = prove(hf_big_w_goal (1,2,3,4), HF_BIG_W_TAC HF_BIG_RULE_A);;

(* The read-only probe reaches its empty-slot branch before reading a row. *)

let hf_probe_head =
  let seq = `TSeq:tisa_stmt->tisa_stmt->tisa_stmt` in
  let rec split n s =
    if n = 0 then ([],s) else
    match strip_comb s with
    | h,[a;b] when h = seq ->
        let parts,tail = split (n - 1) b in a::parts,tail
    | _ -> failwith "hyps_find probe prefix" in
  let steps,tail = split 12 (rhs(concl hf_probe)) in
  if tail <> rhs(concl hf_probe_b) then failwith "hyps_find probe suffix";
  new_definition(mk_eq(`hf_probe_head:tisa_stmt`,
    end_itlist (fun a b -> list_mk_comb(seq,[a;b])) steps));;

let HF_PROBE_WP_SPLIT = prove
 (`!Q R s. tisa_wp hf_probe Q R s <=>
           tisa_wp hf_probe_head (\u. tisa_wp hf_probe_b Q R u) R s`,
  REWRITE_TAC[hf_probe; hf_probe_head; hf_probe_b; TISA_WP_SEQ]);;

let HF_PROBE_EMPTY = prove
 (`!t sl k0 k1 d s.
     hf_ante t /\ hf_look_inv t sl k0 k1 d s /\ d < val(intern_slots t) /\
     intern_slot t (intern_pos t (intern_hash k0 k1) d) = word 0
     ==> !i. i < val(intern_count t) ==> ~intern_has t i k0 k1`,
  REWRITE_TAC[hf_ante;hf_look_inv] THEN MESON_TAC[HF_ABSENT]);;

let HF_PROBE_CONTINUES = prove
 (`!t sl k0 k1 d u.
     hf_look_inv t sl k0 k1 d u /\ hf_probed t k0 k1 d
     ==> hf_look_inv t sl k0 k1 (d + 1) u`,
  REWRITE_TAC[hf_look_inv] THEN
  MESON_TAC[ARITH_RULE `e < d + 1 ==> e = d \/ e < d`]);;

let HF_PROBE_WORD_EXACT = prove
 (`!t d. d < val(intern_slots t) ==> val(word d:int64) = d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN
  MP_TAC(ISPEC `intern_slots t` VAL_BOUND_64) THEN ASM_ARITH_TAC);;

let HF_PROBE_MISS_ADVANCES = prove
 (`!t sl k0 k1 d s.
     hf_look_inv t sl k0 k1 d s /\
     (let p = intern_slot t (intern_pos t (intern_hash k0 k1) d) in
        ~(p = word 0) /\
        (val(intern_count t) <= val(word_sub p (word 1)) \/
         ~intern_has t (val(word_sub p (word 1))) k0 k1))
     ==> hf_look_inv t sl k0 k1 (d + 1) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MATCH_MP_TAC HF_PROBE_CONTINUES THEN ASM_REWRITE_TAC[hf_probed;LET_DEF;LET_END_DEF] THEN
  ASM_MESON_TAC[NOT_LT]);;

let HF_PROBE_HEAD_WP = prove
 (`!t sl k0 k1 d s Q.
     hf_ctx t /\ hf_ante t /\ d < val(intern_slots t) /\
     hf_look_inv t sl k0 k1 d s /\ hf_w t s 136 = word d /\ tregs s 9 = word 1 /\
     ((!i. i < val(intern_count t) ==> ~intern_has t i k0 k1) ==> ~hf_cond t) /\
     (!u. hf_look_inv t sl k0 k1 d u /\ hf_w t u 136 = word d /\ tregs u 9 = word 1 /\
          tregs u 10 = intern_slot t (intern_pos t (intern_hash k0 k1) d) /\
          ~(intern_slot t (intern_pos t (intern_hash k0 k1) d) = word 0)
          ==> Q u)
     ==> tisa_wp hf_probe_head Q (hf_R t) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[hf_look_inv]
    (ASSUME `hf_look_inv t sl k0 k1 d s`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hf_w]) THEN HF_PREP_TAC `s:tisa_state` THEN
  MP_TAC(SPEC `t:tisa_state` HF_INTERN_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `val(word d:int64) = d /\
    val(intern_pos t (intern_hash k0 k1) d) < val(intern_slots t)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC(SPECL [`t:tisa_state`;`d:num`] HF_PROBE_WORD_EXACT);
                     MATCH_MP_TAC INTERN_POS_LT] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `8 * val(word_and (word_add (word d) (intern_hash k0 k1))
              (word_sub (intern_slots t) (word 1))) + 8 <= val(tisa_len t 1)` ASSUME_TAC THENL
   [REWRITE_TAC[HF_POS] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[hf_probe_head] THEN LEAF_FOCUS_TAC TISA_VCG_TAC THEN
  HF_REWR_ALL HF_POS THEN REPEAT(HF_RO_ONE_TAC THEN HF_REWR_ALL HF_SLOT_READ) THEN
  FIRST
   [MATCH_MP_TAC HF_R_REFUSED THEN DISCH_TAC THEN
    MATCH_MP_TAC (ASSUME `(!i. i < val(intern_count t) ==> ~intern_has t i k0 k1) ==> ~hf_cond t`) THEN
    MATCH_MP_TAC HF_PROBE_EMPTY THEN
    MAP_EVERY EXISTS_TAC [`sl:tisa_state`;`d:num`;`s:tisa_state`] THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
    TRY(REPEAT(MATCH_MP_TAC HF_LOOK_INV_SETREG THEN CONJ_TAC THENL [ALL_TAC; CONV_TAC NUM_REDUCE_CONV]) THEN
        FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
    ASM_REWRITE_TAC[hf_w;TISA_READ_SETREG;TISA_TREGS_SETREG] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* Split the nonempty-slot code before the row-existence branch. *)

let hf_probe_prepare,hf_probe_rows =
  let seq = `TSeq:tisa_stmt->tisa_stmt->tisa_stmt` in
  let rec split n s =
    if n = 0 then ([],s) else
    match strip_comb s with
    | h,[a;b] when h = seq ->
        let parts,tail = split (n - 1) b in a::parts,tail
    | _ -> failwith "hyps_find row probe" in
  let steps,rows = split 6 (rhs(concl hf_probe_b)) in
  new_definition(mk_eq(`hf_probe_prepare:tisa_stmt`,
    end_itlist (fun a b -> list_mk_comb(seq,[a;b])) steps)),
  new_definition(mk_eq(`hf_probe_rows:tisa_stmt`,rows));;

let HF_PROBE_B_WP_SPLIT = prove
 (`!Q R s. tisa_wp hf_probe_b Q R s <=>
           tisa_wp hf_probe_prepare (\u. tisa_wp hf_probe_rows Q R u) R s`,
  REWRITE_TAC[hf_probe_b;hf_probe_prepare;hf_probe_rows;TISA_WP_SEQ]);;

let HF_PROBE_PREPARE_WP = prove
 (`!t sl k0 k1 d s p Q.
     hf_ctx t /\ hf_ante t /\ hf_look_inv t sl k0 k1 d s /\
     hf_w t sl 88 = intern_count t /\ hf_w t s 136 = word d /\
     tregs s 9 = word 1 /\ tregs s 10 = p /\
     (!u. hf_look_inv t sl k0 k1 d u /\ hf_w t u 136 = word d /\
          hf_w t u 160 = word_sub p (word 1) /\
          tregs u 9 = word 1 /\ tregs u 10 = word_sub p (word 1) /\
          tregs u 11 = word(bitval(val(word_sub p (word 1)) < val(intern_count t)))
          ==> Q u)
     ==> tisa_wp hf_probe_prepare Q (hf_R t) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(REWRITE_RULE([hf_look_inv;hf_look_keeps] @ HF_KEEP_EXPAND)
    (ASSUME `hf_look_inv t sl k0 k1 d s`)) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hf_w]) THEN HF_PREP_TAC `s:tisa_state` THEN
  REWRITE_TAC[hf_probe_prepare] THEN LEAF_FOCUS_TAC TISA_VCG_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
  TRY(REPEAT(FIRST
    [MATCH_MP_TAC HF_LOOK_INV_SETREG THEN CONJ_TAC THENL [ALL_TAC;CONV_TAC NUM_REDUCE_CONV];
     MATCH_MP_TAC HF_LOOK_INV_SCRATCH THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]) THEN
    FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
  REWRITE_TAC[hf_w;TISA_TREGS_SETREG;TISA_TREGS_STORE] THEN
  CONV_TAC NUM_REDUCE_CONV THEN LEAF_FOCUS_TAC TISA_STATE_NORM_TAC THEN
  REWRITE_TAC[bitval] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* A live row supplies two bounded key words in the read-only table. *)
let HF_LIVE_KEY_READ = prove
 (`!t s (v:int64) k.
     hf_ctx t /\ hf_ante t /\ hf_ro t s /\
     val v < val(intern_count t) /\ (k = 0 \/ k = 1)
     ==> val(word_shl v 1) = 2 * val v /\
         16 * val v + 8 * k + 8 <= val(tisa_len t 0) /\
         tisa_read s (word_add (tisa_base t 0) (word(16 * val v + 8 * k))) 8 =
         intern_word t (2 * val v + k)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let facts = CONJUNCTS(MATCH_MP HF_EXPAND_CTX (ASSUME `hf_ctx t`)) in
  let fact p = find (fun th -> concl th = p) facts in
  let bounds = MATCH_MP (SPEC `t:tisa_state` HF_INTERN_BOUNDS)
    (CONJ (fact `8 <= val(tisa_len t 1)`)
          (CONJUNCT1(REWRITE_RULE[hf_ante] (ASSUME `hf_ante t`)))) in
  MAP_EVERY ASSUME_TAC [CONJUNCT1 bounds;
    fact `val(tisa_base t 0) + val(tisa_len t 0) < 2 EXP 64`;
    fact `val(tisa_len t 0) = 0 \/ val(tisa_base t 0) + val(tisa_len t 0) <= val(tisa_base t 7) \/
          val(tisa_base t 7) + val(tisa_len t 7) <= val(tisa_base t 0)`] THEN
  MP_TAC(ISPEC `tisa_len t 0` VAL_BOUND_64) THEN DISCH_TAC THEN
  SUBGOAL_THEN `16 * val(v:int64) + 8 * k + 8 <= val(tisa_len t 0)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HF_DOUBLE THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[intern_word; ARITH_RULE `8 * (2 * i + k) = 16 * i + 8 * k`] THEN
  MATCH_MP_TAC HF_RO_READ THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`tisa_base t 0`; `16 * val(v:int64) + 8 * k`] TISA_VAL_OFFSET) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC]);;

(* The two comparisons differ only in the row word and saved key offset. *)
let hf_probe_key = new_definition
 `hf_probe_key k =
    TSeq (TInstr (TShift ShiftLeft TyU64 10 10 1))
    (TSeq (TInstr (TLoadFrame TyPtr 11 0))
    (TSeq (TInstr (TAddr 0 11 11 (SOME 10) 3 (&0)))
    (TSeq (TInstr (TLoad TyU64 8 0 10 11 (&(8 * k))))
    (TSeq (TInstr (TLoadFrame TyPtr 11 14))
    (TSeq (TInstr (TStore 8 7 11 (&168) 10))
    (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&(48 + 8 * k))))
    (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&168)))
          (TInstr (TCmp CondEq TyU64 10 10 (OpReg 11))))))))))`;;

let HF_LOOK_INV_CHAIN_TAC =
  REPEAT(FIRST
    [MATCH_MP_TAC HF_LOOK_INV_SETREG THEN CONJ_TAC THENL [ALL_TAC;CONV_TAC NUM_REDUCE_CONV];
     MATCH_MP_TAC HF_LOOK_INV_SCRATCH THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]) THEN
  FIRST_ASSUM ACCEPT_TAC;;

let HF_PROBE_KEY_WP = prove
 (`!t sl k0 k1 d s k v key Q.
     hf_ctx t /\ hf_ante t /\ hf_look_inv t sl k0 k1 d s /\
     hf_w t s 136 = word d /\ hf_w t s 160 = v /\
     tregs s 9 = word 1 /\ tregs s 10 = v /\
     val v < val(intern_count t) /\ (k = 0 \/ k = 1) /\ hf_w t s (48 + 8 * k) = key /\
     (!u. hf_look_inv t sl k0 k1 d u /\ hf_w t u 136 = word d /\ hf_w t u 160 = v /\
          tregs u 9 = word 1 /\ tregs u 10 = word(bitval(key = intern_word t (2 * val v + k)))
          ==> Q u)
     ==> tisa_wp (hf_probe_key k) Q (hf_R t) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASSUME_TAC(CONJUNCT1(REWRITE_RULE[hf_look_inv] (ASSUME `hf_look_inv t sl k0 k1 d s`))) THEN
  MP_TAC(SPECL [`t:tisa_state`;`s:tisa_state`;`v:int64`;`k:num`] HF_LIVE_KEY_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  DISJ_CASES_THEN SUBST_ALL_TAC (ASSUME `k = 0 \/ k = 1`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hf_w;MULT_CLAUSES;ADD_CLAUSES]) THEN
  HF_PREP_TAC `s:tisa_state` THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
  REWRITE_TAC[hf_probe_key] THEN CONV_TAC NUM_REDUCE_CONV THEN
  LEAF_FOCUS_TAC TISA_VCG_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
  TRY(HF_LOOK_INV_CHAIN_TAC THEN NO_TAC) THEN
  REWRITE_TAC[hf_w; TISA_TREGS_SETREG; TISA_TREGS_STORE] THEN
  CONV_TAC NUM_REDUCE_CONV THEN LEAF_FOCUS_TAC TISA_STATE_NORM_TAC THEN
  ASM_REWRITE_TAC[bitval; ARITH_RULE `8 * 2 * n = 16 * n`; ARITH_RULE `8 * (2 * n) = 16 * n`] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]));;

(* Reload the checked row index and publish only after both keys match. *)
let hf_probe_reload = new_definition
 `hf_probe_reload = TSeq (TInstr (TLoadFrame TyPtr 11 14))
                          (TInstr (TLoad TyU64 8 7 10 11 (&160)))`;;

let hf_probe_publish = new_definition
 `hf_probe_publish = TSeq hf_probe_reload
    (TSeq (TInstr (TStore 8 7 11 (&64) 10))
    (TSeq (TInstr (TImm TyU64 10 (word 1)))
    (TSeq (TInstr (TStore 8 7 11 (&72) 10))
          (TInstr (TImm TyBool 9 (word 0))))))`;;

let HF_PROBE_RELOAD_WP = prove
 (`!t sl k0 k1 d s v Q.
     hf_ctx t /\ hf_ante t /\ hf_look_inv t sl k0 k1 d s /\
     hf_w t s 136 = word d /\ hf_w t s 160 = v /\ tregs s 9 = word 1 /\
     (!u. hf_look_inv t sl k0 k1 d u /\ hf_w t u 136 = word d /\
          hf_w t u 160 = v /\ tregs u 9 = word 1 /\ tregs u 10 = v ==> Q u)
     ==> tisa_wp hf_probe_reload Q (hf_R t) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASSUME_TAC(CONJUNCT1(REWRITE_RULE[hf_look_inv] (ASSUME `hf_look_inv t sl k0 k1 d s`))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hf_w]) THEN HF_PREP_TAC `s:tisa_state` THEN
  REWRITE_TAC[hf_probe_reload] THEN LEAF_FOCUS_TAC TISA_VCG_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
  TRY(REPEAT(MATCH_MP_TAC HF_LOOK_INV_SETREG THEN CONJ_TAC THENL [ALL_TAC; CONV_TAC NUM_REDUCE_CONV]) THEN
      FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
  ASM_REWRITE_TAC[TISA_READ_SETREG;TISA_TREGS_SETREG] THEN CONV_TAC NUM_REDUCE_CONV);;

let HF_PROBE_PUBLISH_WP = prove
 (`!t sl k0 k1 d s v Q.
     hf_ctx t /\ hf_ante t /\ hf_look_inv t sl k0 k1 d s /\
     hf_w t s 136 = word d /\ hf_w t s 160 = v /\
     val v < val(intern_count t) /\ intern_has t (val v) k0 k1 /\
     (!u. hf_look_found t sl k0 k1 u /\ hf_w t u 136 = word d /\ tregs u 9 = word 0 ==> Q u)
     ==> tisa_wp hf_probe_publish Q (hf_R t) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(REWRITE_RULE([hf_look_inv;hf_look_keeps] @ HF_KEEP_EXPAND)
    (ASSUME `hf_look_inv t sl k0 k1 d s`)) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hf_w]) THEN HF_PREP_TAC `s:tisa_state` THEN
  REWRITE_TAC[hf_probe_publish;hf_probe_reload] THEN LEAF_FOCUS_TAC TISA_VCG_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC([hf_look_found; hf_look_keeps; hf_w;WORD_ADD_0] @ HF_KEEP_EXPAND) THEN
  REPEAT CONJ_TAC THEN
  FIRST [HF_RO_CHAIN_TAC THEN NO_TAC;
         LEAF_FOCUS_TAC TISA_STATE_NORM_TAC THEN NO_TAC;
         EXISTS_TAC `val(v:int64)` THEN LEAF_FOCUS_TAC TISA_STATE_NORM_TAC THEN ASM_REWRITE_TAC[WORD_VAL]]);;

let HF_PROBE_ROWS_WP_LAYOUT = prove
 (`!Q R s. tisa_wp hf_probe_rows Q R s <=>
    tisa_wp (TIf 11 (TSeq (hf_probe_key 0)
      (TIf 10 (TSeq hf_probe_reload (TSeq (hf_probe_key 1)
        (TIf 10 hf_probe_publish TSkip))) TSkip)) TSkip) Q R s`,
  REWRITE_TAC[hf_probe_rows;hf_probe_key;hf_probe_reload;hf_probe_publish;TISA_WP_IF;TISA_WP_SEQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let hf_probe_post = new_definition
 `hf_probe_post t sl k0 k1 d s <=>
    hf_w t s 136 = word d /\ tisa_bool(tregs s 9) /\
    (tregs s 9 = word 0 ==> hf_look_found t sl k0 k1 s) /\
    (~(tregs s 9 = word 0) ==> hf_look_inv t sl k0 k1 (d + 1) s)`;;

let HF_PROBE_BIT = prove
 (`!b. tisa_bool(word(bitval b):int64) /\ ((word(bitval b):int64) = word 0 <=> ~b)`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[tisa_bool;bitval] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_0;VAL_WORD_1] THEN CONV_TAC NUM_REDUCE_CONV);;

let HF_PROBE_EQ_BIT = prove
 (`!a b:int64. tisa_bool(word(bitval(a = b)):int64) /\
       ((word(bitval(a = b)):int64) = word 0 <=> ~(b = a))`,
  REWRITE_TAC[HF_PROBE_BIT] THEN MESON_TAC[]);;

let HF_PROBE_MISS_POST = prove
 (`!t sl k0 k1 d s.
     hf_look_inv t sl k0 k1 d s /\ hf_w t s 136 = word d /\ tregs s 9 = word 1 /\
     hf_probed t k0 k1 d ==> hf_probe_post t sl k0 k1 d s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hf_probe_post] THEN ASM_REWRITE_TAC[tisa_bool] THEN
  REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_0;VAL_WORD_1] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MATCH_MP_TAC HF_PROBE_CONTINUES THEN ASM_REWRITE_TAC[]);;

let HF_PROBE_FOUND_POST = prove
 (`!t sl k0 k1 d s. hf_look_found t sl k0 k1 s /\ hf_w t s 136 = word d /\
    tregs s 9 = word 0 ==> hf_probe_post t sl k0 k1 d s`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[hf_probe_post;tisa_bool;VAL_WORD_0] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let HF_PROBE_KEYS = prove
 (`!t sl k0 k1 d s. hf_look_inv t sl k0 k1 d s
           ==> hf_w t s 48 = hf_w t sl 48 /\ hf_w t s 56 = hf_w t sl 56`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  let keep = REWRITE_RULE[hf_keep] (CONJUNCT1(CONJUNCT2(REWRITE_RULE[hf_look_inv]
    (ASSUME `hf_look_inv t sl k0 k1 d s`)))) in
  CONJ_TAC THENL [MATCH_MP_TAC (SPEC `48` keep); MATCH_MP_TAC (SPEC `56` keep)] THEN
  REWRITE_TAC[hf_look_keeps;MEM] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let HF_PROBE_ROW_MISS = prove
 (`!t (v:int64) k0 k1.
     (~(val v < val(intern_count t)) \/ ~(intern_word t (2 * val v) = k0) \/
      ~(intern_word t (2 * val v + 1) = k1))
     ==> (val v < val(intern_count t) ==> ~intern_has t (val v) k0 k1)`,
  REWRITE_TAC[intern_has] THEN MESON_TAC[]);;

let HF_PROBE_MISS_TAC =
  MATCH_MP_TAC HF_PROBE_MISS_POST THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
  let slot = ASSUME `intern_slot t (intern_pos t (intern_hash k0 k1) d) = p` in
  let index = ASSUME `word_sub (p:int64) (word 1) = v` in
  REWRITE_TAC[hf_probed;LET_DEF;LET_END_DEF;slot;index] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
                MATCH_MP_TAC HF_PROBE_ROW_MISS THEN ASM_REWRITE_TAC[]];;

let HF_PROBE_ROWS_WP = prove
 (`!t sl k0 k1 d s p v.
     hf_ctx t /\ hf_ante t /\ hf_look_inv t sl k0 k1 d s /\
     intern_slot t (intern_pos t (intern_hash k0 k1) d) = p /\ ~(p = word 0) /\
     word_sub p (word 1) = v /\ hf_w t sl 48 = k0 /\ hf_w t sl 56 = k1 /\
     hf_w t s 136 = word d /\ hf_w t s 160 = v /\ tregs s 9 = word 1 /\ tregs s 10 = v /\
     tregs s 11 = word(bitval(val v < val(intern_count t)))
     ==> tisa_wp hf_probe_rows (hf_probe_post t sl k0 k1 d) (hf_R t) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[HF_PROBE_ROWS_WP_LAYOUT] THEN
  ONCE_REWRITE_TAC[TISA_WP_IF] THEN ASM_REWRITE_TAC[HF_PROBE_BIT] THEN
  ASM_CASES_TAC `val(v:int64) < val(intern_count t)` THEN ASM_REWRITE_TAC[TISA_WP_SKIP] THENL
   [ALL_TAC; HF_PROBE_MISS_TAC] THEN
  REWRITE_TAC[TISA_WP_SEQ] THEN
  STRIP_ASSUME_TAC(MATCH_MP HF_PROBE_KEYS (ASSUME `hf_look_inv t sl k0 k1 d s`)) THEN
  MATCH_MP_TAC (SPECL [`t:tisa_state`;`sl:tisa_state`;`k0:int64`;`k1:int64`;`d:num`;
      `s:tisa_state`;`0`;`v:int64`;`k0:int64`] HF_PROBE_KEY_WP) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES] THEN
  X_GEN_TAC `u:tisa_state` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ONCE_REWRITE_TAC[TISA_WP_IF] THEN ASM_REWRITE_TAC[HF_PROBE_EQ_BIT] THEN
  ASM_CASES_TAC `intern_word t (2 * val(v:int64)) = (k0:int64)` THEN
  ASM_REWRITE_TAC[TISA_WP_SKIP;ADD_CLAUSES] THENL [ALL_TAC; HF_PROBE_MISS_TAC] THEN
  REWRITE_TAC[TISA_WP_SEQ] THEN
  MATCH_MP_TAC (SPECL [`t:tisa_state`;`sl:tisa_state`;`k0:int64`;`k1:int64`;`d:num`;
      `u:tisa_state`;`v:int64`] HF_PROBE_RELOAD_WP) THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `row:tisa_state` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STRIP_ASSUME_TAC(MATCH_MP HF_PROBE_KEYS (ASSUME `hf_look_inv t sl k0 k1 d row`)) THEN
  MATCH_MP_TAC (SPECL [`t:tisa_state`;`sl:tisa_state`;`k0:int64`;`k1:int64`;`d:num`;
      `row:tisa_state`;`1`;`v:int64`;`k1:int64`] HF_PROBE_KEY_WP) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `tail:tisa_state` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ONCE_REWRITE_TAC[TISA_WP_IF] THEN ASM_REWRITE_TAC[HF_PROBE_EQ_BIT] THEN
  ASM_CASES_TAC `intern_word t (2 * val(v:int64) + 1) = (k1:int64)` THEN
  ASM_REWRITE_TAC[TISA_WP_SKIP] THENL [ALL_TAC; HF_PROBE_MISS_TAC] THEN
  MATCH_MP_TAC (SPECL [`t:tisa_state`;`sl:tisa_state`;`k0:int64`;`k1:int64`;`d:num`;
      `tail:tisa_state`;`v:int64`] HF_PROBE_PUBLISH_WP) THEN
  ASM_REWRITE_TAC[intern_has] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HF_PROBE_FOUND_POST THEN ASM_REWRITE_TAC[]);;

let HF_PROBE_WP = prove
 (hf_probe_goal,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[HF_PROBE_WP_SPLIT;GSYM hf_probe_post;ETA_AX] THEN
  MATCH_MP_TAC (SPECL [`t:tisa_state`;`sl:tisa_state`;`k0:int64`;`k1:int64`;`d:num`;
      `s:tisa_state`] HF_PROBE_HEAD_WP) THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:tisa_state` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[HF_PROBE_B_WP_SPLIT] THEN
  let p = `intern_slot t (intern_pos t (intern_hash k0 k1) d)` in
  MATCH_MP_TAC (SPECL [`t:tisa_state`;`sl:tisa_state`;`k0:int64`;`k1:int64`;`d:num`;
      `u:tisa_state`;p] HF_PROBE_PREPARE_WP) THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `row:tisa_state` THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let v = mk_binop `word_sub:int64->int64->int64` p `word 1:int64` in
  MATCH_MP_TAC (SPECL [`t:tisa_state`;`sl:tisa_state`;`k0:int64`;`k1:int64`;`d:num`;
      `row:tisa_state`;p;v] HF_PROBE_ROWS_WP) THEN
  ASM_REWRITE_TAC[]);;

(* Split the actual lookup into initialization, the counted probe, and exit. *)
let hf_lookup_setup,hf_lookup_finish =
  let seq = `TSeq:tisa_stmt->tisa_stmt->tisa_stmt` in
  let rec split n s =
    if n = 0 then ([],s) else
    match strip_comb s with
    | h,[a;b] when h = seq ->
        let parts,tail = split (n - 1) b in a::parts,tail
    | _ -> failwith "hyps_find lookup initialization" in
  let steps,tail = split 19 (rhs(concl hf_lookup)) in
  match strip_comb tail with
  | h,[loop;finish] when h = seq && loop = `hf_big 5 6 7 8 128 136 hf_probe` ->
      new_definition(mk_eq(`hf_lookup_setup:tisa_stmt`,
        end_itlist (fun a b -> list_mk_comb(seq,[a;b])) steps)),
      new_definition(mk_eq(`hf_lookup_finish:tisa_stmt`,finish))
  | _ -> failwith "hyps_find lookup tail";;

let HF_LOOKUP_WP_SPLIT = prove
 (`!Q R s. tisa_wp hf_lookup Q R s <=>
    tisa_wp hf_lookup_setup
      (\u. tisa_wp (hf_big 5 6 7 8 128 136 hf_probe)
        (\v. tisa_wp hf_lookup_finish Q R v) R u) R s`,
  REWRITE_TAC[hf_lookup;hf_lookup_setup;hf_lookup_finish;TISA_WP_SEQ]);;

let HF_LOOKUP_SETUP_WP = prove
 (`!t s k0 k1 Q.
     hf_ctx t /\ hf_ante t /\ hf_ro t s /\
     hf_w t s 48 = k0 /\ hf_w t s 56 = k1 /\
     (!u. hf_look_inv t s k0 k1 0 u ==> Q u)
     ==> tisa_wp hf_lookup_setup Q (hf_R t) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hf_w]) THEN HF_PREP_TAC `s:tisa_state` THEN
  REWRITE_TAC[hf_lookup_setup] THEN LEAF_FOCUS_TAC TISA_VCG_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC([hf_look_inv;hf_look_keeps;hf_w;WORD_ADD_0;LT] @ HF_KEEP_EXPAND) THEN
  REPEAT CONJ_TAC THEN
  FIRST [HF_RO_CHAIN_TAC THEN NO_TAC;
         LEAF_FOCUS_TAC TISA_STATE_NORM_TAC THEN
         ASM_REWRITE_TAC[intern_hash;intern_slots;GSYM tisa_len]]);;

let HF_LOOKUP_COMPLETE_ABSENT = prove
 (`!t sl k0 k1 s.
     hf_ante t /\ hf_look_inv t sl k0 k1 (val(intern_slots t)) s
     ==> !i. i < val(intern_count t) ==> ~intern_has t i k0 k1`,
  REWRITE_TAC[hf_ante;hf_look_inv] THEN MESON_TAC[HF_ABSENT]);;

let HF_LOOKUP_FLAG_CLASH_TAC =
  FIRST_ASSUM(CONTR_TAC o CONV_RULE NUM_REDUCE_CONV o
    REWRITE_RULE[COND_ID;tisa_bool;GSYM VAL_EQ;VAL_WORD_0;VAL_WORD_1] o
    check (fun th -> frees(concl th) = []));;

let HF_LOOKUP_FINISH_WP = prove
 (`!t sl k0 k1 s Q.
     hf_ctx t /\ hf_ante t /\
     ((!i. i < val(intern_count t) ==> ~intern_has t i k0 k1) ==> ~hf_cond t) /\
     (hf_look_inv t sl k0 k1 (val(intern_slots t)) s \/ hf_look_found t sl k0 k1 s) /\
     (!u. hf_look_found t sl k0 k1 u ==> Q u)
     ==> tisa_wp hf_lookup_finish Q (hf_R t) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  DISJ_CASES_THEN ASSUME_TAC (ASSUME
    `hf_look_inv t sl k0 k1 (val(intern_slots t)) s \/ hf_look_found t sl k0 k1 s`) THENL
   [SUBGOAL_THEN `~hf_cond t` ASSUME_TAC THENL
     [MATCH_MP_TAC (ASSUME `(!i. i < val(intern_count t) ==> ~intern_has t i k0 k1) ==> ~hf_cond t`) THEN
      MATCH_MP_TAC (SPECL [`t:tisa_state`;`sl:tisa_state`;`k0:int64`;`k1:int64`;`s:tisa_state`]
        HF_LOOKUP_COMPLETE_ABSENT) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[hf_look_inv] (ASSUME `hf_look_inv t sl k0 k1 (val(intern_slots t)) s`)) THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[hf_w]) THEN HF_PREP_TAC `s:tisa_state` THEN
    REWRITE_TAC[hf_lookup_finish] THEN LEAF_FOCUS_TAC TISA_VCG_TAC THEN
    TRY HF_LOOKUP_FLAG_CLASH_TAC THEN
    MATCH_MP_TAC HF_R_REFUSED THEN ASM_REWRITE_TAC[];
    MP_TAC(REWRITE_RULE[hf_look_found] (ASSUME `hf_look_found t sl k0 k1 s`)) THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[hf_w]) THEN HF_PREP_TAC `s:tisa_state` THEN
    REWRITE_TAC[hf_lookup_finish] THEN LEAF_FOCUS_TAC TISA_VCG_TAC THEN
    TRY HF_LOOKUP_FLAG_CLASH_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    REPEAT(MATCH_MP_TAC HF_LOOK_FOUND_SETREG THEN CONJ_TAC THENL [ALL_TAC;CONV_TAC NUM_REDUCE_CONV]) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let HF_LOOKUP_REGION = prove
 (`!t sl k0 k1 i s. hf_look_inv t sl k0 k1 i s
         ==> hf_ro t s /\ hf_w t s 128 = intern_slots t`,
  REWRITE_TAC[hf_look_inv] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let HF_LOOKUP_WP = prove
 (`!t sl k0 k1 Q.
     hf_ctx t /\ hf_ante t /\ hf_ro t sl /\
     hf_w t sl 48 = k0 /\ hf_w t sl 56 = k1 /\ hf_w t sl 88 = intern_count t /\
     ((!i. i < val(intern_count t) ==> ~intern_has t i k0 k1) ==> ~hf_cond t) /\
     (!s. hf_look_found t sl k0 k1 s ==> Q s)
     ==> tisa_wp hf_lookup Q (hf_R t) sl`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[HF_LOOKUP_WP_SPLIT] THEN
  MATCH_MP_TAC(SPECL [`t:tisa_state`;`sl:tisa_state`;`k0:int64`;`k1:int64`] HF_LOOKUP_SETUP_WP) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `start:tisa_state` THEN DISCH_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP HF_LOOKUP_REGION (ASSUME `hf_look_inv t sl k0 k1 0 start`)) THEN
  SUBGOAL_THEN `val(intern_slots t) < 2 EXP 62` ASSUME_TAC THENL
   [(let facts = CONJUNCTS(MATCH_MP HF_EXPAND_CTX (ASSUME `hf_ctx t`)) in
    let len = find (fun th -> concl th = `8 <= val(tisa_len t 1)`) facts in
    let ok = CONJUNCT1(REWRITE_RULE[hf_ante] (ASSUME `hf_ante t`)) in
    let bounds = MATCH_MP (SPEC `t:tisa_state` HF_INTERN_BOUNDS) (CONJ len ok) in
    MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 bounds))) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC); ALL_TAC] THEN
  MP_TAC(ISPECL [`t:tisa_state`;`128`;`136`;`hf_probe`;`hf_look_inv t sl k0 k1`;
                 `hf_look_found t sl k0 k1`;`hf_R t`;`start:tisa_state`;`val(intern_slots t)`] HF_BIG_W_B) THEN
  BETA_TAC THEN REWRITE_TAC[WORD_VAL] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(SPECL [`t:tisa_state`;`sl:tisa_state`;`k0:int64`;`k1:int64`;
                                               `i:num`;`s:tisa_state`] HF_LOOKUP_REGION) THEN
      FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HF_LOOK_INV_SETREG THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HF_LOOK_INV_SCRATCH THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      SIMP_TAC[hf_look_found];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HF_LOOK_FOUND_SETREG THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HF_LOOK_FOUND_STORE THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC(SPECL [`t:tisa_state`;`sl:tisa_state`;`k0:int64`;`k1:int64`;
                                               `i:num`;`s:tisa_state`] HF_PROBE_WP) THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP HF_WP_POST) THEN
    X_GEN_TAC `out:tisa_state` THEN BETA_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(SPECL [`t:tisa_state`;`sl:tisa_state`;`k0:int64`;`k1:int64`;`out:tisa_state`] HF_LOOKUP_FINISH_WP) THEN
    ASM_REWRITE_TAC[]]);;
