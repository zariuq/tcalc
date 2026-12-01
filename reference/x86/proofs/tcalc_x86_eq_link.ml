(* ========================================================================= *)
(* Whole-object ELF linking lemma and verified core/UF leaf helpers for      *)
(* build/tcalc_x86_eq.o (5,475 bytes, 0 relocations, 0 .data/.bss).          *)
(* Proves:                                                                   *)
(*   - Slice 1:  .Leq_fuel_tick        [0x0000 .. 0x0028) (40 bytes)         *)
(*   - Slice 4:  .Leq_uf_find          [0x00dd .. 0x0108) (43 bytes)         *)
(*   - Slice 5:  .Leq_uf_union         [0x0108 .. 0x0187) (127 bytes)        *)
(*   - Slice 11: .Leq_bsearch_u64      [0x03e3 .. 0x0418) (53 bytes)         *)
(*   - Slice 13: tcalc_x86_eq_cc_equiv [0x0628 .. 0x068d) (101 bytes)        *)
(* Plus algebraic equivalence-relation & forest invariants for union-find.   *)
(* ========================================================================= *)

let tcalc_x86_eq_text_bytes = read_tcalc_text tcalc_x86_core_object;;
let tcalc_x86_eq_mc =
  define_word_list "tcalc_x86_eq_mc" (term_of_bytes tcalc_x86_eq_text_bytes);;

let TCALC_X86_EQ_MC_LENGTH =
  let n = Bytes.length tcalc_x86_eq_text_bytes in
  prove
   (mk_eq (`LENGTH tcalc_x86_eq_mc`, mk_small_numeral n),
    REWRITE_TAC[tcalc_x86_eq_mc; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let prove_eq_slice_loaded (off:int) (slice_def:thm) =
  let slice_const = lhs (concl slice_def) in
  let slice_len = List.length (dest_list (rhs (concl slice_def))) in
  let total_len = Bytes.length tcalc_x86_eq_text_bytes in
  let pre_tm = term_of_bytes (Bytes.sub tcalc_x86_eq_text_bytes 0 off) in
  let post_tm = term_of_bytes (Bytes.sub tcalc_x86_eq_text_bytes (off + slice_len)
                                         (total_len - off - slice_len)) in
  let split_eq = prove
   (mk_eq (lhs (concl tcalc_x86_eq_mc),
           mk_binop `APPEND:byte list->byte list->byte list` pre_tm
             (mk_binop `APPEND:byte list->byte list->byte list` slice_const post_tm)),
    REWRITE_TAC[tcalc_x86_eq_mc; slice_def; APPEND]) in
  let pre_len_th = prove
   (mk_eq (mk_comb (`LENGTH:byte list->num`, pre_tm), mk_small_numeral off),
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV) in
  prove
   (mk_forall (`s:x86state`, mk_forall (`pc:num`,
      mk_imp (`bytes_loaded s (word pc) tcalc_x86_eq_mc`,
              mk_comb (mk_comb (`bytes_loaded s`,
                mk_comb (`word:num->int64`,
                  mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off))),
                slice_const)))),
    REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [split_eq] THEN
    REWRITE_TAC[bytes_loaded_append; pre_len_th; GSYM WORD_ADD] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let prove_eq_slice_nonoverlap (off:int) (slice_def:thm) =
  let slice_len = List.length (dest_list (rhs (concl slice_def))) in
  let total_len = Bytes.length tcalc_x86_eq_text_bytes in
  prove
   (mk_forall (`pc:num`, mk_forall (`a:int64`, mk_forall (`n:num`,
      mk_imp
        (list_mk_comb (`nonoverlapping:int64#num->int64#num->bool`,
          [mk_pair (`word pc:int64`, mk_small_numeral total_len);
           mk_pair (`a:int64`, `n:num`)]),
         list_mk_comb (`nonoverlapping:int64#num->int64#num->bool`,
          [mk_pair (mk_comb (`word:num->int64`, mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off)),
                    mk_small_numeral slice_len);
           mk_pair (`a:int64`, `n:num`)]))))),
    REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

(* Shared scalar & address lemmas for eq proofs *)
let rec eq_type_has_x86state ty =
  if ty = `:x86state` then true
  else if is_type ty then exists eq_type_has_x86state (snd (dest_type ty))
  else false;;

let eq_term_has_x86state tm =
  can (find_term (fun t -> (is_var t || is_const t) && eq_type_has_x86state (type_of t))) tm;;

let ASSIGNS_BYTES_0 = prove
 (`!a:int64. ASSIGNS (memory :> bytes (a, 0)) = (=)`,
  GEN_TAC THEN
  SUBGOAL_THEN `!m v. write (bytes (a:int64, 0)) v m = m` ASSUME_TAC THENL
  [REPEAT GEN_TAC THEN
   MP_TAC (AP_THM (AP_THM (ISPEC `a:int64` (CONJUNCT1 ASSIGNS_BYTES)) `m:int64->byte`)
                  `write (bytes (a:int64, 0)) v m`) THEN
   REWRITE_TAC[ASSIGNS_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `extensionally_valid_component (memory:(x86state,int64->byte)component)` MP_TAC THENL
  [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[extensionally_valid_component; FUN_EQ_THM; ASSIGNS_THM; WRITE_COMPONENT_COMPOSE] THEN
  ASM_MESON_TAC[]);;

let PRESERVE_READ_BY_MAYCHANGE_TAC : tactic =
  let raw = PRESERVE_READ_BY_MAYCHANGE_TAC in
  let has_mc_cond c =
    maychange_term c &&
    can (find_term (fun t -> is_const t && fst (dest_const t) = "COND")) c in
  let has_bytes_0 c =
    can (find_term (fun t ->
      match t with
      | Comb(Const("bytes", _), Comb(Comb(Const(",", _), _), z)) when z = `0` -> true
      | _ -> false)) c in
  let clean_mc_th simple_hyps th =
    let c = concl th in
    if not (maychange_term c) then th
    else
      let th1 = if has_mc_cond c then REWRITE_RULE simple_hyps th else th in
      if has_bytes_0 (concl th1) then REWRITE_RULE[MAYCHANGE; ASSIGNS_BYTES_0; SEQ_ID] th1 else th1 in
  let is_bare_nov c =
    is_comb c && is_comb (rator c) &&
    is_const (rator (rator c)) && fst (dest_const (rator (rator c))) = "nonoverlapping" in
  let has_nov c =
    can (find_term (fun t -> is_const t && fst (dest_const t) = "nonoverlapping")) c in
  let has_enc c =
    can (find_term (fun t -> is_const t && mem (fst (dest_const t)) ["ensures"; "eventually"; "MAYCHANGE"])) c in
  let get_simple_hyps asl =
    mapfilter (fun (_, th) ->
      let c = concl th in
      if not (eq_term_has_x86state c) && not (is_forall c) && not (is_imp c) &&
         not (has_nov c) && not (has_enc c)
      then th else fail()) asl in
  let run_with_cond_mc (asl, _ as gl) =
    if exists (fun (_, th) -> let c = concl th in has_mc_cond c || (maychange_term c && has_bytes_0 c)) asl then
      let simple_hyps = get_simple_hyps asl in
      (RULE_ASSUM_TAC (clean_mc_th simple_hyps) THEN raw) gl
    else raw gl in
  let is_unsolved_preserve orig_asl (asl', w') =
    exists (fun (_, th) ->
      let c = concl th in
      maychange_term c && is_comb c && is_comb (rator c) &&
      not (exists (fun (_, h) -> concl h = c) orig_asl) &&
      can (find_term ((=) (rand c))) w') asl' ||
    (is_eq w' && is_comb (lhs w') && is_comb (rhs w') &&
     rator (lhs w') = rator (rhs w') &&
     can (find_term (fun t -> is_const t && fst (dest_const t) = "read")) (rator (lhs w'))) in
  let get_extra_state_hyps asl simple_hyps existing =
    itlist (fun (_, th) acc ->
      let c = concl th in
      if is_imp c && eq_term_has_x86state c && not (has_enc c) && not (is_forall c) then
        let th' = REWRITE_RULE simple_hyps th in
        if is_imp (concl th') then acc
        else
          let cs = filter (fun h ->
            let hc = concl h in
            not (mem hc existing) && not (mem hc (map concl acc))) (CONJUNCTS th') in
          cs @ acc
      else acc) asl [] in
  let rec collect_cond_guards top_frees tm acc =
    match tm with
    | Comb(Comb(Comb(Const("COND", _), b), t1), t2) ->
        let acc1 =
          if not (eq_term_has_x86state b) && subset (frees b) top_frees && not (mem b acc)
          then b :: acc else acc in
        collect_cond_guards top_frees t2 (collect_cond_guards top_frees t1 acc1)
    | Comb(f, x) -> collect_cond_guards top_frees x (collect_cond_guards top_frees f acc)
    | Abs(_, body) -> collect_cond_guards top_frees body acc
    | _ -> acc in
  let run_prepped (asl, _ as gl) =
    let simple_hyps = get_simple_hyps asl in
    let existing = map (fun (_, th) -> concl th) asl in
    let extra_novs = itlist (fun (_, th) acc ->
      let c = concl th in
      if not (is_bare_nov c) && has_nov c && not (has_enc c) then
        let th' = REWRITE_RULE simple_hyps th in
        let cs = filter (fun h ->
          let hc = concl h in
          is_bare_nov hc && not (mem hc existing) && not (mem hc (map concl acc))) (CONJUNCTS th') in
        cs @ acc
      else acc) asl [] in
    let extra_lens = mapfilter (fun (_, th) ->
      let c = concl th in
      if not (has_enc c) &&
         can (find_term (fun t -> is_const t && fst (dest_const t) = "LENGTH")) c &&
         can (find_term (fun t -> is_const t && fst (dest_const t) = "CONS")) c then
        let th' = REWRITE_RULE[LENGTH] th in
        if concl th' = c || mem (concl th') existing then fail() else th'
      else fail()) asl in
    let extra_state = get_extra_state_hyps asl simple_hyps existing in
    (RULE_ASSUM_TAC (fun th ->
       let c = concl th in
       if (has_nov c && not (has_enc c)) || has_mc_cond c then REWRITE_RULE simple_hyps th else th) THEN
     MAP_EVERY ASSUME_TAC (extra_lens @ extra_novs @ extra_state) THEN
     run_with_cond_mc) gl in
  let prep_and_retry (asl, _ as gl) =
    let simple_hyps = get_simple_hyps asl in
    let existing = map (fun (_, th) -> concl th) asl in
    let mc_conds = itlist (fun (_, th) acc ->
      let c = concl th in
      if has_mc_cond c then
        let c' = concl (REWRITE_RULE simple_hyps th) in
        collect_cond_guards (frees c') c' acc
      else acc) asl [] in
    let mc_conds = filter (fun b -> not (mem b existing) && not (mem (mk_neg b) existing)) mc_conds in
    if mc_conds <> [] then
      Some ((MAP_EVERY ASM_CASES_TAC mc_conds THEN run_prepped) gl)
    else
      let extra_novs = itlist (fun (_, th) acc ->
        let c = concl th in
        if not (is_bare_nov c) && has_nov c && not (has_enc c) then
          let th' = REWRITE_RULE simple_hyps th in
          let cs = filter (fun h ->
            let hc = concl h in
            is_bare_nov hc && not (mem hc existing) && not (mem hc (map concl acc))) (CONJUNCTS th') in
          cs @ acc
        else acc) asl [] in
      let extra_lens = mapfilter (fun (_, th) ->
        let c = concl th in
        if not (has_enc c) &&
           can (find_term (fun t -> is_const t && fst (dest_const t) = "LENGTH")) c &&
           can (find_term (fun t -> is_const t && fst (dest_const t) = "CONS")) c then
          let th' = REWRITE_RULE[LENGTH] th in
          if concl th' = c || mem (concl th') existing then fail() else th'
        else fail()) asl in
      let extra_state = get_extra_state_hyps asl simple_hyps existing in
      if extra_novs = [] && extra_lens = [] && extra_state = [] then None
      else Some ((MAP_EVERY ASSUME_TAC (extra_lens @ extra_novs @ extra_state) THEN run_with_cond_mc) gl) in
  fun (asl, _ as gl) ->
    try
      let (_, gls, _ as res) = run_with_cond_mc gl in
      if exists (is_unsolved_preserve asl) gls then
        (match prep_and_retry gl with Some res' -> res' | None -> res)
      else if gls <> [] then
        let simple_hyps = get_simple_hyps asl in
        let existing = map (fun (_, th) -> concl th) asl in
        let extra_state = get_extra_state_hyps asl simple_hyps existing in
        if extra_state = [] then res
        else (MAP_EVERY ASSUME_TAC extra_state THEN run_with_cond_mc) gl
      else res
    with Failure msg ->
      (match prep_and_retry gl with Some res' -> res' | None -> failwith msg);;

let WORD_BYTE_JOIN_MOD256 = prove
 (`(!(hi:(56)word) (lo:byte). (word (val (word_join hi lo:int64) MOD 256):byte) = lo) /\
   (!(hi:(24)word) (lo:byte). (word (val (word_join hi lo:int32) MOD 256):byte) = lo) /\
   (!(b:byte). (word (val (word_zx (word_zx b:int32):int64) MOD 256):byte) = b) /\
   (!(b:byte). (word_subword (word_zx (word_zx b:int32):int64) (0, 32):int32) = word_zx b)`,
  REPEAT CONJ_TAC THENL [
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `val (word_join (hi:(56)word) (lo:byte):int64) MOD 256 = val lo`
      (fun th -> REWRITE_TAC[th; WORD_VAL]) THEN
    REWRITE_TAC[VAL_WORD_JOIN; DIMINDEX_8; DIMINDEX_64] THEN
    MP_TAC (ISPEC `hi:(56)word` VAL_BOUND) THEN MP_TAC (ISPEC `lo:byte` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_8; DIMINDEX_CONV `dimindex(:56)`; ARITH_RULE `2 EXP 8 = 256`] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(256 * val (hi:(56)word) + val (lo:byte)) MOD 2 EXP 64 = 256 * val hi + val lo` SUBST1_TAC THENL
    [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REWRITE_TAC[MOD_MULT_ADD] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC];
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `val (word_join (hi:(24)word) (lo:byte):int32) MOD 256 = val lo`
      (fun th -> REWRITE_TAC[th; WORD_VAL]) THEN
    REWRITE_TAC[VAL_WORD_JOIN; DIMINDEX_8; DIMINDEX_32] THEN
    MP_TAC (ISPEC `hi:(24)word` VAL_BOUND) THEN MP_TAC (ISPEC `lo:byte` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_8; DIMINDEX_CONV `dimindex(:24)`; ARITH_RULE `2 EXP 8 = 256`] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(256 * val (hi:(24)word) + val (lo:byte)) MOD 2 EXP 32 = 256 * val hi + val lo` SUBST1_TAC THENL
    [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REWRITE_TAC[MOD_MULT_ADD] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC];
    GEN_TAC THEN
    SUBGOAL_THEN `val (word_zx (word_zx (b:byte):int32):int64) = val b` (fun h ->
      REWRITE_TAC[h; GSYM VAL_EQ; VAL_WORD; DIMINDEX_8; ARITH_RULE `2 EXP 8 = 256`; MOD_MOD_REFL] THEN
      MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC) THEN
    REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
    MP_TAC (ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN DISCH_TAC THEN
    SUBGOAL_THEN `val (b:byte) MOD 2 EXP 32 = val b` (fun h -> REWRITE_TAC[h]) THENL
    [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC];
    CONV_TAC WORD_BLAST
  ]);;

let RESOLVE_RIP_TAC =
  let base_resolve = RESOLVE_RIP_TAC in
  fun rws -> base_resolve (WORD_BYTE_JOIN_MOD256 :: rws);;

let ABBREV_TAC =
  let raw_abbrev = ABBREV_TAC in
  fun tm gl -> raw_abbrev (inst_goal_tyvars gl tm) gl;;

let PRESERVE_EQ_BYTES_TAC : tactic =
  fun (asl, w as gl) ->
    if not (can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes_loaded")) w &&
            can (find_term (fun t -> is_const t && fst (dest_const t) = "tcalc_x86_eq_mc")) w)
    then failwith "PRESERVE_EQ_BYTES_TAC"
    else
      (REWRITE_TAC[bytes_loaded; TCALC_X86_EQ_MC_LENGTH] THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN
       FIRST_ASSUM (MP_TAC o check (fun th ->
         can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes_loaded")) (concl th) &&
         can (find_term (fun t -> is_const t && fst (dest_const t) = "tcalc_x86_eq_mc")) (concl th))) THEN
       SIMP_TAC[bytes_loaded; TCALC_X86_EQ_MC_LENGTH]) gl;;

let eq_is_nonoverlap_const t =
  if not (is_const t) then false
  else
    let s = fst (dest_const t) in
    let n = String.length s in
    s = "nonoverlapping" ||
    (n >= 10 && String.sub s (n - 10) 10 = "nonoverlap");;

let eq_term_has_bad_const bad tm =
  can (find_term (fun t ->
    eq_is_nonoverlap_const t ||
    (is_const t && mem (fst (dest_const t)) bad))) tm;;

let FAST_ASM_MESON_TAC =
  let has_suffix suf s =
    let ls = String.length s and lf = String.length suf in
    ls >= lf && String.sub s (ls - lf) lf = suf in
  let rec tsize t =
    match t with
    | Comb(f, x) -> 1 + tsize f + tsize x
    | Abs(_, b) -> 1 + tsize b
    | _ -> 1 in
  let bad_consts = ["bytes_loaded"; "ensures"; "eventually"; "MAYCHANGE"; "ASSIGNS"; "maychange"] in
  let is_heavy_const want_nonov t =
    if not (is_const t) then false
    else
      let nm = fst (dest_const t) in
      mem nm bad_consts ||
      (not want_nonov && (nm = "nonoverlapping" || has_suffix "_nonoverlap" nm)) ||
      has_suffix "_halts" nm || has_suffix "_ro_mem" nm || has_suffix "_contract" nm in
  let is_skip_fold t =
    if not (is_const t) then false
    else
      let nm = fst (dest_const t) in
      mem nm bad_consts || nm = "nonoverlapping" ||
      has_suffix "_nonoverlap" nm || has_suffix "_halts" nm in
  let abbrev_fold_solve ths (asl, w as g) =
    let simple_props = mapfilter (fun (_, th) ->
      let c = concl th in
      if tsize c <= 24 && not (is_forall c) && not (is_exists c) &&
         not (is_eq c && is_var (rhs c)) && not (eq_term_has_x86state c) &&
         not (can (find_term is_skip_fold) c)
      then th else fail()) asl in
    let abbrev_eqs = mapfilter (fun (_, th) ->
      let c0 = concl th in
      if is_eq c0 && is_var (rhs c0) && not (is_var (lhs c0)) && not (is_const (lhs c0)) &&
         not (free_in (rhs c0) (lhs c0)) && not (eq_term_has_x86state c0)
      then
        let th' = if simple_props = [] then th else REWRITE_RULE simple_props th in
        let c = concl th' in
        if is_eq c && is_var (rhs c) && not (is_var (lhs c)) && not (is_const (lhs c)) &&
           not (free_in (rhs c) (lhs c))
        then th' else fail()
      else fail()) asl in
    let rew = if abbrev_eqs = [] then I else PURE_REWRITE_RULE abbrev_eqs in
    let cand = itlist (fun (_, th) acc ->
      let c = concl th in
      if not (can (find_term is_skip_fold) c) then CONJUNCTS (rew th) @ acc else acc) asl [] in
    try ACCEPT_TAC (find (fun th -> concl th = w) cand) g
    with Failure _ ->
      let small = filter (fun th -> tsize (concl th) <= 120) cand in
      let (_, gls, _ as res) = REWRITE_TAC (small @ ths) g in
      if gls = [] then res else failwith "unsolved" in
  fun ths (asl, w as g) ->
    try abbrev_fold_solve ths g
    with Failure _ ->
    let want_nonov =
      can (find_term (fun t -> is_const t && fst (dest_const t) = "nonoverlapping")) w in
    let goal_has_state = eq_term_has_x86state w in
    let keep =
      map snd (filter (fun (_, th) ->
        let c = concl th in
        tsize c <= 120 &&
        (goal_has_state || not (eq_term_has_x86state c)) &&
        not (can (find_term (is_heavy_const want_nonov)) c)) asl) in
    let run lim ts = POP_ASSUM_LIST (K ALL_TAC) THEN GEN_MESON_TAC 0 lim 1 (ts @ ths) in
    (run 18 keep) g;;

let ASM_MESON_TAC = FAST_ASM_MESON_TAC;;

let SAFE_ARITH_TAC =
  let raw_safe = SAFE_ARITH_TAC in
  fun (_, w as g) ->
    try raw_safe g
    with Failure msg ->
      if is_conj w then
        (ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
         TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN raw_safe) g
      else failwith msg;;

let FAST_ASM_ARITH_TAC =
  let raw_asm_arith = ASM_ARITH_TAC in
  fun (asl, _ as g) ->
    try SAFE_ARITH_TAC g
    with Failure _ ->
      if length asl <= 25 then raw_asm_arith g
      else failwith "FAST_ASM_ARITH_TAC: SAFE_ARITH_TAC failed on large asl";;

let ASM_ARITH_TAC = FAST_ASM_ARITH_TAC;;

let JA_SIMP = CONJ JA_SIMP (ARITH_RULE
  `(!a b. ~(a < b \/ a = b) <=> b < a) /\
   (!a b. ~(a = b \/ a < b) <=> b < a) /\
   (!a b. (a < b \/ a = b) <=> ~(b < a)) /\
   (!a b. (a = b \/ a < b) <=> ~(b < a))`);;

let CMP32_CF_EQ = CONJ CMP32_CF_EQ (prove
 (`(!x:int32 n.
      (((&(val x):int) - &n = &(val (word_sub x (word n)))) <=> n <= val x)) /\
   (!n (y:int32). val (word n:int32) = n ==>
      (((&n:int) - &(val y) = &(val (word_sub (word n) y))) <=> val y <= n)) /\
   (!n (y:int32). n < 2 EXP 32 ==>
      (((&n:int) - &(val y) = &(val (word_sub (word n) y))) <=> val y <= n))`,
  REPEAT CONJ_TAC THENL [
    REPEAT GEN_TAC THEN
    MP_TAC (ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
    ASM_CASES_TAC `n <= val (x:int32)` THEN ASM_REWRITE_TAC[] THENL [
      SUBGOAL_THEN `val (word n:int32) = n` (fun h ->
        MP_TAC (SPECL [`x:int32`; `word n:int32`] CMP32_CF_EQ) THEN ASM_REWRITE_TAC[h]) THEN
      REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      REWRITE_TAC[INT_EQ_SUB_RADD; INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC
    ];
    REPEAT STRIP_TAC THEN MP_TAC (SPECL [`word n:int32`; `y:int32`] CMP32_CF_EQ) THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `val (word n:int32) = n` (fun h ->
      MP_TAC (SPECL [`word n:int32`; `y:int32`] CMP32_CF_EQ) THEN ASM_REWRITE_TAC[h]) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]
  ]));;

let CMP64_CF_EQ = CONJ CMP64_CF_EQ (prove
 (`(!x:int64 n.
      (((&(val x):int) - &n = &(val (word_sub x (word n)))) <=> n <= val x)) /\
   (!n (y:int64). val (word n:int64) = n ==>
      (((&n:int) - &(val y) = &(val (word_sub (word n) y))) <=> val y <= n)) /\
   (!n (y:int64). n < 2 EXP 64 ==>
      (((&n:int) - &(val y) = &(val (word_sub (word n) y))) <=> val y <= n))`,
  REPEAT CONJ_TAC THENL [
    REPEAT GEN_TAC THEN
    MP_TAC (ISPEC `x:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN DISCH_TAC THEN
    ASM_CASES_TAC `n <= val (x:int64)` THEN ASM_REWRITE_TAC[] THENL [
      SUBGOAL_THEN `val (word n:int64) = n` (fun h ->
        MP_TAC (SPECL [`x:int64`; `word n:int64`] CMP64_CF_EQ) THEN ASM_REWRITE_TAC[h]) THEN
      REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      REWRITE_TAC[INT_EQ_SUB_RADD; INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC
    ];
    REPEAT STRIP_TAC THEN MP_TAC (SPECL [`word n:int64`; `y:int64`] CMP64_CF_EQ) THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `val (word n:int64) = n` (fun h ->
      MP_TAC (SPECL [`word n:int64`; `y:int64`] CMP64_CF_EQ) THEN ASM_REWRITE_TAC[h]) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]
  ]));;

let WORD_SUBWORD_WORD_32 = CONJ WORD_SUBWORD_WORD_32 WORD_ZX_WORD_32;;

let RESOLVE_RIP_TAC =
  let raw_resolve = RESOLVE_RIP_TAC in
  fun rws ->
    RULE_ASSUM_TAC (fun th ->
      let c = concl th in
      if is_eq c && can (find_term (fun t -> is_const t && fst (dest_const t) = "RIP")) (lhs c) &&
         can (find_term is_cond) (rhs c)
      then REWRITE_RULE[WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; CMP32_CF_EQ; CMP64_CF_EQ] th
      else th) THEN
    raw_resolve rws;;

let WORD_PC_TAC : tactic =
  let solve_pc =
    REWRITE_TAC[GSYM ADD_ASSOC; WORD_ADD; GSYM WORD_ADD_ASSOC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    (REFL_TAC ORELSE
     (AP_TERM_TAC THEN ARITH_TAC) ORELSE
     (CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC WORD_RULE)) in
  fun (asl, w as gl) ->
    if not (is_eq w) then failwith "WORD_PC_TAC: not eq"
    else if not (eq_term_has_x86state w) then solve_pc gl
    else if can (find_term (fun t -> is_const t && fst (dest_const t) = "RIP")) (lhs w) ||
            can (find_term (fun t -> is_var t && fst (dest_var t) = "pc")) (rhs w) then
      let pc_abbrevs = mapfilter (fun (_, th) ->
        let c = concl th in
        if is_eq c && is_var (rhs c) &&
           (let nm = fst (dest_var (rhs c)) in
            String.length nm >= 3 && String.sub nm 0 3 = "pc_")
        then SYM th else fail()) asl in
      (ASM_REWRITE_TAC[] THEN REWRITE_TAC pc_abbrevs THEN solve_pc) gl
    else failwith "WORD_PC_TAC: has x86state";;

let SPLIT_NONOVERLAP_CONJS_TAC : tactic =
  let nov_const = `nonoverlapping:int64#num->int64#num->bool` in
  let is_nov_atom t = is_comb t && fst (strip_comb t) = nov_const in
  let rec collect_pieces th =
    let c = concl th in
    if is_conj c then collect_pieces (CONJUNCT1 th) @ collect_pieces (CONJUNCT2 th)
    else [th] in
  fun (asl, _ as gl) ->
    if not (exists (fun (_, th) -> let c = concl th in is_conj c && is_nov_atom (lhand c)) asl)
    then ALL_TAC gl
    else
      let existing = map (fun (_, th) -> concl th) asl in
      let simple_hyps = lazy (mapfilter (fun (_, th) ->
        let c = concl th in
        if not (eq_term_has_x86state c) && not (is_forall c) && not (is_imp c) &&
           not (can (find_term (fun t -> is_const t && mem (fst (dest_const t)) ["ensures"; "eventually"; "MAYCHANGE"; "nonoverlapping"])) c)
        then th else fail()) asl) in
      let extras = itlist (fun (_, th) acc ->
        let c = concl th in
        if is_conj c && is_nov_atom (lhand c) then
          itlist (fun p a ->
            let cp = concl p in
            let a1 =
              if is_nov_atom cp && not (mem cp existing) && not (mem cp (map concl a))
              then p :: a else a in
            if is_imp cp && is_conj (rand cp) && is_nov_atom (lhand (rand cp)) &&
               not (mem (lhand (rand cp)) existing) && not (mem (lhand (rand cp)) (map concl a1)) then
              let ant_th = REWRITE_CONV (Lazy.force simple_hyps) (lhand cp) in
              if rand (concl ant_th) = `T` then
                let disch = MP p (EQT_ELIM ant_th) in
                itlist (fun q b ->
                  let cq = concl q in
                  if is_nov_atom cq && not (mem cq existing) && not (mem cq (map concl b))
                  then q :: b else b) (collect_pieces disch) a1
              else a1
            else a1) (collect_pieces th) acc
        else acc) asl [] in
      if extras = [] then ALL_TAC gl
      else MAP_EVERY ASSUME_TAC extras gl;;

let WORD_SUB_ADD_NORM = prove
 (`!(x:int64) m n.
     word_sub (word_add x (word m)) (word n) =
     if n <= m then word_add x (word (m - n)) else word_sub x (word (n - m))`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THENL [
    SUBGOAL_THEN `m = (m - n) + n`
      (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV o RAND_CONV) [th]) THENL
    [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE];
    SUBGOAL_THEN `n = (n - m) + m`
      (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [th]) THENL
    [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE]
  ]);;

let has_word_sub_add tm =
  can (find_term (fun t ->
    match t with
    | Comb(Comb(Const("word_sub", _), Comb(Comb(Const("word_add", _), _), Comb(Const("word", _), _))), Comb(Const("word", _), _)) -> true
    | _ -> false)) tm;;

let NORM_WORD_SUB_ADD_RULE =
  let step =
    REWRITE_RULE[WORD_SUB_0; WORD_ADD_0] o CONV_RULE NUM_REDUCE_CONV o
    REWRITE_RULE[WORD_SUB_SUB_NORM; WORD_ADD_ADD_NORM; WORD_SUB_ADD_NORM; WORD_ADD_SUB_NORM] in
  fun th ->
    if has_word_sub_add (concl th) then step (step (step th)) else th;;

let SAFE_SUBSUMED_MAYCHANGE_TAC : tactic =
  let raw = SAFE_SUBSUMED_MAYCHANGE_TAC in
  let step =
    REWRITE_TAC[WORD_SUB_SUB_NORM; WORD_ADD_ADD_NORM; WORD_SUB_ADD_NORM; WORD_ADD_SUB_NORM] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[WORD_SUB_0; WORD_ADD_0] in
  fun gl ->
    try raw gl
    with Failure _ ->
      (step THEN step THEN step THEN raw) gl;;

let SAFE_MONOTONE_MAYCHANGE_TAC : tactic =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;;

let STACK_MAYCHANGE_TAC frame_sz_tm =
  let rews = stack_frame_rews frame_sz_tm in
  NORM_STACK_ASSUMS_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE rews) THEN
  REWRITE_TAC rews THEN
  (((COND_CASES_TAC THEN (SAFE_MONOTONE_MAYCHANGE_TAC ORELSE MONOTONE_MAYCHANGE_TAC)) ORELSE
    (SAFE_MONOTONE_MAYCHANGE_TAC ORELSE MONOTONE_MAYCHANGE_TAC))
   ORELSE (fun (asl, w) ->
     let interesting = mapfilter (fun (_, th) ->
       let s = string_of_term (concl th) in
       if String.length s < 160 then s else fail()) asl in
     failwith ("STACK_MAYCHANGE_TAC failed on: " ^ string_of_term w ^
               "\n  short assums:\n  " ^ String.concat "\n  " interesting)));;

let RULE_ASSUM_TAC =
  let raw_rule = RULE_ASSUM_TAC in
  fun r -> raw_rule (fun th -> NORM_WORD_SUB_ADD_RULE (r th)) THEN SPLIT_NONOVERLAP_CONJS_TAC;;

let ANTS_TAC : tactic =
  let raw_ants = ANTS_TAC in
  let rec top_let_conv tm =
    if is_let tm then
      (RATOR_CONV (RATOR_CONV (REWR_CONV LET_DEF)) THENC
       RATOR_CONV BETA_CONV THENC BETA_CONV THENC
       TRY_CONV (REWR_CONV LET_END_DEF) THENC top_let_conv) tm
    else REFL tm in
  fun (asl, w as gl) ->
    try raw_ants gl
    with Failure _ ->
      (CONV_TAC (LAND_CONV (top_let_conv ORELSEC REWRITE_CONV[LET_DEF; LET_END_DEF])) THEN
       raw_ants) gl;;

let IH_ENSURES_TAC : tactic =
  let dedup_th = TAUT `a /\ b /\ a /\ c <=> a /\ b /\ c` in
  (REWRITE_TAC[LET_DEF; LET_END_DEF; CONJ_ASSOC; dedup_th] THEN BETA_TAC THEN SIMP_TAC[] THEN NO_TAC) ORELSE
  (REWRITE_TAC[LET_DEF; LET_END_DEF; CONJ_ASSOC; dedup_th] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
   ((SIMP_TAC[] THEN NO_TAC) ORELSE
    (DISCH_THEN (fun th ->
       let cth = try MATCH_MP ENSURES_SUBLEMMA_CALL th
                 with Failure _ ->
                   failwith ("IH_ENSURES_TAC: undischarged IH: " ^
                     (if is_imp (concl th) then string_of_term (lhand (concl th))
                      else string_of_term (concl th))) in
       MATCH_MP_TAC cth) THEN
     REPEAT CONJ_TAC THENL [
       X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
       REPEAT CONJ_TAC THEN
       TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
       TRY (fun (_, w as gl) ->
         let hw = fst (strip_comb w) in
         FIRST_X_ASSUM (fun h ->
           if fst (strip_comb (concl h)) = hw then
             MP_TAC h THEN ASM_REWRITE_TAC[] THEN TRY (DISCH_THEN ACCEPT_TAC) THEN NO_TAC
           else fail()) gl);
       REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
       MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
       REWRITE_TAC[FST; SND; LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
       REPEAT CONJ_TAC THEN
       TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
       TRY (fun (_, w as gl) ->
         let hw = fst (strip_comb w) in
         FIRST_X_ASSUM (fun h ->
           let c = concl h in
           if fst (strip_comb c) = hw || (is_cond c && is_cond w) then
             MP_TAC h THEN ASM_REWRITE_TAC[] THEN (DISCH_THEN ACCEPT_TAC ORELSE ASM_SIMP_TAC[]) THEN NO_TAC
           else fail()) gl)
     ])));;

let WORD_4_MUL_ZX32 = prove
 (`!(x:int32) (p:int64).
     word_add p (word (4 * val (word_zx x:int64))) = word_add p (word (4 * val x))`,
  REWRITE_TAC[VAL_WORD_ZX_32_64]);;

let EQ_NONOVERLAPPING_ARRAY_SLOT = prove
 (`!(a:int64) s n i j.
     s * n <= 2 EXP 64 /\ i < n /\ j < n /\ ~(i = j)
     ==> nonoverlapping (word_add a (word (s * i)), s)
                        (word_add a (word (s * j)), s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nonoverlapping; DIMINDEX_64] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_64_OFFSET_BOTH THEN
  SUBGOAL_THEN `s * i + s <= s * j \/ s * j + s <= s * i` MP_TAC THENL
  [DISJ_CASES_TAC (ARITH_RULE `i + 1 <= j \/ j + 1 <= i \/ i = j`) THENL
   [DISJ1_TAC THEN
    MATCH_MP_TAC (ARITH_RULE `s * (i + 1) <= s * j ==> s * i + s <= s * j`) THEN
    ASM_SIMP_TAC[LE_MULT_LCANCEL];
    POP_ASSUM DISJ_CASES_TAC THENL
    [DISJ2_TAC THEN
     MATCH_MP_TAC (ARITH_RULE `s * (j + 1) <= s * i ==> s * j + s <= s * i`) THEN
     ASM_SIMP_TAC[LE_MULT_LCANCEL];
     ASM_MESON_TAC[]]];
   STRIP_TAC THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `s * j + s <= s * n` MP_TAC THENL
    [REWRITE_TAC[ARITH_RULE `s * j + s = s * (j + 1)`] THEN
     MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC;
     ASM_ARITH_TAC];
    DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `s * i + s <= s * n` MP_TAC THENL
    [REWRITE_TAC[ARITH_RULE `s * i + s = s * (i + 1)`] THEN
     MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC;
     ASM_ARITH_TAC]]]);;

let EQ_IVAL_WORD_0 = prove
 (`ival (word 0:int64) = &0`,
  REWRITE_TAC[ival; VAL_WORD_0; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let EQ_IVAL_WORD_NEG1 = prove
 (`ival (word 0xffffffffffffffff:int64) = --(&1)`,
  REWRITE_TAC[ival; VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let EQ_BIT63_EQ_IVAL_LT_0 = prove
 (`!x:int64. bit 63 x <=> ival x < &0`,
  REWRITE_TAC[GSYM MSB_IVAL; DIMINDEX_64; ARITH_RULE `64 - 1 = 63`]);;

let EQ_WORD_USHR1_DIV2 = prove
 (`!x:int64. val (word_ushr x 1) = val x DIV 2`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_USHR; ARITH_RULE `2 EXP 1 = 2`]);;

let EQ_WORD_SHL_4_EQ_16 = prove
 (`!x:int64. word_shl x 4 = word (16 * val x)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SHL; VAL_WORD; DIMINDEX_64] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let EQ_NODE40_ADDR = prove
 (`!(base:int64) (u:int32).
     word_add (word_shl (word_add (word_zx u:int64) (word (4 * val (word_zx u:int64)))) 3) base =
     word_add base (word (40 * val u)) /\
     word_add base (word_shl (word_add (word_zx u:int64) (word (4 * val (word_zx u:int64)))) 3) =
     word_add base (word (40 * val u)) /\
     word_add (word_shl (word_add (word_zx u:int64) (word_mul (word 4) (word_zx u:int64))) 3) base =
     word_add base (word (40 * val u)) /\
     word_add base (word_shl (word_add (word_zx u:int64) (word_mul (word 4) (word_zx u:int64))) 3) =
     word_add base (word (40 * val u))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_40_MUL] THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE);;

let EQ_SIGNED_LT_CMP64 = SIGNED_CMP64_FLAGS;;

(* ========================================================================= *)
(* Slice 1: .Leq_fuel_tick [0x0000 .. 0x0028) (40 bytes)                     *)
(* ========================================================================= *)

let tcalc_x86_eq_fuel_tick_mc =
  assert_elf_slice "tcalc_x86_eq_fuel_tick_mc" tcalc_x86_core_object 0x0000
[
  0x83; 0xbf; 0xb0; 0x00; 0x00; 0x00; 0x00; (* 0x0000: cmpl   $0x0,0xb0(%rdi) *)
  0x74; 0x16;                               (* 0x0007: je     0x1f *)
  0x48; 0x8b; 0x87; 0x90; 0x00; 0x00; 0x00; (* 0x0009: mov    0x90(%rdi),%rax *)
  0x48; 0x85; 0xc0;                         (* 0x0010: test   %rax,%rax *)
  0x74; 0x10;                               (* 0x0013: je     0x25 *)
  0x48; 0xff; 0xc8;                         (* 0x0015: dec    %rax *)
  0x48; 0x89; 0x87; 0x90; 0x00; 0x00; 0x00; (* 0x0018: mov    %rax,0x90(%rdi) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;             (* 0x001f: mov    $0x1,%eax *)
  0xc3;                                     (* 0x0024: ret *)
  0x31; 0xc0;                               (* 0x0025: xor    %eax,%eax *)
  0xc3                                      (* 0x0027: ret *)
];;

let TCALC_X86_EQ_FUEL_TICK_EXEC = X86_MK_EXEC_RULE tcalc_x86_eq_fuel_tick_mc;;
let BYTES_LOADED_EQ_FUEL_TICK =
  prove_eq_slice_loaded 0x0000 tcalc_x86_eq_fuel_tick_mc;;

let TCALC_X86_EQ_FUEL_TICK_CORRECT = prove
 (`!pc vm fuel_en fuel stackpointer returnaddress.
     nonoverlapping (word pc, 40) (word_add vm (word 144), 8) /\
     nonoverlapping (stackpointer, 8) (word_add vm (word 144), 8)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_fuel_tick_mc /\
                read RIP s = word pc /\
                read RDI s = vm /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = (if ~(fuel_en = word 0) /\ fuel = word 0 then word 0 else word 1) /\
                read (memory :> bytes64 (word_add vm (word 144))) s =
                  (if ~(fuel_en = word 0) /\ ~(fuel = word 0) then word_sub fuel (word 1) else fuel))
           (MAYCHANGE [RIP; RSP; RAX] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_add vm (word 144), 8)] ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `fuel_en:int32 = word 0` THENL [
    ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_FUEL_TICK_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_FUEL_TICK_EXEC (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY SAFE_MONOTONE_MAYCHANGE_TAC;
    ASM_CASES_TAC `fuel:int64 = word 0` THENL [
      ASM_REWRITE_TAC[] THEN
      ENSURES_INIT_TAC "s0" THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_FUEL_TICK_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_FUEL_TICK_EXEC (3--5) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_FUEL_TICK_EXEC (6--7) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY SAFE_MONOTONE_MAYCHANGE_TAC;
      ASM_REWRITE_TAC[] THEN
      ENSURES_INIT_TAC "s0" THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_FUEL_TICK_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_FUEL_TICK_EXEC (3--5) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_FUEL_TICK_EXEC (6--9) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY SAFE_MONOTONE_MAYCHANGE_TAC
    ]
  ]);;

let TCALC_X86_EQ_FUEL_TICK_NOCHANGE = prove
 (`!(pc:num) (vm:int64) (fuel_en:int32) (fuel:int64) (stackpointer:int64) (returnaddress:int64).
     (fuel_en = word 0 \/ fuel = word 0)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_fuel_tick_mc /\
                read RIP s = word pc /\
                read RDI s = vm /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = (if ~(fuel_en = word 0) /\ fuel = word 0 then word 0 else word 1))
           (MAYCHANGE [RIP; RSP; RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THENL [
    ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_FUEL_TICK_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_FUEL_TICK_EXEC (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY SAFE_MONOTONE_MAYCHANGE_TAC;
    ASM_CASES_TAC `fuel_en:int32 = word 0` THENL [
      ASM_REWRITE_TAC[] THEN
      ENSURES_INIT_TAC "s0" THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_FUEL_TICK_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_FUEL_TICK_EXEC (3--4) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY SAFE_MONOTONE_MAYCHANGE_TAC;
      ASM_REWRITE_TAC[] THEN
      ENSURES_INIT_TAC "s0" THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_FUEL_TICK_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_FUEL_TICK_EXEC (3--5) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_FUEL_TICK_EXEC (6--7) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY SAFE_MONOTONE_MAYCHANGE_TAC
    ]
  ]);;

(* ========================================================================= *)
(* Slice 4: .Leq_uf_find [0x00dd .. 0x0108) (43 bytes)                       *)
(* ========================================================================= *)

let tcalc_x86_eq_uf_find_mc =
  assert_elf_slice "tcalc_x86_eq_uf_find_mc" tcalc_x86_core_object 0x00dd
[
  0x89; 0xd0;                               (* 0x00dd (+0x000): mov    %edx,%eax *)
  0x48; 0x85; 0xff;                         (* 0x00df (+0x002): test   %rdi,%rdi *)
  0x74; 0x23;                               (* 0x00e2 (+0x005): je     0x107 (+0x02a) *)
  0x48; 0x39; 0xf0;                         (* 0x00e4 (+0x007): cmp    %rsi,%rax *)
  0x73; 0x1e;                               (* 0x00e7 (+0x00a): jae    0x107 (+0x02a) *)
  0x48; 0x89; 0xf1;                         (* 0x00e9 (+0x00c): mov    %rsi,%rcx *)
  0x48; 0x85; 0xc9;                         (* 0x00ec (+0x00f): test   %rcx,%rcx *)
  0x74; 0x16;                               (* 0x00ef (+0x012): je     0x107 (+0x02a) *)
  0x44; 0x8b; 0x04; 0x87;                   (* 0x00f1 (+0x014): mov    (%rdi,%rax,4),%r8d *)
  0x41; 0x39; 0xc0;                         (* 0x00f5 (+0x018): cmp    %eax,%r8d *)
  0x74; 0x0d;                               (* 0x00f8 (+0x01b): je     0x107 (+0x02a) *)
  0x49; 0x39; 0xf0;                         (* 0x00fa (+0x01d): cmp    %rsi,%r8 *)
  0x73; 0x08;                               (* 0x00fd (+0x020): jae    0x107 (+0x02a) *)
  0x44; 0x89; 0xc0;                         (* 0x00ff (+0x022): mov    %r8d,%eax *)
  0x48; 0xff; 0xc9;                         (* 0x0102 (+0x025): dec    %rcx *)
  0xeb; 0xe5;                               (* 0x0105 (+0x028): jmp    0xec (+0x00f) *)
  0xc3                                      (* 0x0107 (+0x02a): ret *)
];;

let TCALC_X86_EQ_UF_FIND_EXEC = X86_MK_EXEC_RULE tcalc_x86_eq_uf_find_mc;;
let BYTES_LOADED_EQ_UF_FIND =
  prove_eq_slice_loaded 0x00dd tcalc_x86_eq_uf_find_mc;;

let eq_uf_find_loop_spec = new_recursive_definition num_RECURSION
 `(eq_uf_find_loop_spec 0 (cap:int64) (uf_fn:int32->int32) (cur:int32) : int32 = cur) /\
  (eq_uf_find_loop_spec (SUC rem_n) cap uf_fn cur =
     let p = uf_fn cur in
     if p = cur \/ val cap <= val p then cur
     else eq_uf_find_loop_spec rem_n cap uf_fn p)`;;

let eq_uf_find_spec = new_definition
 `eq_uf_find_spec (uf:int64) (cap:int64) (uf_fn:int32->int32) (x:int32) : int32 =
    if uf = word 0 \/ val cap <= val x then x
    else eq_uf_find_loop_spec (val cap) cap uf_fn x`;;

let eq_uf_mem = new_definition
 `eq_uf_mem (uf:int64) (cap:int64) (uf_fn:int32->int32) s <=>
    (!i:int32. val i < val cap ==>
       read (memory :> bytes32 (word_add uf (word (4 * val i)))) s = uf_fn i)`;;
let () = ro_mem_defs := eq_uf_mem :: !ro_mem_defs;;

(* Pure mathematical invariants of union-find root chasing *)
let EQ_UF_FIND_LOOP_IN_BOUNDS = prove
 (`!rem_n cap uf_fn cur.
     val cur < val cap ==> val (eq_uf_find_loop_spec rem_n cap uf_fn cur) < val cap`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_uf_find_loop_spec; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let EQ_UF_FIND_IN_BOUNDS = prove
 (`!uf cap uf_fn x.
     val x < val cap ==> val (eq_uf_find_spec uf cap uf_fn x) < val cap`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eq_uf_find_spec] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[EQ_UF_FIND_LOOP_IN_BOUNDS]);;

(* When every parent pointer strictly decreases or is a fixed point (uf_fn i <= i),
   root-chasing reaches a genuine fixed point in at most val cur <= val cap steps. *)
let EQ_UF_FIND_LOOP_DECR_FIX = prove
 (`!rem_n cap uf_fn cur.
     val cur < val cap /\ val cur <= rem_n /\
     (!i:int32. val i < val cap ==> val (uf_fn i) <= val i)
     ==> let r = eq_uf_find_loop_spec rem_n cap uf_fn cur in
         val r < val cap /\ uf_fn r = r`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_uf_find_loop_spec; LET_DEF; LET_END_DEF] THENL [
    STRIP_TAC THEN
    SUBGOAL_THEN `val (cur:int32) = 0` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `val ((uf_fn:int32->int32) cur) <= val cur` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM VAL_EQ] THEN ASM_ARITH_TAC;
    STRIP_TAC THEN COND_CASES_TAC THENL [
      SUBGOAL_THEN `val ((uf_fn:int32->int32) cur) <= val cur` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(val (cap:int64) <= val ((uf_fn:int32->int32) cur))` ASSUME_TAC THENL
      [ASM_ARITH_TAC; ASM_MESON_TAC[]];
      FIRST_X_ASSUM (MP_TAC o SPECL [`cap:int64`; `uf_fn:int32->int32`; `(uf_fn:int32->int32) cur`]) THEN
      ANTS_TAC THENL [
        SUBGOAL_THEN `val ((uf_fn:int32->int32) cur) <= val cur /\ ~(val (uf_fn cur) = val cur)` STRIP_ASSUME_TAC THENL
        [CONJ_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[VAL_EQ] THEN ASM_MESON_TAC[]];
         ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
        REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC
      ]
    ]
  ]);;

let EQ_UF_FIND_LOOP_FIXED = prove
 (`!rem_n cap uf_fn r. uf_fn r = r ==> eq_uf_find_loop_spec rem_n cap uf_fn r = r`,
  INDUCT_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[eq_uf_find_loop_spec; LET_DEF; LET_END_DEF]);;

let EQ_UF_FIND_IDEMPOTENT = prove
 (`!uf cap uf_fn x.
     (!i:int32. val i < val cap ==> val (uf_fn i) <= val i)
     ==> eq_uf_find_spec uf cap uf_fn (eq_uf_find_spec uf cap uf_fn x) =
         eq_uf_find_spec uf cap uf_fn x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eq_uf_find_spec] THEN
  ASM_CASES_TAC `uf:int64 = word 0 \/ val (cap:int64) <= val (x:int32)` THENL [
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    MP_TAC (SPECL [`val (cap:int64)`; `cap:int64`; `uf_fn:int32->int32`; `x:int32`] EQ_UF_FIND_LOOP_DECR_FIX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC] THEN
    COND_CASES_TAC THENL
    [REFL_TAC;
     MATCH_MP_TAC EQ_UF_FIND_LOOP_FIXED THEN ASM_REWRITE_TAC[]]
  ]);;

let TCALC_X86_EQ_UF_FIND_LOOP = prove
 (`!(rem_n:num) (pc:num) (uf:int64) (cap:int64) (uf_fn:int32->int32)
   (cur:int32) (stackpointer:int64) (returnaddress:int64).
     rem_n <= val cap /\ val cur < val cap /\ 4 * val cap <= 2 EXP 64
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x00dd)) tcalc_x86_eq_uf_find_mc /\
                read RIP s = word (pc + 0x00ec) /\
                read RDI s = uf /\ read RSI s = cap /\
                read RAX s = word_zx cur /\
                read RCX s = word rem_n /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                eq_uf_mem uf cap uf_fn s)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = word_zx (eq_uf_find_loop_spec rem_n cap uf_fn cur))
           (MAYCHANGE [RIP; RSP; RAX; RCX; R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_uf_find_loop_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THENL [
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_uf = pc + 0x00dd` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_uf + 0x00f)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_uf" THEN REWRITE_TAC[ARITH_RULE `(pc + 221) + 15 = pc + 236`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_FIND_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_FIND_EXEC [3] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    SUBGOAL_THEN `~(word (SUC rem_n):int64 = word 0) /\ word_sub (word (SUC rem_n):int64) (word 1) = word rem_n`
      STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL [
       REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD; DIMINDEX_64] THEN
       SUBGOAL_THEN `SUC rem_n MOD 2 EXP 64 = SUC rem_n` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `cap:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
        ARITH_TAC];
       REWRITE_TAC[ADD1; WORD_ADD] THEN CONV_TAC WORD_RULE
     ]; ALL_TAC] THEN
    ABBREV_TAC `p:int32 = uf_fn (cur:int32)` THEN
    ASM_CASES_TAC `p:int32 = cur` THENL [
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (fun th ->
        if can (find_term ((=) `eq_uf_mem`)) (concl th) then
          let th_uf = MP (SPEC `cur:int32` (REWRITE_RULE[eq_uf_mem] th)) (ASSUME `val (cur:int32) < val (cap:int64)`) in
          ASSUME_TAC th_uf THEN ASSUME_TAC (REWRITE_RULE[GSYM WORD_4_MUL_ZX32] th_uf)
        else fail()) THEN
      ABBREV_TAC `pc_uf = pc + 0x00dd` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_uf + 0x00f)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_uf" THEN REWRITE_TAC[ARITH_RULE `(pc + 221) + 15 = pc + 236`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_FIND_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_FIND_EXEC (3--5) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ;
                      ASSUME `(uf_fn:int32->int32) cur = p`] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_FIND_EXEC [6] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
      ASM_CASES_TAC `val (cap:int64) <= val (p:int32)` THENL [
        ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `eq_uf_mem`)) (concl th) then
            let th_uf = MP (SPEC `cur:int32` (REWRITE_RULE[eq_uf_mem] th)) (ASSUME `val (cur:int32) < val (cap:int64)`) in
            ASSUME_TAC th_uf THEN ASSUME_TAC (REWRITE_RULE[GSYM WORD_4_MUL_ZX32] th_uf)
          else fail()) THEN
        ABBREV_TAC `pc_uf = pc + 0x00dd` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_uf + 0x00f)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_uf" THEN REWRITE_TAC[ARITH_RULE `(pc + 221) + 15 = pc + 236`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_FIND_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_FIND_EXEC (3--5) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ;
                        ASSUME `(uf_fn:int32->int32) cur = p`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_FIND_EXEC (6--7) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_FIND_EXEC [8] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
        (* Step to parent p, dec rcx, loop back to pc + 0x00ec -> IH *)
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `val (p:int32) < val (cap:int64)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x00ec`
         `\s. bytes_loaded s (word (pc + 0x00dd)) tcalc_x86_eq_uf_find_mc /\
              read RDI s = uf /\ read RSI s = cap /\
              read RAX s = word_zx p /\ read RCX s = word rem_n /\
              read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              eq_uf_mem uf cap uf_fn s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `eq_uf_mem`)) (concl th) then
              let th_uf = MP (SPEC `cur:int32` (REWRITE_RULE[eq_uf_mem] th)) (ASSUME `val (cur:int32) < val (cap:int64)`) in
              ASSUME_TAC th_uf THEN ASSUME_TAC (REWRITE_RULE[GSYM WORD_4_MUL_ZX32] th_uf)
            else fail()) THEN
          ABBREV_TAC `pc_uf = pc + 0x00dd` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_uf + 0x00f)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_uf" THEN REWRITE_TAC[ARITH_RULE `(pc + 221) + 15 = pc + 236`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_FIND_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_FIND_EXEC (3--5) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ;
                          ASSUME `(uf_fn:int32->int32) cur = p`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_FIND_EXEC (6--7) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_FIND_EXEC (8--10) THEN
          ENSURES_FINAL_STATE_TAC THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; ASSUME `(uf_fn:int32->int32) cur = p`] THEN
          SUBGOAL_THEN `read memory s10 = read memory s0`
            (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_uf_mem; READ_COMPONENT_COMPOSE] THEN
                       PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_uf_mem]) THENL
          [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
          REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_uf" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
          FIRST_X_ASSUM (MP_TAC o SPECL [`pc:num`; `uf:int64`; `cap:int64`; `uf_fn:int32->int32`;
                                         `p:int32`; `stackpointer:int64`; `returnaddress:int64`]) THEN
          ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[SOME_FLAGS] THEN IH_ENSURES_TAC]
        ]
      ]
    ]
  ]);;

let TCALC_X86_EQ_UF_FIND_CORRECT = prove
 (`!(pc:num) (uf:int64) (cap:int64) (uf_fn:int32->int32)
   (x:int32) (stackpointer:int64) (returnaddress:int64).
     4 * val cap <= 2 EXP 64
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x00dd)) tcalc_x86_eq_uf_find_mc /\
                read RIP s = word (pc + 0x00dd) /\
                read RDI s = uf /\ read RSI s = cap /\ read EDX s = x /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                eq_uf_mem uf cap uf_fn s)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = word_zx (eq_uf_find_spec uf cap uf_fn x))
           (MAYCHANGE [RIP; RSP; RAX; RCX; R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[eq_uf_find_spec; SOME_FLAGS] THEN DISCH_TAC THEN
  ASM_CASES_TAC `uf:int64 = word 0` THENL [
    ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_uf = pc + 0x00dd` THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_FIND_EXEC (1--3) THEN
    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_FIND_EXEC [4] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32];
    ASM_CASES_TAC `val (cap:int64) <= val (x:int32)` THENL [
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
      ABBREV_TAC `pc_uf = pc + 0x00dd` THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_FIND_EXEC (1--3) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_FIND_EXEC (4--5) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_FIND_EXEC [6] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32];
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `val (x:int32) < val (cap:int64)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x00ec`
       `\s. bytes_loaded s (word (pc + 0x00dd)) tcalc_x86_eq_uf_find_mc /\
            read RDI s = uf /\ read RSI s = cap /\
            read RAX s = word_zx x /\ read RCX s = word (val cap) /\
            read RSP s = stackpointer /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            eq_uf_mem uf cap uf_fn s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        ABBREV_TAC `pc_uf = pc + 0x00dd` THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_FIND_EXEC (1--3) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_FIND_EXEC (4--5) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_FIND_EXEC [6] THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[WORD_VAL; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
        SUBGOAL_THEN `read memory s6 = read memory s0`
          (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_uf_mem; READ_COMPONENT_COMPOSE] THEN
                     PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_uf_mem]) THENL
        [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
        REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_uf" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
        MP_TAC (SPECL [`val (cap:int64)`; `pc:num`; `uf:int64`; `cap:int64`; `uf_fn:int32->int32`;
                       `x:int32`; `stackpointer:int64`; `returnaddress:int64`] TCALC_X86_EQ_UF_FIND_LOOP) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; REWRITE_TAC[SOME_FLAGS] THEN IH_ENSURES_TAC]
      ]
    ]
  ]);;

(* ========================================================================= *)
(* Slice 5: .Leq_uf_union [0x0108 .. 0x0187) (127 bytes)                     *)
(* ========================================================================= *)

let tcalc_x86_eq_uf_union_mc =
  assert_elf_slice "tcalc_x86_eq_uf_union_mc" tcalc_x86_core_object 0x0108
[
  0x53;                                     (* 0x0108 (+0x000): push   %rbx *)
  0x55;                                     (* 0x0109 (+0x001): push   %rbp *)
  0x41; 0x54;                               (* 0x010a (+0x002): push   %r12 *)
  0x41; 0x55;                               (* 0x010c (+0x004): push   %r13 *)
  0x48; 0x83; 0xec; 0x08;                   (* 0x010e (+0x006): sub    $0x8,%rsp *)
  0x48; 0x89; 0xfb;                         (* 0x0112 (+0x00a): mov    %rdi,%rbx *)
  0x48; 0x89; 0xf5;                         (* 0x0115 (+0x00d): mov    %rsi,%rbp *)
  0x41; 0x89; 0xcc;                         (* 0x0118 (+0x010): mov    %ecx,%r12d *)
  0x4d; 0x89; 0xc5;                         (* 0x011b (+0x013): mov    %r8,%r13 *)
  0xe8; 0xba; 0xff; 0xff; 0xff;             (* 0x011e (+0x016): call   0x00dd (.Leq_uf_find) *)
  0x41; 0x89; 0xc1;                         (* 0x0123 (+0x01b): mov    %eax,%r9d *)
  0x48; 0x89; 0xdf;                         (* 0x0126 (+0x01e): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x0129 (+0x021): mov    %rbp,%rsi *)
  0x44; 0x89; 0xe2;                         (* 0x012c (+0x024): mov    %r12d,%edx *)
  0xe8; 0xa9; 0xff; 0xff; 0xff;             (* 0x012f (+0x027): call   0x00dd (.Leq_uf_find) *)
  0x41; 0x39; 0xc1;                         (* 0x0134 (+0x02c): cmp    %eax,%r9d *)
  0x74; 0x41;                               (* 0x0137 (+0x02f): je     0x17a (+0x072) *)
  0x72; 0x1d;                               (* 0x0139 (+0x031): jb     0x158 (+0x050) *)
  0x42; 0x89; 0x04; 0x8b;                   (* 0x013b (+0x033): mov    %eax,(%rbx,%r9,4) *)
  0x4d; 0x85; 0xed;                         (* 0x013f (+0x037): test   %r13,%r13 *)
  0x74; 0x2f;                               (* 0x0142 (+0x03a): je     0x173 (+0x06b) *)
  0x41; 0xc7; 0x44; 0x85; 0x00; 0x01; 0x00; 0x00; 0x00; (* 0x0144: movl $0x1,0x0(%r13,%rax,4) *)
  0x43; 0xc7; 0x44; 0x8d; 0x00; 0x01; 0x00; 0x00; 0x00; (* 0x014d: movl $0x1,0x0(%r13,%r9,4) *)
  0xeb; 0x1b;                               (* 0x0156 (+0x04e): jmp    0x173 (+0x06b) *)
  0x44; 0x89; 0x0c; 0x83;                   (* 0x0158 (+0x050): mov    %r9d,(%rbx,%rax,4) *)
  0x4d; 0x85; 0xed;                         (* 0x015c (+0x054): test   %r13,%r13 *)
  0x74; 0x12;                               (* 0x015f (+0x057): je     0x173 (+0x06b) *)
  0x43; 0xc7; 0x44; 0x8d; 0x00; 0x01; 0x00; 0x00; 0x00; (* 0x0161: movl $0x1,0x0(%r13,%r9,4) *)
  0x41; 0xc7; 0x44; 0x85; 0x00; 0x01; 0x00; 0x00; 0x00; (* 0x016a: movl $0x1,0x0(%r13,%rax,4) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;             (* 0x0173 (+0x06b): mov    $0x1,%eax *)
  0xeb; 0x02;                               (* 0x0178 (+0x070): jmp    0x17c (+0x074) *)
  0x31; 0xc0;                               (* 0x017a (+0x072): xor    %eax,%eax *)
  0x48; 0x83; 0xc4; 0x08;                   (* 0x017c (+0x074): add    $0x8,%rsp *)
  0x41; 0x5d;                               (* 0x0180 (+0x078): pop    %r13 *)
  0x41; 0x5c;                               (* 0x0182 (+0x07a): pop    %r12 *)
  0x5d;                                     (* 0x0184 (+0x07c): pop    %rbp *)
  0x5b;                                     (* 0x0185 (+0x07d): pop    %rbx *)
  0xc3                                      (* 0x0186 (+0x07e): ret *)
];;

let TCALC_X86_EQ_UF_UNION_EXEC = X86_MK_EXEC_RULE tcalc_x86_eq_uf_union_mc;;
let BYTES_LOADED_EQ_UF_UNION =
  prove_eq_slice_loaded 0x0108 tcalc_x86_eq_uf_union_mc;;

let eq_touched_mem = new_definition
 `eq_touched_mem (touched:int64) (cap:int64) (tch_fn:int32->int32) s <=>
    (~(touched = word 0) ==>
       !i:int32. val i < val cap ==>
         read (memory :> bytes32 (word_add touched (word (4 * val i)))) s = tch_fn i)`;;
let () = ro_mem_defs := eq_touched_mem :: !ro_mem_defs;;

let eq_uf_union_spec = new_definition
 `eq_uf_union_spec (uf:int64) (cap:int64) (uf_fn:int32->int32) (tch_fn:int32->int32)
                   (x:int32) (y:int32) =
    let rx = eq_uf_find_spec uf cap uf_fn x in
    let ry = eq_uf_find_spec uf cap uf_fn y in
    if rx = ry then
      (word 0:int64, uf_fn, tch_fn)
    else if val rx < val ry then
      (word 1:int64,
       (\i:int32. if i = ry then rx else uf_fn i),
       (\i:int32. if i = rx \/ i = ry then word 1 else tch_fn i))
    else
      (word 1:int64,
       (\i:int32. if i = rx then ry else uf_fn i),
       (\i:int32. if i = rx \/ i = ry then word 1 else tch_fn i))`;;

(* Canonical smaller-ID union preserves the decreasing forest invariant uf[i] <= i! *)
let EQ_UF_UNION_PRESERVES_DECR = prove
 (`!uf cap uf_fn tch_fn x y.
     (!i:int32. val i < val cap ==> val (uf_fn i) <= val i)
     ==> let uf' = FST (SND (eq_uf_union_spec uf cap uf_fn tch_fn x y)) in
         (!i:int32. val i < val cap ==> val (uf' i) <= val i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[eq_uf_union_spec; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  REPEAT (COND_CASES_TAC THEN REWRITE_TAC[FST; SND]) THEN
  X_GEN_TAC `i:int32` THEN DISCH_TAC THEN BETA_TAC THEN
  TRY (COND_CASES_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ASM_SIMP_TAC[]]) THEN
  ASM_SIMP_TAC[]);;

let TCALC_X86_EQ_UF_UNION_CORRECT_RAW = prove
 (`!(pc:num) (uf:int64) (cap:int64) (touched:int64)
   (uf_fn:int32->int32) (tch_fn:int32->int32) (x:int32) (y:int32)
   (stackpointer:int64) (returnaddress:int64)
   (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64).
     ~(uf = word 0) /\ val x < val cap /\ val y < val cap /\ 4 * val cap <= 2 EXP 64 /\
     nonoverlapping (word pc, 5475) (word_sub stackpointer (word 48), 56) /\
     nonoverlapping (word pc, 5475) (uf, 4 * val cap) /\
     nonoverlapping (uf, 4 * val cap) (word_sub stackpointer (word 48), 56) /\
     (~(touched = word 0) ==>
        nonoverlapping (word pc, 5475) (touched, 4 * val cap) /\
        nonoverlapping (touched, 4 * val cap) (word_sub stackpointer (word 48), 56) /\
        nonoverlapping (uf, 4 * val cap) (touched, 4 * val cap))
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x0108) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = uf /\ read RSI s = cap /\ read EDX s = x /\
                read ECX s = y /\ read R8 s = touched /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                eq_uf_mem uf cap uf_fn s /\
                eq_touched_mem touched cap tch_fn s)
           (\s. let res = eq_uf_union_spec uf cap uf_fn tch_fn x y in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                eq_uf_mem uf cap (FST (SND res)) s /\
                eq_touched_mem touched cap (SND (SND res)) s)
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; RBX; RBP; R12; R13] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 48), 48)] ,,
            MAYCHANGE [memory :> bytes (uf, 4 * val cap)] ,,
            MAYCHANGE [memory :> bytes (touched, if touched = word 0 then 0 else 4 * val cap)] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[eq_uf_union_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  ABBREV_TAC `rx:int32 = eq_uf_find_spec uf cap uf_fn x` THEN
  ABBREV_TAC `ry:int32 = eq_uf_find_spec uf cap uf_fn y` THEN
  SUBGOAL_THEN `val (rx:int32) < val (cap:int64) /\ val (ry:int32) < val cap /\
                val (word_zx rx:int64) < val cap /\ val (word_zx ry:int64) < val cap` STRIP_ASSUME_TAC THENL
  [REWRITE_TAC[VAL_WORD_ZX_32_64] THEN MAP_EVERY EXPAND_TAC ["rx"; "ry"] THEN ASM_SIMP_TAC[EQ_UF_FIND_IN_BOUNDS]; ALL_TAC] THEN
  (* Sequence: prologue + uf_find(x) -> pc + 0x0123 -> uf_find(y) -> pc + 0x0134 -> merge & epilogue *)
  ENSURES_SEQUENCE_TAC `pc + 0x0134`
   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
        read RSP s = word_sub stackpointer (word 40) /\
        read RBX s = uf /\ read RBP s = cap /\ read R13 s = touched /\
        read R9 s = word_zx rx /\ read RAX s = word_zx ry /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        eq_uf_mem uf cap uf_fn s /\
        eq_touched_mem touched cap tch_fn s` THEN
  CONJ_TAC THENL [
    ENSURES_SEQUENCE_TAC `pc + 0x0123`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 40) /\
          read RBX s = uf /\ read RBP s = cap /\ read R12 s = word_zx y /\ read R13 s = touched /\
          read RAX s = word_zx rx /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          eq_uf_mem uf cap uf_fn s /\
          eq_touched_mem touched cap tch_fn s` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc + 0x00dd`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 48) /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x0123) /\
            read RDI s = uf /\ read RSI s = cap /\ read EDX s = x /\
            read RBX s = uf /\ read RBP s = cap /\ read R12 s = word_zx y /\ read R13 s = touched /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            eq_uf_mem uf cap uf_fn s /\
            eq_touched_mem touched cap tch_fn s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UF_UNION) THEN
        ABBREV_TAC `pc_uu = pc + 0x0108` THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_UNION_EXEC (1--10) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
        TRY_CONJS_TAC [
          PRESERVE_EQ_BYTES_TAC;
          EXPAND_TAC "pc_uu" THEN WORD_PC_TAC;
          EXPAND_TAC "pc_uu" THEN REWRITE_TAC[ARITH_RULE `(pc + 264) + 27 = pc + 291`];
          PRESERVE_REG32_TAC EDX;
          ALL_TAC
        ] THEN
        REPEAT CONJ_TAC THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_uf_mem; eq_touched_mem] THEN REPEAT STRIP_TAC THEN
             RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `48`;
        MP_TAC (SPECL [`pc:num`; `uf:int64`; `cap:int64`; `uf_fn:int32->int32`; `x:int32`;
                       `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x0123):int64`]
                      TCALC_X86_EQ_UF_FIND_CORRECT) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC BYTES_LOADED_EQ_UF_FIND THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `read memory s1 = read memory s0`
            (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_uf_mem; eq_touched_mem; READ_COMPONENT_COMPOSE] THEN
                       PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded] THEN
                       PURE_REWRITE_TAC[GSYM eq_touched_mem] THEN PURE_REWRITE_TAC[GSYM eq_uf_mem]) THENL
          [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
           ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]]
        ]
      ];
      ENSURES_SEQUENCE_TAC `pc + 0x00dd`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 48) /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x0134) /\
            read RDI s = uf /\ read RSI s = cap /\ read EDX s = y /\
            read RBX s = uf /\ read RBP s = cap /\ read R13 s = touched /\
            read R9 s = word_zx rx /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            eq_uf_mem uf cap uf_fn s /\
            eq_touched_mem touched cap tch_fn s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UF_UNION) THEN
        ABBREV_TAC `pc_uu = pc + 0x0108` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_uu + 0x01b)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_uu" THEN REWRITE_TAC[ARITH_RULE `(pc + 264) + 27 = pc + 291`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_UNION_EXEC (1--5) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
        TRY_CONJS_TAC [
          PRESERVE_EQ_BYTES_TAC;
          EXPAND_TAC "pc_uu" THEN WORD_PC_TAC;
          EXPAND_TAC "pc_uu" THEN REWRITE_TAC[ARITH_RULE `(pc + 264) + 44 = pc + 308`];
          PRESERVE_REG32_TAC EDX;
          ALL_TAC
        ] THEN
        REPEAT CONJ_TAC THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_uf_mem; eq_touched_mem] THEN REPEAT STRIP_TAC THEN
             RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `48`;
        MP_TAC (SPECL [`pc:num`; `uf:int64`; `cap:int64`; `uf_fn:int32->int32`; `y:int32`;
                       `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x0134):int64`]
                      TCALC_X86_EQ_UF_FIND_CORRECT) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC BYTES_LOADED_EQ_UF_FIND THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `read memory s1 = read memory s0`
            (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_uf_mem; eq_touched_mem; READ_COMPONENT_COMPOSE] THEN
                       PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded] THEN
                       PURE_REWRITE_TAC[GSYM eq_touched_mem] THEN PURE_REWRITE_TAC[GSYM eq_uf_mem]) THENL
          [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
           ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]]
        ]
      ]
    ];
    (* Merge roots at pc + 0x0134 and return *)
    ASM_CASES_TAC `rx:int32 = ry` THENL [
      ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UF_UNION) THEN
      ABBREV_TAC `pc_uu = pc + 0x0108` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_uu + 0x02c)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_uu" THEN REWRITE_TAC[ARITH_RULE `(pc + 264) + 44 = pc + 308`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_UNION_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_UNION_EXEC (3--9) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `read memory s9 = read memory s0`
        (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[eq_uf_mem; eq_touched_mem; READ_COMPONENT_COMPOSE] THEN
                   PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
                   PURE_REWRITE_TAC[GSYM eq_touched_mem] THEN PURE_REWRITE_TAC[GSYM eq_uf_mem]) THENL
      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN SAFE_MONOTONE_MAYCHANGE_TAC];
      ASM_CASES_TAC `val (rx:int32) < val (ry:int32)` THENL [
        (* rx < ry: uf[ry] = rx *)
        ASM_REWRITE_TAC[FST; SND] THEN
        ASM_CASES_TAC `touched:int64 = word 0` THENL [
          ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UF_UNION) THEN
          ABBREV_TAC `pc_uu = pc + 0x0108` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_uu + 0x02c)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_uu" THEN REWRITE_TAC[ARITH_RULE `(pc + 264) + 44 = pc + 308`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_UNION_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_UNION_EXEC [3] THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP32_CF_EQ; ARITH_RULE `a < b ==> ~(b <= a)`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_UNION_EXEC (4--6) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_UNION_EXEC (7--14) THEN
          ENSURES_FINAL_STATE_TAC THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_4_MUL_ZX32; WORD_ADD_0]) THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_4_MUL_ZX32; eq_touched_mem] THEN
          REPEAT CONJ_TAC THEN
          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_uf_mem] THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN BETA_TAC THEN
               ASM_CASES_TAC `i:int32 = ry` THENL [
                 ASM_REWRITE_TAC[];
                 SUBGOAL_THEN `nonoverlapping (word_add uf (word (4 * val (i:int32))), 4) (word_add uf (word (4 * val (ry:int32))), 4)` ASSUME_TAC THENL
                 [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (cap:int64)` THEN ASM_REWRITE_TAC[VAL_EQ]; ALL_TAC] THEN
                 ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                 FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_uf_mem] o
                   check (fun th -> can (find_term ((=) `eq_uf_mem`)) (concl th))) THEN ASM_SIMP_TAC[]
               ] THEN NO_TAC) THEN
          SAFE_MONOTONE_MAYCHANGE_TAC;
          ASM_REWRITE_TAC[] THEN
          FIRST_ASSUM (fun th -> if is_imp (concl th) && lhand (concl th) = `~(touched:int64 = word 0)` then STRIP_ASSUME_TAC (MP th (ASSUME `~(touched:int64 = word 0)`)) else fail()) THEN
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UF_UNION) THEN
          ABBREV_TAC `pc_uu = pc + 0x0108` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_uu + 0x02c)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_uu" THEN REWRITE_TAC[ARITH_RULE `(pc + 264) + 44 = pc + 308`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_UNION_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_UNION_EXEC [3] THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP32_CF_EQ; ARITH_RULE `a < b ==> ~(b <= a)`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_UNION_EXEC (4--6) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
          SUBGOAL_THEN
            `nonoverlapping (word_add (word_add touched (word (4 * val (word_zx (rx:int32):int64)))) (word 0), 4)
                            (word_add (word_add touched (word (4 * val (word_zx (ry:int32):int64)))) (word 0), 4) /\
             nonoverlapping (word_add touched (word (4 * val (word_zx (rx:int32):int64))), 4)
                            (word_add touched (word (4 * val (word_zx (ry:int32):int64))), 4)`
            STRIP_ASSUME_TAC THENL
          [REWRITE_TAC[WORD_ADD_0; WORD_4_MUL_ZX32] THEN
           MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (cap:int64)` THEN ASM_REWRITE_TAC[VAL_EQ]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_UNION_EXEC (7--16) THEN
          ENSURES_FINAL_STATE_TAC THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_4_MUL_ZX32; WORD_ADD_0]) THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_4_MUL_ZX32; WORD_ADD_0] THEN
          REPEAT CONJ_TAC THEN
          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_uf_mem] THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN BETA_TAC THEN
               ASM_CASES_TAC `i:int32 = ry` THENL [
                 ASM_REWRITE_TAC[];
                 SUBGOAL_THEN `nonoverlapping (word_add uf (word (4 * val (i:int32))), 4) (word_add uf (word (4 * val (ry:int32))), 4)` ASSUME_TAC THENL
                 [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (cap:int64)` THEN ASM_REWRITE_TAC[VAL_EQ]; ALL_TAC] THEN
                 ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                 FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_uf_mem] o
                   check (fun th -> can (find_term ((=) `eq_uf_mem`)) (concl th))) THEN ASM_SIMP_TAC[]
               ] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_touched_mem] THEN DISCH_TAC THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN BETA_TAC THEN
               ASM_CASES_TAC `i:int32 = ry` THENL [
                 ASM_REWRITE_TAC[];
                 ASM_CASES_TAC `i:int32 = rx` THENL [
                   ASM_REWRITE_TAC[];
                   SUBGOAL_THEN `nonoverlapping (word_add touched (word (4 * val (i:int32))), 4) (word_add touched (word (4 * val (rx:int32))), 4) /\
                                 nonoverlapping (word_add touched (word (4 * val (i:int32))), 4) (word_add touched (word (4 * val (ry:int32))), 4)` STRIP_ASSUME_TAC THENL
                   [CONJ_TAC THEN MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (cap:int64)` THEN ASM_REWRITE_TAC[VAL_EQ]; ALL_TAC] THEN
                   ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                   FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_touched_mem] o
                     check (fun th -> can (find_term ((=) `eq_touched_mem`)) (concl th))) THEN ASM_SIMP_TAC[]
                 ]
               ] THEN NO_TAC) THEN
          SAFE_MONOTONE_MAYCHANGE_TAC
        ];
        (* ry < rx: uf[rx] = ry *)
        ASM_REWRITE_TAC[FST; SND] THEN
        SUBGOAL_THEN `val (ry:int32) < val (rx:int32) /\ val ry <= val rx` STRIP_ASSUME_TAC THENL
        [CONJ_TAC THENL [MP_TAC (ASSUME `~(rx:int32 = ry)`) THEN REWRITE_TAC[GSYM VAL_EQ] THEN ASM_ARITH_TAC;
                         ASM_ARITH_TAC]; ALL_TAC] THEN
        ASM_CASES_TAC `touched:int64 = word 0` THENL [
          ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UF_UNION) THEN
          ABBREV_TAC `pc_uu = pc + 0x0108` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_uu + 0x02c)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_uu" THEN REWRITE_TAC[ARITH_RULE `(pc + 264) + 44 = pc + 308`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_UNION_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_UNION_EXEC [3] THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP32_CF_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_UNION_EXEC (4--6) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_UNION_EXEC (7--14) THEN
          ENSURES_FINAL_STATE_TAC THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_4_MUL_ZX32; WORD_ADD_0]) THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_4_MUL_ZX32; eq_touched_mem] THEN
          REPEAT CONJ_TAC THEN
          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_uf_mem] THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN BETA_TAC THEN
               ASM_CASES_TAC `i:int32 = rx` THENL [
                 ASM_REWRITE_TAC[];
                 SUBGOAL_THEN `nonoverlapping (word_add uf (word (4 * val (i:int32))), 4) (word_add uf (word (4 * val (rx:int32))), 4)` ASSUME_TAC THENL
                 [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (cap:int64)` THEN ASM_REWRITE_TAC[VAL_EQ]; ALL_TAC] THEN
                 ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                 FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_uf_mem] o
                   check (fun th -> can (find_term ((=) `eq_uf_mem`)) (concl th))) THEN ASM_SIMP_TAC[]
               ] THEN NO_TAC) THEN
          SAFE_MONOTONE_MAYCHANGE_TAC;
          ASM_REWRITE_TAC[] THEN
          FIRST_ASSUM (fun th -> if is_imp (concl th) && lhand (concl th) = `~(touched:int64 = word 0)` then STRIP_ASSUME_TAC (MP th (ASSUME `~(touched:int64 = word 0)`)) else fail()) THEN
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UF_UNION) THEN
          ABBREV_TAC `pc_uu = pc + 0x0108` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_uu + 0x02c)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_uu" THEN REWRITE_TAC[ARITH_RULE `(pc + 264) + 44 = pc + 308`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_UNION_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_UNION_EXEC [3] THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP32_CF_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_UNION_EXEC (4--6) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
          SUBGOAL_THEN
            `nonoverlapping (word_add (word_add touched (word (4 * val (word_zx (ry:int32):int64)))) (word 0), 4)
                            (word_add (word_add touched (word (4 * val (word_zx (rx:int32):int64)))) (word 0), 4) /\
             nonoverlapping (word_add touched (word (4 * val (word_zx (ry:int32):int64))), 4)
                            (word_add touched (word (4 * val (word_zx (rx:int32):int64))), 4)`
            STRIP_ASSUME_TAC THENL
          [REWRITE_TAC[WORD_ADD_0; WORD_4_MUL_ZX32] THEN
           MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (cap:int64)` THEN ASM_REWRITE_TAC[VAL_EQ] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UF_UNION_EXEC (7--17) THEN
          ENSURES_FINAL_STATE_TAC THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_4_MUL_ZX32; WORD_ADD_0]) THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_4_MUL_ZX32; WORD_ADD_0] THEN
          REPEAT CONJ_TAC THEN
          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_uf_mem] THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN BETA_TAC THEN
               ASM_CASES_TAC `i:int32 = rx` THENL [
                 ASM_REWRITE_TAC[];
                 SUBGOAL_THEN `nonoverlapping (word_add uf (word (4 * val (i:int32))), 4) (word_add uf (word (4 * val (rx:int32))), 4)` ASSUME_TAC THENL
                 [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (cap:int64)` THEN ASM_REWRITE_TAC[VAL_EQ]; ALL_TAC] THEN
                 ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                 FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_uf_mem] o
                   check (fun th -> can (find_term ((=) `eq_uf_mem`)) (concl th))) THEN ASM_SIMP_TAC[]
               ] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_touched_mem] THEN DISCH_TAC THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN BETA_TAC THEN
               ASM_CASES_TAC `i:int32 = rx` THENL [
                 ASM_REWRITE_TAC[];
                 ASM_CASES_TAC `i:int32 = ry` THENL [
                   ASM_REWRITE_TAC[];
                   SUBGOAL_THEN `nonoverlapping (word_add touched (word (4 * val (i:int32))), 4) (word_add touched (word (4 * val (rx:int32))), 4) /\
                                 nonoverlapping (word_add touched (word (4 * val (i:int32))), 4) (word_add touched (word (4 * val (ry:int32))), 4)` STRIP_ASSUME_TAC THENL
                   [CONJ_TAC THEN MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (cap:int64)` THEN ASM_REWRITE_TAC[VAL_EQ]; ALL_TAC] THEN
                   ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                   FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_touched_mem] o
                     check (fun th -> can (find_term ((=) `eq_touched_mem`)) (concl th))) THEN ASM_SIMP_TAC[]
                 ]
               ] THEN NO_TAC) THEN
          SAFE_MONOTONE_MAYCHANGE_TAC
        ]
      ]
    ]
  ]);;

let TCALC_X86_EQ_UF_UNION_CORRECT = prove
 (`!(pc:num) (uf:int64) (cap:int64) (touched:int64)
   (uf_fn:int32->int32) (tch_fn:int32->int32) (x:int32) (y:int32)
   (stackpointer:int64) (returnaddress:int64)
   (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64).
     ~(uf = word 0) /\ val x < val cap /\ val y < val cap /\ 4 * val cap <= 2 EXP 64 /\
     nonoverlapping (word pc, 5475) (word_sub stackpointer (word 48), 56) /\
     nonoverlapping (word pc, 5475) (uf, 4 * val cap) /\
     nonoverlapping (uf, 4 * val cap) (word_sub stackpointer (word 48), 56) /\
     (~(touched = word 0) ==>
        nonoverlapping (word pc, 5475) (touched, 4 * val cap) /\
        nonoverlapping (touched, 4 * val cap) (word_sub stackpointer (word 48), 56) /\
        nonoverlapping (uf, 4 * val cap) (touched, 4 * val cap))
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x0108) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = uf /\ read RSI s = cap /\ read EDX s = x /\
                read ECX s = y /\ read R8 s = touched /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                eq_uf_mem uf cap uf_fn s /\
                eq_touched_mem touched cap tch_fn s)
           (\s. let res = eq_uf_union_spec uf cap uf_fn tch_fn x y in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                eq_uf_mem uf cap (FST (SND res)) s /\
                eq_touched_mem touched cap (SND (SND res)) s)
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 48), 48)] ,,
            MAYCHANGE [memory :> bytes (uf, 4 * val cap)] ,,
            MAYCHANGE [memory :> bytes (touched, if touched = word 0 then 0 else 4 * val cap)] ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  MAP_EVERY ENSURES_EXISTING_PRESERVED_TAC [`RBX`; `RBP`; `R12`; `R13`] THEN
  MP_TAC (SPECL [`pc:num`; `uf:int64`; `cap:int64`; `touched:int64`;
                 `uf_fn:int32->int32`; `tch_fn:int32->int32`; `x:int32`; `y:int32`;
                 `stackpointer:int64`; `returnaddress:int64`;
                 `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`]
                TCALC_X86_EQ_UF_UNION_CORRECT_RAW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
  REPEAT CONJ_TAC THENL [
    SIMP_TAC[];
    REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
  ]);;

(* ========================================================================= *)
(* Slice 11: .Leq_bsearch_u64 [0x03e3 .. 0x0418) (53 bytes)                  *)
(* ========================================================================= *)

let tcalc_x86_eq_bsearch_u64_mc =
  assert_elf_slice "tcalc_x86_eq_bsearch_u64_mc" tcalc_x86_core_object 0x03e3
[
  0x31; 0xc9;                               (* 0x03e3 (+0x000): xor    %ecx,%ecx *)
  0x49; 0x89; 0xf0;                         (* 0x03e5 (+0x002): mov    %rsi,%r8 *)
  0x4c; 0x39; 0xc1;                         (* 0x03e8 (+0x005): cmp    %r8,%rcx *)
  0x73; 0x28;                               (* 0x03eb (+0x008): jae    0x415 (+0x032) *)
  0x4c; 0x89; 0xc0;                         (* 0x03ed (+0x00a): mov    %r8,%rax *)
  0x48; 0x29; 0xc8;                         (* 0x03f0 (+0x00d): sub    %rcx,%rax *)
  0x48; 0xd1; 0xe8;                         (* 0x03f3 (+0x010): shr    $1,%rax *)
  0x48; 0x01; 0xc8;                         (* 0x03f6 (+0x013): add    %rcx,%rax *)
  0x4c; 0x8b; 0x0c; 0xc7;                   (* 0x03f9 (+0x016): mov    (%rdi,%rax,8),%r9 *)
  0x49; 0x39; 0xd1;                         (* 0x03fd (+0x01a): cmp    %rdx,%r9 *)
  0x74; 0x0d;                               (* 0x0400 (+0x01d): je     0x40f (+0x02c) *)
  0x72; 0x05;                               (* 0x0402 (+0x01f): jb     0x409 (+0x026) *)
  0x49; 0x89; 0xc0;                         (* 0x0404 (+0x021): mov    %rax,%r8 *)
  0xeb; 0xdf;                               (* 0x0407 (+0x024): jmp    0x3e8 (+0x005) *)
  0x48; 0x8d; 0x48; 0x01;                   (* 0x0409 (+0x026): lea    0x1(%rax),%rcx *)
  0xeb; 0xd9;                               (* 0x040d (+0x02a): jmp    0x3e8 (+0x005) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;             (* 0x040f (+0x02c): mov    $0x1,%eax *)
  0xc3;                                     (* 0x0414 (+0x031): ret *)
  0x31; 0xc0;                               (* 0x0415 (+0x032): xor    %eax,%eax *)
  0xc3                                      (* 0x0417 (+0x034): ret *)
];;

let TCALC_X86_EQ_BSEARCH_U64_EXEC = X86_MK_EXEC_RULE tcalc_x86_eq_bsearch_u64_mc;;
let BYTES_LOADED_EQ_BSEARCH_U64 =
  prove_eq_slice_loaded 0x03e3 tcalc_x86_eq_bsearch_u64_mc;;

let eq_bsearch_aux = new_recursive_definition num_RECURSION
 `(eq_bsearch_aux 0 (arr_fn:num->int64) (key:int64) (lo:num) (hi:num) = F) /\
  (eq_bsearch_aux (SUC k) arr_fn key lo hi =
     if hi <= lo then F
     else
       let mid = lo + (hi - lo) DIV 2 in
       let v = arr_fn mid in
       if v = key then T
       else if val v < val key then eq_bsearch_aux k arr_fn key (mid + 1) hi
       else eq_bsearch_aux k arr_fn key lo mid)`;;

let EQ_BSEARCH_SOUND_COMPLETE = prove
 (`!k arr_fn key lo hi.
     hi - lo <= k /\
     (!i j. lo <= i /\ i < j /\ j < hi ==> val (arr_fn i) < val (arr_fn j))
     ==> (eq_bsearch_aux k arr_fn key lo hi <=> ?i. lo <= i /\ i < hi /\ arr_fn i = key)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_bsearch_aux; LET_DEF; LET_END_DEF] THENL [
    STRIP_TAC THEN
    SUBGOAL_THEN `~(?i. lo <= i /\ i < hi /\ (arr_fn:num->int64) i = key)`
      (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN GEN_TAC THEN SAFE_ARITH_TAC;
    STRIP_TAC THEN ASM_CASES_TAC `hi <= lo` THENL [
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(?i. lo <= i /\ i < hi /\ (arr_fn:num->int64) i = key)`
        (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN GEN_TAC THEN SAFE_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `mid = lo + (hi - lo) DIV 2` THEN
      SUBGOAL_THEN `lo <= mid /\ mid < hi` STRIP_ASSUME_TAC THENL
      [EXPAND_TAC "mid" THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      ASM_CASES_TAC `(arr_fn:num->int64) mid = key` THENL [
        ASM_REWRITE_TAC[] THEN EXISTS_TAC `mid:num` THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `val ((arr_fn:num->int64) mid) < val (key:int64)` THENL [
          ASM_REWRITE_TAC[] THEN
          FIRST_X_ASSUM (MP_TAC o SPECL [`arr_fn:num->int64`; `key:int64`; `mid + 1`; `hi:num`]) THEN
          ANTS_TAC THENL [
            CONJ_TAC THENL [SAFE_ARITH_TAC; REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN SAFE_ARITH_TAC];
            DISCH_THEN SUBST1_TAC THEN EQ_TAC THENL [
              STRIP_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC;
              STRIP_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
              SUBGOAL_THEN `~(i < mid) /\ ~(i = mid)` STRIP_ASSUME_TAC THENL [
                CONJ_TAC THENL [
                  DISCH_TAC THEN
                  SUBGOAL_THEN `val ((arr_fn:num->int64) i) < val (arr_fn mid)` MP_TAC THENL
                  [FIRST_ASSUM MATCH_MP_TAC THEN SAFE_ARITH_TAC; ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
                  DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]
                ];
                SAFE_ARITH_TAC
              ]
            ]
          ];
          ASM_REWRITE_TAC[] THEN
          FIRST_X_ASSUM (MP_TAC o SPECL [`arr_fn:num->int64`; `key:int64`; `lo:num`; `mid:num`]) THEN
          ANTS_TAC THENL [
            CONJ_TAC THENL [SAFE_ARITH_TAC; REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN SAFE_ARITH_TAC];
            DISCH_THEN SUBST1_TAC THEN EQ_TAC THENL [
              STRIP_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC;
              STRIP_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
              SUBGOAL_THEN `~(mid < i) /\ ~(i = mid)` STRIP_ASSUME_TAC THENL [
                CONJ_TAC THENL [
                  DISCH_TAC THEN
                  SUBGOAL_THEN `val ((arr_fn:num->int64) mid) < val (arr_fn i)` MP_TAC THENL
                  [FIRST_ASSUM MATCH_MP_TAC THEN SAFE_ARITH_TAC; ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
                  DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]
                ];
                SAFE_ARITH_TAC
              ]
            ]
          ]
        ]
      ]
    ]
  ]);;

let TCALC_X86_EQ_BSEARCH_LOOP = prove
 (`!k pc arr n arr_fn key lo hi stackpointer returnaddress.
     hi - lo <= k /\ lo <= hi /\ hi <= n /\ 8 * n <= 2 EXP 64
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x03e3)) tcalc_x86_eq_bsearch_u64_mc /\
                read RIP s = word (pc + 0x03e8) /\
                read RDI s = arr /\ read RDX s = key /\
                read RCX s = word lo /\ read R8 s = word hi /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (!i. i < n ==> read (memory :> bytes64 (word_add arr (word (8 * i)))) s = arr_fn i))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = (if eq_bsearch_aux k arr_fn key lo hi then word 1 else word 0))
           (MAYCHANGE [RIP; RSP; RAX; RCX; R8; R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_bsearch_aux; SOME_FLAGS; LET_DEF; LET_END_DEF] THENL [
    STRIP_TAC THEN SUBGOAL_THEN `hi:num = lo` SUBST_ALL_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_bs = pc + 0x03e3` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_bs + 5)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_bs" THEN REWRITE_TAC[ARITH_RULE `(pc + 995) + 5 = pc + 1000`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_BSEARCH_U64_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_BSEARCH_U64_EXEC (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_CASES_TAC `hi <= lo` THENL [
      ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `hi:num = lo` SUBST_ALL_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
      ENSURES_INIT_TAC "s0" THEN
      ABBREV_TAC `pc_bs = pc + 0x03e3` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_bs + 5)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_bs" THEN REWRITE_TAC[ARITH_RULE `(pc + 995) + 5 = pc + 1000`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_BSEARCH_U64_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_BSEARCH_U64_EXEC (3--4) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `mid = lo + (hi - lo) DIV 2` THEN
      SUBGOAL_THEN
        `lo < hi /\ lo <= mid /\ mid < hi /\ mid < n /\
         val (word lo:int64) = lo /\ val (word hi:int64) = hi /\
         word_add (word_ushr (word_sub (word hi:int64) (word lo)) 1) (word lo) = word mid /\
         val (word mid:int64) = mid`
        STRIP_ASSUME_TAC THENL
      [REPEAT CONJ_TAC THEN
       TRY (EXPAND_TAC "mid" THEN SAFE_ARITH_TAC) THEN
       TRY (REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN EXPAND_TAC "mid" THEN SAFE_ARITH_TAC) THEN
       REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; EQ_WORD_USHR1_DIV2; VAL_WORD_SUB; VAL_WORD; DIMINDEX_64] THEN
       SUBGOAL_THEN `lo MOD 2 EXP 64 = lo /\ hi MOD 2 EXP 64 = hi /\
                     mid MOD 2 EXP 64 = mid /\
                     ((hi + 2 EXP 64 - lo) MOD 2 EXP 64) = hi - lo`
         (fun th -> REWRITE_TAC[th] THEN EXPAND_TAC "mid" THEN
                    SUBGOAL_THEN `(hi - lo) DIV 2 + lo = lo + (hi - lo) DIV 2` SUBST1_TAC THENL
                    [ARITH_TAC; MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC]) THEN
       REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT THEN EXPAND_TAC "mid" THEN SAFE_ARITH_TAC) THEN
       SUBGOAL_THEN `hi + 2 EXP 64 - lo = (hi - lo) + 1 * 2 EXP 64` SUBST1_TAC THENL
       [SAFE_ARITH_TAC; REWRITE_TAC[MOD_MULT_ADD] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC];
       ALL_TAC] THEN
      ASM_CASES_TAC `(arr_fn:num->int64) mid = key` THENL [
        ASM_REWRITE_TAC[] THEN
        ENSURES_INIT_TAC "s0" THEN
        SUBGOAL_THEN `read (memory :> bytes64 (word_add arr (word (8 * mid)))) s0 = arr_fn mid` ASSUME_TAC THENL
        [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ABBREV_TAC `pc_bs = pc + 0x03e3` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_bs + 5)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_bs" THEN REWRITE_TAC[ARITH_RULE `(pc + 995) + 5 = pc + 1000`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_BSEARCH_U64_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_BSEARCH_U64_EXEC (3--9) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_BSEARCH_U64_EXEC (10--11) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `val ((arr_fn:num->int64) mid) < val (key:int64)` THENL [
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x03e8`
           `\s. bytes_loaded s (word (pc + 0x03e3)) tcalc_x86_eq_bsearch_u64_mc /\
                read RDI s = arr /\ read RDX s = key /\
                read RCX s = word (mid + 1) /\ read R8 s = word hi /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (!i. i < n ==> read (memory :> bytes64 (word_add arr (word (8 * i)))) s = arr_fn i)` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            SUBGOAL_THEN `read (memory :> bytes64 (word_add arr (word (8 * mid)))) s0 = arr_fn mid` ASSUME_TAC THENL
            [ASM_SIMP_TAC[]; ALL_TAC] THEN
            ABBREV_TAC `pc_bs = pc + 0x03e3` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_bs + 5)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_bs" THEN REWRITE_TAC[ARITH_RULE `(pc + 995) + 5 = pc + 1000`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_BSEARCH_U64_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_BSEARCH_U64_EXEC (3--9) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_BSEARCH_U64_EXEC [10] THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ; ARITH_RULE `~(val (key:int64) <= val ((arr_fn:num->int64) mid)) <=> val (arr_fn mid) < val key`] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_BSEARCH_U64_EXEC (11--12) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
            SUBGOAL_THEN `read memory s12 = read memory s0`
              (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded]) THENL
            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_bs" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC);
            FIRST_X_ASSUM (MP_TAC o SPECL [`pc:num`; `arr:int64`; `n:num`; `arr_fn:num->int64`;
                                           `key:int64`; `mid + 1`; `hi:num`; `stackpointer:int64`; `returnaddress:int64`]) THEN
            ASM_REWRITE_TAC[SOME_FLAGS] THEN ANTS_TAC THENL [SAFE_ARITH_TAC; IH_ENSURES_TAC]
          ];
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x03e8`
           `\s. bytes_loaded s (word (pc + 0x03e3)) tcalc_x86_eq_bsearch_u64_mc /\
                read RDI s = arr /\ read RDX s = key /\
                read RCX s = word lo /\ read R8 s = word mid /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (!i. i < n ==> read (memory :> bytes64 (word_add arr (word (8 * i)))) s = arr_fn i)` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            SUBGOAL_THEN `read (memory :> bytes64 (word_add arr (word (8 * mid)))) s0 = arr_fn mid` ASSUME_TAC THENL
            [ASM_SIMP_TAC[]; ALL_TAC] THEN
            ABBREV_TAC `pc_bs = pc + 0x03e3` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_bs + 5)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_bs" THEN REWRITE_TAC[ARITH_RULE `(pc + 995) + 5 = pc + 1000`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_BSEARCH_U64_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_BSEARCH_U64_EXEC (3--9) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_BSEARCH_U64_EXEC [10] THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ; ARITH_RULE `~(val (key:int64) <= val ((arr_fn:num->int64) mid)) <=> val (arr_fn mid) < val key`] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_BSEARCH_U64_EXEC (11--12) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `read memory s12 = read memory s0`
              (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded]) THENL
            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_bs" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC);
            FIRST_X_ASSUM (MP_TAC o SPECL [`pc:num`; `arr:int64`; `n:num`; `arr_fn:num->int64`;
                                           `key:int64`; `lo:num`; `mid:num`; `stackpointer:int64`; `returnaddress:int64`]) THEN
            ASM_REWRITE_TAC[SOME_FLAGS] THEN ANTS_TAC THENL [SAFE_ARITH_TAC; IH_ENSURES_TAC]
          ]
        ]
      ]
    ]
  ]);;

let TCALC_X86_EQ_BSEARCH_U64_CORRECT = prove
 (`!pc arr n arr_fn key stackpointer returnaddress.
     8 * n <= 2 EXP 64
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x03e3)) tcalc_x86_eq_bsearch_u64_mc /\
                read RIP s = word (pc + 0x03e3) /\
                read RDI s = arr /\ read RSI s = word n /\ read RDX s = key /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (!i. i < n ==> read (memory :> bytes64 (word_add arr (word (8 * i)))) s = arr_fn i))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = (if eq_bsearch_aux n arr_fn key 0 n then word 1 else word 0))
           (MAYCHANGE [RIP; RSP; RAX; RCX; R8; R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x03e8`
   `\s. bytes_loaded s (word (pc + 0x03e3)) tcalc_x86_eq_bsearch_u64_mc /\
        read RDI s = arr /\ read RDX s = key /\
        read RCX s = word 0 /\ read R8 s = word n /\
        read RSP s = stackpointer /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        (!i. i < n ==> read (memory :> bytes64 (word_add arr (word (8 * i)))) s = arr_fn i)` THEN
  CONJ_TAC THENL [
    ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_bs = pc + 0x03e3` THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_BSEARCH_U64_EXEC (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `read memory s2 = read memory s0`
      (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded]) THENL
    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_bs" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC);
    MP_TAC (SPECL [`n:num`; `pc:num`; `arr:int64`; `n:num`; `arr_fn:num->int64`;
                   `key:int64`; `0`; `n:num`; `stackpointer:int64`; `returnaddress:int64`]
                  TCALC_X86_EQ_BSEARCH_LOOP) THEN
    ASM_REWRITE_TAC[SUB_0; LE_REFL; LE_0; SOME_FLAGS] THEN IH_ENSURES_TAC
  ]);;

(* ========================================================================= *)
(* Slice 13: tcalc_x86_eq_cc_equiv [0x0628 .. 0x068d) (101 bytes)            *)
(* ========================================================================= *)

let tcalc_x86_eq_cc_equiv_mc =
  assert_elf_slice "tcalc_x86_eq_cc_equiv_mc" tcalc_x86_core_object 0x0628
[
  0x39; 0xd6;                               (* 0x0628 (+0x000): cmp    %edx,%esi *)
  0x74; 0x56;                               (* 0x062a (+0x002): je     0x682 (+0x05a) *)
  0x83; 0x7f; 0x2c; 0x00;                   (* 0x062c (+0x004): cmpl   $0x0,0x2c(%rdi) *)
  0x74; 0x58;                               (* 0x0630 (+0x008): je     0x68a (+0x062) *)
  0x48; 0x83; 0x3f; 0x00;                   (* 0x0632 (+0x00a): cmpq   $0x0,(%rdi) *)
  0x74; 0x52;                               (* 0x0636 (+0x00e): je     0x68a (+0x062) *)
  0x53;                                     (* 0x0638 (+0x010): push   %rbx *)
  0x55;                                     (* 0x0639 (+0x011): push   %rbp *)
  0x41; 0x54;                               (* 0x063a (+0x012): push   %r12 *)
  0x41; 0x55;                               (* 0x063c (+0x014): push   %r13 *)
  0x48; 0x83; 0xec; 0x08;                   (* 0x063e (+0x016): sub    $0x8,%rsp *)
  0x48; 0x8b; 0x1f;                         (* 0x0642 (+0x01a): mov    (%rdi),%rbx *)
  0x48; 0x8b; 0x6f; 0x08;                   (* 0x0645 (+0x01d): mov    0x8(%rdi),%rbp *)
  0x41; 0x89; 0xf4;                         (* 0x0649 (+0x021): mov    %esi,%r12d *)
  0x41; 0x89; 0xd5;                         (* 0x064c (+0x024): mov    %edx,%r13d *)
  0x48; 0x89; 0xdf;                         (* 0x064f (+0x027): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x0652 (+0x02a): mov    %rbp,%rsi *)
  0x44; 0x89; 0xe2;                         (* 0x0655 (+0x02d): mov    %r12d,%edx *)
  0xe8; 0x80; 0xfa; 0xff; 0xff;             (* 0x0658 (+0x030): call   0x00dd (.Leq_uf_find) *)
  0x41; 0x89; 0xc4;                         (* 0x065d (+0x035): mov    %eax,%r12d *)
  0x48; 0x89; 0xdf;                         (* 0x0660 (+0x038): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x0663 (+0x03b): mov    %rbp,%rsi *)
  0x44; 0x89; 0xea;                         (* 0x0666 (+0x03e): mov    %r13d,%edx *)
  0xe8; 0x6f; 0xfa; 0xff; 0xff;             (* 0x0669 (+0x041): call   0x00dd (.Leq_uf_find) *)
  0x44; 0x39; 0xe0;                         (* 0x066e (+0x046): cmp    %r12d,%eax *)
  0x0f; 0x94; 0xc0;                         (* 0x0671 (+0x049): sete   %al *)
  0x0f; 0xb6; 0xc0;                         (* 0x0674 (+0x04c): movzbl %al,%eax *)
  0x48; 0x83; 0xc4; 0x08;                   (* 0x0677 (+0x04f): add    $0x8,%rsp *)
  0x41; 0x5d;                               (* 0x067b (+0x053): pop    %r13 *)
  0x41; 0x5c;                               (* 0x067d (+0x055): pop    %r12 *)
  0x5d;                                     (* 0x067f (+0x057): pop    %rbp *)
  0x5b;                                     (* 0x0680 (+0x058): pop    %rbx *)
  0xc3;                                     (* 0x0681 (+0x059): ret *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00; (* 0x0682 (+0x05a): mov    $0x1,%rax *)
  0xc3;                                     (* 0x0689 (+0x061): ret *)
  0x31; 0xc0;                               (* 0x068a (+0x062): xor    %eax,%eax *)
  0xc3                                      (* 0x068c (+0x064): ret *)
];;

let TCALC_X86_EQ_CC_EQUIV_EXEC = X86_MK_EXEC_RULE tcalc_x86_eq_cc_equiv_mc;;
let BYTES_LOADED_EQ_CC_EQUIV =
  prove_eq_slice_loaded 0x0628 tcalc_x86_eq_cc_equiv_mc;;

let eq_cc_equiv_spec = new_definition
 `eq_cc_equiv_spec (bubble_en:int32) (uf:int64) (cap:int64) (uf_fn:int32->int32)
                   (a:int32) (b:int32) : bool <=>
    a = b \/ (~(bubble_en = word 0) /\ ~(uf = word 0) /\
              eq_uf_find_spec uf cap uf_fn a = eq_uf_find_spec uf cap uf_fn b)`;;

(* Algebraic equivalence-relation theorems for tcalc_x86_eq_cc_equiv *)
let EQ_CC_EQUIV_REFL = prove
 (`!bubble_en uf cap uf_fn a. eq_cc_equiv_spec bubble_en uf cap uf_fn a a`,
  REWRITE_TAC[eq_cc_equiv_spec]);;

let EQ_CC_EQUIV_SYM = prove
 (`!bubble_en uf cap uf_fn a b.
     eq_cc_equiv_spec bubble_en uf cap uf_fn a b <=>
     eq_cc_equiv_spec bubble_en uf cap uf_fn b a`,
  REWRITE_TAC[eq_cc_equiv_spec] THEN MESON_TAC[]);;

let EQ_CC_EQUIV_TRANS = prove
 (`!bubble_en uf cap uf_fn a b c.
     eq_cc_equiv_spec bubble_en uf cap uf_fn a b /\
     eq_cc_equiv_spec bubble_en uf cap uf_fn b c
     ==> eq_cc_equiv_spec bubble_en uf cap uf_fn a c`,
  REWRITE_TAC[eq_cc_equiv_spec] THEN MESON_TAC[]);;

let TCALC_X86_EQ_CC_EQUIV_CORRECT_RAW = prove
 (`!(pc:num) (eqv:int64) (uf:int64) (cap:int64) (bubble_en:int32)
   (uf_fn:int32->int32) (a:int32) (b:int32)
   (stackpointer:int64) (returnaddress:int64)
   (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64).
     4 * val cap <= 2 EXP 64 /\
     nonoverlapping (word pc, 5475) (word_sub stackpointer (word 48), 56) /\
     nonoverlapping (eqv, 96) (word_sub stackpointer (word 48), 56) /\
     nonoverlapping (uf, 4 * val cap) (word_sub stackpointer (word 48), 56)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x0628) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = eqv /\ read ESI s = a /\ read EDX s = b /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read (memory :> bytes64 eqv) s = uf /\
                read (memory :> bytes64 (word_add eqv (word 8))) s = cap /\
                read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                (~(bubble_en = word 0) /\ ~(uf = word 0) ==> eq_uf_mem uf cap uf_fn s))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = (if eq_cc_equiv_spec bubble_en uf cap uf_fn a b then word 1 else word 0) /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0)
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; RBX; RBP; R12; R13] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 48), 48)] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[eq_cc_equiv_spec; SOME_FLAGS] THEN STRIP_TAC THEN
  ASM_CASES_TAC `a:int32 = b` THENL [
    ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_EQUIV) THEN
    ABBREV_TAC `pc_ce = pc + 0x0628` THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_EQUIV_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_EQUIV_EXEC (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN SAFE_MONOTONE_MAYCHANGE_TAC;
    ASM_CASES_TAC `bubble_en:int32 = word 0` THENL [
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_EQUIV) THEN
      ABBREV_TAC `pc_ce = pc + 0x0628` THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_EQUIV_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_EQUIV_EXEC (3--4) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_EQUIV_EXEC (5--6) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN SAFE_MONOTONE_MAYCHANGE_TAC;
      ASM_CASES_TAC `uf:int64 = word 0` THENL [
        ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_EQUIV) THEN
        ABBREV_TAC `pc_ce = pc + 0x0628` THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_EQUIV_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_EQUIV_EXEC (3--4) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_EQUIV_EXEC (5--6) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_EQUIV_EXEC (7--8) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN SAFE_MONOTONE_MAYCHANGE_TAC;
        (* Both bubble_en != 0 and uf != 0: call uf_find(a), call uf_find(b), compare *)
        ASM_REWRITE_TAC[] THEN
        ABBREV_TAC `ra:int32 = eq_uf_find_spec uf cap uf_fn a` THEN
        ABBREV_TAC `rb:int32 = eq_uf_find_spec uf cap uf_fn b` THEN
        ENSURES_SEQUENCE_TAC `pc + 0x066e`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 40) /\
              read R12 s = word_zx ra /\ read RAX s = word_zx rb /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x065d`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 40) /\
                read RBX s = uf /\ read RBP s = cap /\ read R13 s = word_zx b /\
                read RAX s = word_zx ra /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                eq_uf_mem uf cap uf_fn s` THEN
          CONJ_TAC THENL [
            ENSURES_SEQUENCE_TAC `pc + 0x00dd`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 48) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x065d) /\
                  read RDI s = uf /\ read RSI s = cap /\ read EDX s = a /\
                  read RBX s = uf /\ read RBP s = cap /\ read R13 s = word_zx b /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  eq_uf_mem uf cap uf_fn s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_EQUIV) THEN
              ABBREV_TAC `pc_ce = pc + 0x0628` THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_EQUIV_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_EQUIV_EXEC (3--4) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_EQUIV_EXEC (5--6) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_EQUIV_EXEC (7--19) THEN
              ENSURES_FINAL_STATE_TAC THEN
              ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
              TRY_CONJS_TAC [
                PRESERVE_EQ_BYTES_TAC;
                EXPAND_TAC "pc_ce" THEN WORD_PC_TAC;
                EXPAND_TAC "pc_ce" THEN REWRITE_TAC[ARITH_RULE `(pc + 1576) + 53 = pc + 1629`];
                PRESERVE_REG32_TAC EDX;
                ALL_TAC
              ] THEN
              REPEAT CONJ_TAC THEN
              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_uf_mem] THEN REPEAT STRIP_TAC THEN
                   RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `48`;
              MP_TAC (SPECL [`pc:num`; `uf:int64`; `cap:int64`; `uf_fn:int32->int32`; `a:int32`;
                             `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x065d):int64`]
                            TCALC_X86_EQ_UF_FIND_CORRECT) THEN
              ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                MATCH_MP_TAC BYTES_LOADED_EQ_UF_FIND THEN ASM_REWRITE_TAC[];
                REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
                SUBGOAL_THEN `read memory s1 = read memory s0`
                  (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_uf_mem; READ_COMPONENT_COMPOSE] THEN
                             PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_uf_mem]) THENL
                [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
           ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]]
              ]
            ];
            ENSURES_SEQUENCE_TAC `pc + 0x00dd`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 48) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x066e) /\
                  read RDI s = uf /\ read RSI s = cap /\ read EDX s = b /\
                  read R12 s = word_zx ra /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  eq_uf_mem uf cap uf_fn s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_EQUIV) THEN
              ABBREV_TAC `pc_ce = pc + 0x0628` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_ce + 0x035)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ce" THEN REWRITE_TAC[ARITH_RULE `(pc + 1576) + 53 = pc + 1629`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_EQUIV_EXEC (1--5) THEN
              ENSURES_FINAL_STATE_TAC THEN
              ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
              TRY_CONJS_TAC [
                PRESERVE_EQ_BYTES_TAC;
                EXPAND_TAC "pc_ce" THEN WORD_PC_TAC;
                EXPAND_TAC "pc_ce" THEN REWRITE_TAC[ARITH_RULE `(pc + 1576) + 70 = pc + 1646`];
                PRESERVE_REG32_TAC EDX;
                ALL_TAC
              ] THEN
              REPEAT CONJ_TAC THEN
              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_uf_mem] THEN REPEAT STRIP_TAC THEN
                   RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `48`;
              MP_TAC (SPECL [`pc:num`; `uf:int64`; `cap:int64`; `uf_fn:int32->int32`; `b:int32`;
                             `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x066e):int64`]
                            TCALC_X86_EQ_UF_FIND_CORRECT) THEN
              ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                MATCH_MP_TAC BYTES_LOADED_EQ_UF_FIND THEN ASM_REWRITE_TAC[];
                REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
                SUBGOAL_THEN `read memory s1 = read memory s0`
                  (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; READ_COMPONENT_COMPOSE] THEN
                             PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded]) THENL
                [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
           ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]]
              ]
            ]
          ];
          (* Compare ra vs rb at pc + 0x066e and epilogue *)
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_EQUIV) THEN
          ABBREV_TAC `pc_ce = pc + 0x0628` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_ce + 0x046)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ce" THEN REWRITE_TAC[ARITH_RULE `(pc + 1576) + 70 = pc + 1646`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_EQUIV_EXEC (1--9) THEN
          ENSURES_FINAL_STATE_TAC THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          REPEAT CONJ_TAC THEN
          TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC) THEN
          SUBGOAL_THEN `!(x:int64). (word (val x MOD 256):byte) = word_zx x`
            (fun h -> REWRITE_TAC[h]) THENL
          [GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_64;
                                    ARITH_RULE `2 EXP 8 = 256`; MOD_MOD_REFL]; ALL_TAC] THEN
          ASM_CASES_TAC `ra:int32 = rb` THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST
        ]
      ]
    ]
  ]);;

let TCALC_X86_EQ_CC_EQUIV_CORRECT = prove
 (`!(pc:num) (eqv:int64) (uf:int64) (cap:int64) (bubble_en:int32)
   (uf_fn:int32->int32) (a:int32) (b:int32)
   (stackpointer:int64) (returnaddress:int64)
   (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64).
     4 * val cap <= 2 EXP 64 /\
     nonoverlapping (word pc, 5475) (word_sub stackpointer (word 48), 56) /\
     nonoverlapping (eqv, 96) (word_sub stackpointer (word 48), 56) /\
     nonoverlapping (uf, 4 * val cap) (word_sub stackpointer (word 48), 56)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x0628) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = eqv /\ read ESI s = a /\ read EDX s = b /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read (memory :> bytes64 eqv) s = uf /\
                read (memory :> bytes64 (word_add eqv (word 8))) s = cap /\
                read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                (~(bubble_en = word 0) /\ ~(uf = word 0) ==> eq_uf_mem uf cap uf_fn s))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = (if eq_cc_equiv_spec bubble_en uf cap uf_fn a b then word 1 else word 0) /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0)
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 48), 48)] ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  MAP_EVERY ENSURES_EXISTING_PRESERVED_TAC [`RBX`; `RBP`; `R12`; `R13`] THEN
  MP_TAC (SPECL [`pc:num`; `eqv:int64`; `uf:int64`; `cap:int64`; `bubble_en:int32`;
                 `uf_fn:int32->int32`; `a:int32`; `b:int32`;
                 `stackpointer:int64`; `returnaddress:int64`;
                 `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`]
                TCALC_X86_EQ_CC_EQUIV_CORRECT_RAW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
  REPEAT CONJ_TAC THENL [
    SIMP_TAC[];
    REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]
  ]);;

let WORD_1_MUL_40_VAL = prove
 (`!(p:int64) (n:num).
     word_add p (word (1 * val (word (40 * n):int64))) = word_add p (word (40 * n))`,
  REWRITE_TAC[MULT_CLAUSES; WORD_VAL]);;

let WORD_ADD_COMM_40 = prove
 (`!(base:int64) (n:num).
     word_add (word (40 * n)) base = word_add base (word (40 * n))`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_RULE);;

let WORD_1_MUL_16_VAL = prove
 (`(!(p:int64) (n:num).
     word_add p (word (1 * val (word (16 * n):int64))) = word_add p (word (16 * n))) /\
   (!(p:int64) (n:num) (k:num).
     word_add (word_add p (word (1 * val (word (16 * n):int64)))) (word k) =
     word_add p (word (16 * n + k)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MULT_CLAUSES; WORD_VAL; WORD_ADD; GSYM WORD_ADD_ASSOC]);;

let WORD_1_MUL_16_VAL_R = prove
 (`!(p:int64) (n:num) (k:num).
     word_add p (word_add (word (1 * val (word (16 * n):int64))) (word k)) =
     word_add p (word (16 * n + k))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MULT_CLAUSES; WORD_VAL; WORD_ADD; GSYM WORD_ADD_ASSOC]);;

let WORD_ADD_16_NESTED = prove
 (`!(p:int64) (n:num) (k:num).
     word_add (word_add p (word (16 * n))) (word k) = word_add p (word (16 * n + k))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_ADD; GSYM WORD_ADD_ASSOC]);;

let PREP_EQ_SIB_MEM_TAC : tactic =
  let has_40_addr tm =
    can (find_term (fun x ->
      match x with
      | Comb(Const("word", _), Comb(Comb(Const("*", _), k), _))
          when k = `40` -> true
      | _ -> false)) tm in
  let has_16_addr tm =
    can (find_term (fun x ->
      match x with
      | Comb(Const("word", _), Comb(Comb(Const("*", _), k), _))
          when k = `16` -> true
      | Comb(Const("word", _), Comb(Comb(Const("+", _), Comb(Comb(Const("*", _), k), _)), _))
          when k = `16` -> true
      | _ -> false)) tm in
  let has_4_addr tm =
    can (find_term (fun x ->
      match x with
      | Comb(Const("word", _), Comb(Comb(Const("*", _), k), Comb(Const("val", _), u)))
          when k = `4` && type_of u = `:int32` -> true
      | _ -> false)) tm in
  fun (asl, _ as gl) ->
    let existing = map (fun (_, th) -> concl th) asl in
    let val_eqs = mapfilter (fun (_, h) ->
      let c = concl h in
      if is_eq c && is_comb (lhs c) && is_const (rator (lhs c)) &&
         fst (dest_const (rator (lhs c))) = "val" && is_var (rand (lhs c)) &&
         type_of (rand (lhs c)) = `:int32`
      then h else fail()) asl in
    let add_if th' acc =
      let c' = concl th' in
      if not (mem c' existing) && not (mem c' (map concl acc)) then th' :: acc else acc in
    let extras = itlist (fun (_, th) acc ->
      let c = concl th in
      if is_eq c && can (find_term (fun t -> is_const t && fst (dest_const t) = "memory")) (lhs c) then
        let acc0 =
          if val_eqs <> [] && (has_40_addr (lhs c) || has_4_addr (lhs c)) then
            try add_if (CONV_RULE (LAND_CONV (PURE_REWRITE_CONV val_eqs)) th) acc
            with Failure _ -> acc
          else acc in
        let acc1 =
          if has_40_addr (lhs c) then
            add_if (ONCE_REWRITE_RULE[GSYM WORD_1_MUL_40_VAL] th) acc0
          else acc0 in
        let acc1b =
          if has_16_addr (lhs c) then
            let a1 = add_if (ONCE_REWRITE_RULE[GSYM WORD_1_MUL_16_VAL] th) acc1 in
            let a2 = add_if (ONCE_REWRITE_RULE[GSYM WORD_1_MUL_16_VAL_R] th) a1 in
            add_if (ONCE_REWRITE_RULE[GSYM WORD_ADD_16_NESTED] th) a2
          else acc1 in
        if has_4_addr (lhs c) then
          add_if (ONCE_REWRITE_RULE[GSYM WORD_4_MUL_ZX32] th) acc1b
        else acc1b
      else acc) asl [] in
    if extras = [] then ALL_TAC gl
    else MAP_EVERY ASSUME_TAC extras gl;;

let SAVE_FORALL_S0_MEM_TAC : tactic =
  let is_skip_const t =
    is_const t &&
    mem (fst (dest_const t))
        ["ensures"; "eventually"; "MAYCHANGE"; "ASSIGNS"; "bytes_loaded"; "saved_state_pred"] in
  let is_mem_tm t = can (find_term (fun x -> is_const x && fst (dest_const x) = "memory")) t in
  fun (asl, _ as gl) ->
    let existing = map (fun (_, th) -> concl th) asl in
    let extras = mapfilter (fun (_, th) ->
      let c = concl th in
      if not (is_forall c || (is_imp c && is_forall (rand c))) ||
         can (find_term is_skip_const) c || not (is_mem_tm c) then fail()
      else
        let svs = filter (fun v -> type_of v = `:x86state`) (frees c) in
        match svs with
        | [sv] when fst (dest_var sv) = "s0" ->
            let sv_sav = variant (frees c) `s_sav:x86state` in
            let p_abs = mk_abs (sv_sav, subst [sv_sav, sv] c) in
            let eq1 = SPEC sv (ISPEC p_abs saved_state_pred) in
            let eq2 = BETA_CONV (mk_comb (p_abs, sv)) in
            let wth = EQ_MP (SYM (TRANS eq1 eq2)) th in
            if mem (concl wth) existing then fail() else wth
        | _ -> fail()) asl in
    if extras = [] then ALL_TAC gl
    else MAP_EVERY ASSUME_TAC extras gl;;

let WORD_SX_64_32 = prove
 (`!x:int64. (word_sx x:int32) = (word_zx x:int32)`,
  CONV_TAC WORD_BLAST);;

let PROP_NO_WRITE_MEM_TAC : tactic =
  let has_mem tm =
    can (find_term (fun t -> is_const t && fst (dest_const t) = "memory")) tm in
  fun (asl, _ as gl) ->
    try
      let mc_th = tryfind (fun (_, th) ->
        let c = concl th in
        if is_comb c && is_comb (rator c) &&
           type_of (rand c) = `:x86state` &&
           type_of (rand (rator c)) = `:x86state` &&
           not (has_mem c) &&
           can (find_term (fun t -> is_const t &&
             mem (fst (dest_const t)) ["MAYCHANGE"; "ASSIGNS"])) c
        then th else fail()) asl in
      let sN = rand (concl mc_th) and s0 = rand (rator (concl mc_th)) in
      let defs = mapfilter (fun d ->
        (fst (dest_const (fst (strip_comb (lhs (snd (strip_forall (concl d))))))), d))
        (bytes_loaded :: !ro_mem_defs) in
      let existing = map (fun (_, th) -> concl th) asl in
      let cand_ths = mapfilter (fun (_, th) ->
        let c = concl th in
        if vfree_in s0 c &&
           not (can (find_term (fun t -> is_const t &&
             mem (fst (dest_const t)) ["ensures"; "eventually"; "MAYCHANGE"; "ASSIGNS"])) c) then
          let used_defs = mapfilter (fun (nm, d) ->
            if can (find_term (fun t -> is_const t && fst (dest_const t) = nm)) c
            then d else fail()) defs in
          if used_defs = [] then fail() else (th, used_defs)
        else fail()) asl in
      if cand_ths = [] then ALL_TAC gl
      else
        let imp_tm = mk_imp (concl mc_th, mk_eq (mk_comb (`read memory`, sN), mk_comb (`read memory`, s0))) in
        let mem_eq = MP (prove (imp_tm, DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC)) mc_th in
        let var_eqs = mapfilter (fun (_, h) ->
          let c = concl h in
          if is_eq c && is_var (lhs c) && not (vfree_in (lhs c) (rhs c)) &&
             not (eq_term_has_x86state c)
          then h else fail()) asl in
        let extras = itlist (fun (th0, udefs) acc ->
          let th1 = PURE_REWRITE_RULE (READ_COMPONENT_COMPOSE :: udefs) th0 in
          let th2 = SUBS [SYM mem_eq] th1 in
          let th3 = PURE_REWRITE_RULE[GSYM READ_COMPONENT_COMPOSE] th2 in
          let thN = PURE_REWRITE_RULE[ETA_AX] (List.fold_left (fun th d -> PURE_REWRITE_RULE[GSYM d] th) th3 udefs) in
          let cN = concl thN in
          let acc1 =
            if cN = concl th0 || mem cN existing || mem cN (map concl acc)
            then acc else thN :: acc in
          let acc1b =
            if is_imp cN then
              try
                let ant = lhand cN in
                let h_ant = snd (find (fun (_, h) -> concl h = ant) asl) in
                let cs = filter (fun h ->
                  let hc = concl h in
                  not (mem hc existing) && not (mem hc (map concl acc1))) (CONJUNCTS (MP thN h_ant)) in
                cs @ acc1
              with Failure _ -> acc1
            else acc1 in
          if var_eqs = [] then acc1b else
          let thN' = SUBS var_eqs thN in
          let cN' = concl thN' in
          if cN' = cN || mem cN' existing || mem cN' (map concl acc1b)
          then acc1b else thN' :: acc1b) cand_ths [] in
        if extras = [] then ALL_TAC gl else MAP_EVERY ASSUME_TAC extras gl
    with Failure _ -> ALL_TAC gl;;

let WORD_1_MUL_64 = prove
 (`!x:int64. word_mul (word 1) x = x`,
  CONV_TAC WORD_BLAST);;

let WORD_1_MUL_VAL = prove
 (`!x:int64. word (1 * val x) = x`,
  REWRITE_TAC[MULT_CLAUSES; WORD_VAL]);;

let WORD_ADD_VAL_1 = prove
 (`!(x:int64) (y:int64). word (val x + 1 * val y) = word_add x y`,
  REWRITE_TAC[MULT_CLAUSES; WORD_ADD; WORD_VAL]);;

let WORD_ZX_64_32_SUBWORD = prove
 (`!x:int64. (word_zx x:int32) = word_subword x (0, 32)`,
  CONV_TAC WORD_BLAST);;

let X86_STEP_NORM_TAC =
  let base_step = X86_STEP_NORM_TAC in
  let is_mem_tm t = can (find_term (fun x -> is_const x && fst (dest_const x) = "memory")) t in
  let is_bare_nov c =
    is_comb c && is_comb (rator c) &&
    is_const (rator (rator c)) && fst (dest_const (rator (rator c))) = "nonoverlapping" in
  let has_nov c =
    can (find_term (fun t -> is_const t && fst (dest_const t) = "nonoverlapping")) c in
  let has_enc c =
    can (find_term (fun t -> is_const t && mem (fst (dest_const t)) ["ensures"; "eventually"; "MAYCHANGE"; "ASSIGNS"])) c in
  fun exec n (asl, _ as gl) ->
    let st_nm = "s" ^ string_of_int n in
    let existing = map (fun (_, th) -> concl th) asl in
    let split_novs =
      if n <> 1 then []
      else itlist (fun (_, th) acc ->
        let c = concl th in
        if is_conj c && has_nov c && not (has_enc c) then
          let cs = filter (fun h ->
            let hc = concl h in
            is_bare_nov hc && not (mem hc existing) && not (mem hc (map concl acc))) (CONJUNCTS th) in
          cs @ acc
        else acc) asl [] in
    let subw_eqs = itlist (fun (_, th) acc ->
      let c = concl th in
      if is_eq c && is_var (rhs c) && not (is_var (lhs c)) &&
         can (find_term (fun t -> is_const t && fst (dest_const t) = "word_subword")) (lhs c)
      then
        let th_zx = REWRITE_RULE[GSYM WORD_ZX_64_32_SUBWORD] th in
        th :: th_zx :: acc
      else acc) asl [] in
    ((if split_novs = [] then ALL_TAC else MAP_EVERY ASSUME_TAC split_novs) THEN
     (if n = 1 then SAVE_FORALL_S0_MEM_TAC else ALL_TAC) THEN
     PREP_EQ_SIB_MEM_TAC THEN
     base_step exec n THEN
     RULE_ASSUM_TAC (fun th ->
       let c = concl th in
       if is_eq c && not (is_mem_tm (lhs c)) &&
          can (find_term (fun t -> is_var t && fst (dest_var t) = st_nm)) (lhs c) &&
          can (find_term (fun t -> is_const t &&
                mem (fst (dest_const t)) ["word_zx"; "word_sx"; "word_subword"; "word_shl"; "word_add"; "word_mul"])) (rhs c)
       then ONCE_REWRITE_RULE[WORD_ADD_COMM_40]
              (REWRITE_RULE (subw_eqs @ [WORD_1_MUL_64; WORD_1_MUL_VAL; WORD_ADD_VAL_1; WORD_ADD_0; WORD_SX_64_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_WORD_32; WORD_40_MUL; EQ_NODE40_ADDR]) th)
       else th)) gl;;

let X86_STEPS_NORM_TAC exec ns =
  EVERY (map (X86_STEP_NORM_TAC exec) ns);;

let EXPAND_DROP_TAC (s:string) : tactic =
  FIRST_X_ASSUM (SUBST1_TAC o SYM o check (fun th ->
    is_eq (concl th) && is_var (rhs (concl th)) && fst (dest_var (rhs (concl th))) = s)) THEN
  BETA_TAC;;

let () = Printf.printf "[PROVED] eq_link (fuel_tick 40B + uf_find 43B + uf_union 127B + bsearch 53B + cc_equiv 101B + equiv laws)\n%!";;
