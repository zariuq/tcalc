(* ========================================================================= *)
(* HOL Light / s2n-bignum ELF link and leaf-helper proofs for                *)
(* build/tcalc_x86_ho.o (11,816 bytes = 0x2e28, 0 relocations, 0 data/bss).  *)
(*                                                                           *)
(* Covers Slices 1..8 [0x0000 .. 0x0257) (599 bytes):                        *)
(*   Slice 1: [0x0000 .. 0x0055) ( 85B, .Lho_undo)                           *)
(*   Slice 2: [0x0055 .. 0x0084) ( 47B, .Lho_fuel_tick)                      *)
(*   Slice 3: [0x0084 .. 0x00e2) ( 94B, .Lho_var_level)                      *)
(*   Slice 4: [0x00e2 .. 0x0101) ( 31B, .Lho_name_level)                     *)
(*   Slice 5: [0x0101 .. 0x011e) ( 29B, .Lho_is_apply)                       *)
(*   Slice 6: [0x011e .. 0x019e) (128B, .Lho_bind_node)                      *)
(*   Slice 7: [0x019e .. 0x01de) ( 64B, .Lho_bind_first)                     *)
(*   Slice 8: [0x01de .. 0x0257) (121B, .Lho_fresh_local)                    *)
(* ========================================================================= *)

let tcalc_x86_ho_text_bytes = read_tcalc_text tcalc_x86_core_object;;
let tcalc_x86_ho_mc =
  let n = Bytes.length tcalc_x86_ho_text_bytes in
  if n <> 11816 then
    failwith (Printf.sprintf "tcalc_x86_ho_mc: expected 11816 .text bytes, found %d" n);
  define_word_list "tcalc_x86_ho_mc" (term_of_bytes tcalc_x86_ho_text_bytes);;

let TCALC_X86_HO_MC_LENGTH =
  let n = Bytes.length tcalc_x86_ho_text_bytes in
  prove
   (mk_eq (`LENGTH tcalc_x86_ho_mc`, mk_small_numeral n),
    REWRITE_TAC[tcalc_x86_ho_mc; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let prove_ho_slice_loaded (off:int) (slice_def:thm) =
  let slice_const = lhs (concl slice_def) in
  let slice_len = List.length (dest_list (rhs (concl slice_def))) in
  let total_len = Bytes.length tcalc_x86_ho_text_bytes in
  let pre_tm = term_of_bytes (Bytes.sub tcalc_x86_ho_text_bytes 0 off) in
  let post_tm = term_of_bytes (Bytes.sub tcalc_x86_ho_text_bytes (off + slice_len)
                                         (total_len - off - slice_len)) in
  let split_eq = prove
   (mk_eq (lhs (concl tcalc_x86_ho_mc),
           mk_binop `APPEND:byte list->byte list->byte list` pre_tm
             (mk_binop `APPEND:byte list->byte list->byte list` slice_const post_tm)),
    REWRITE_TAC[tcalc_x86_ho_mc; slice_def; APPEND]) in
  let pre_len_th = prove
   (mk_eq (mk_comb (`LENGTH:byte list->num`, pre_tm), mk_small_numeral off),
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV) in
  prove
   (mk_forall (`s:x86state`, mk_forall (`pc:num`,
      mk_imp (`bytes_loaded s (word pc) tcalc_x86_ho_mc`,
              mk_comb (mk_comb (`bytes_loaded s`,
                mk_comb (`word:num->int64`,
                  mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off))),
                slice_const)))),
    REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [split_eq] THEN
    REWRITE_TAC[bytes_loaded_append; pre_len_th; GSYM WORD_ADD] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let prove_ho_slice_nonoverlap (off:int) (slice_def:thm) =
  let len = List.length (dest_list (rhs (concl slice_def))) in
  let goal =
    mk_forall (`pc:num`, mk_forall (`a:int64`, mk_forall (`n:num`,
      mk_imp
        (list_mk_comb (`nonoverlapping:int64#num->int64#num->bool`,
                       [mk_pair (`word pc:int64`, `11816`); mk_pair (`a:int64`, `n:num`)]),
         list_mk_comb (`nonoverlapping:int64#num->int64#num->bool`,
                       [mk_pair (mk_comb (`word:num->int64`, mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off)),
                                 mk_small_numeral len);
                        mk_pair (`a:int64`, `n:num`)]))))) in
  prove (goal, REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_ADD] THEN NONOVERLAPPING_TAC);;

let BYTES_LOADED_PRESERVED = prove
 (`!s0 s1 a mc. bytes_loaded s0 a mc /\ read memory s1 = read memory s0 ==> bytes_loaded s1 a mc`,
  REWRITE_TAC[bytes_loaded; READ_COMPONENT_COMPOSE] THEN MESON_TAC[]);;

(* Shared word / bitvector arithmetic lemmas *)
let rec ho_type_has_x86state ty =
  if ty = `:x86state` then true
  else if is_type ty then exists ho_type_has_x86state (snd (dest_type ty))
  else false;;

let ho_term_has_x86state tm =
  can (find_term (fun t -> (is_var t || is_const t) && ho_type_has_x86state (type_of t))) tm;;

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
      if not (ho_term_has_x86state c) && not (is_forall c) && not (is_imp c) &&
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
      if is_imp c && ho_term_has_x86state c && not (has_enc c) && not (is_forall c) then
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
          if not (ho_term_has_x86state b) && subset (frees b) top_frees && not (mem b acc)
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

let PRESERVE_HO_BYTES_TAC : tactic =
  fun (asl, w as gl) ->
    if not (can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes_loaded")) w &&
            can (find_term (fun t -> is_const t && fst (dest_const t) = "tcalc_x86_ho_mc")) w)
    then failwith "PRESERVE_HO_BYTES_TAC"
    else
      (REWRITE_TAC[bytes_loaded; TCALC_X86_HO_MC_LENGTH] THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN
       FIRST_ASSUM (MP_TAC o check (fun th ->
         can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes_loaded")) (concl th) &&
         can (find_term (fun t -> is_const t && fst (dest_const t) = "tcalc_x86_ho_mc")) (concl th))) THEN
       SIMP_TAC[bytes_loaded; TCALC_X86_HO_MC_LENGTH]) gl;;

let ho_is_nonoverlap_const t =
  if not (is_const t) then false
  else
    let s = fst (dest_const t) in
    let n = String.length s in
    s = "nonoverlapping" ||
    (n >= 10 && String.sub s (n - 10) 10 = "nonoverlap");;

let ho_term_has_bad_const bad tm =
  can (find_term (fun t ->
    ho_is_nonoverlap_const t ||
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
         not (is_eq c && is_var (rhs c)) && not (ho_term_has_x86state c) &&
         not (can (find_term is_skip_fold) c)
      then th else fail()) asl in
    let abbrev_eqs = mapfilter (fun (_, th) ->
      let c0 = concl th in
      if is_eq c0 && is_var (rhs c0) && not (is_var (lhs c0)) && not (is_const (lhs c0)) &&
         not (free_in (rhs c0) (lhs c0)) && not (ho_term_has_x86state c0)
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
    let goal_has_state = ho_term_has_x86state w in
    let keep =
      map snd (filter (fun (_, th) ->
        let c = concl th in
        tsize c <= 120 &&
        (goal_has_state || not (ho_term_has_x86state c)) &&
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

let JA_SIMP = CONJ JA_SIMP (prove
 (`(!a b. ~(a < b \/ a = b) <=> b < a) /\
   (!a b. ~(a = b \/ a < b) <=> b < a) /\
   (!a b. (a < b \/ a = b) <=> ~(b < a)) /\
   (!a b. (a = b \/ a < b) <=> ~(b < a)) /\
   (!(a:N word) (b:N word). (val b <= val a /\ ~(a = b)) <=> val b < val a) /\
   (!(a:N word) (b:N word). (~(a = b) /\ val b <= val a) <=> val b < val a) /\
   (!(a:N word) (b:N word). (val b <= val a /\ ~(b = a)) <=> val b < val a) /\
   (!(a:N word) (b:N word). (~(b = a) /\ val b <= val a) <=> val b < val a) /\
   (!(a:N word) (b:N word). (~(val b <= val a) \/ a = b) <=> ~(val b < val a)) /\
   (!(a:N word) (b:N word). (a = b \/ ~(val b <= val a)) <=> ~(val b < val a)) /\
   (!(a:N word) (b:N word). (~(val b <= val a) \/ b = a) <=> ~(val b < val a)) /\
   (!(a:N word) (b:N word). (b = a \/ ~(val b <= val a)) <=> ~(val b < val a)) /\
   (!(a:N word) (b:N word). ~(val a < val b \/ a = b) <=> val b < val a) /\
   (!(a:N word) (b:N word). ~(a = b \/ val a < val b) <=> val b < val a) /\
   (!(a:N word) (b:N word). ~(val a < val b \/ b = a) <=> val b < val a) /\
   (!(a:N word) (b:N word). ~(b = a \/ val a < val b) <=> val b < val a) /\
   (!(a:N word) (b:N word). (val a < val b \/ a = b) <=> ~(val b < val a)) /\
   (!(a:N word) (b:N word). (a = b \/ val a < val b) <=> ~(val b < val a)) /\
   (!(a:N word) (b:N word). (val a < val b \/ b = a) <=> ~(val b < val a)) /\
   (!(a:N word) (b:N word). (b = a \/ val a < val b) <=> ~(val b < val a))`,
  REWRITE_TAC[GSYM VAL_EQ] THEN ARITH_TAC));;

let JBE_SIMP = CONJ JBE_SIMP (prove
 (`(!(a:N word) (b:N word). (val a < val b \/ a = b) <=> val a <= val b) /\
   (!(a:N word) (b:N word). (a = b \/ val a < val b) <=> val a <= val b) /\
   (!(a:N word) (b:N word). (val a < val b \/ b = a) <=> val a <= val b) /\
   (!(a:N word) (b:N word). (b = a \/ val a < val b) <=> val a <= val b) /\
   (!(a:N word) (b:N word). (~(val b <= val a) \/ a = b) <=> val a <= val b) /\
   (!(a:N word) (b:N word). (a = b \/ ~(val b <= val a)) <=> val a <= val b) /\
   (!(a:N word) (b:N word). (~(val b <= val a) \/ b = a) <=> val a <= val b) /\
   (!(a:N word) (b:N word). (b = a \/ ~(val b <= val a)) <=> val a <= val b) /\
   (!(a:N word) (b:N word). (val b <= val a /\ ~(a = b)) <=> ~(val a <= val b)) /\
   (!(a:N word) (b:N word). (~(a = b) /\ val b <= val a) <=> ~(val a <= val b)) /\
   (!(a:N word) (b:N word). (val b <= val a /\ ~(b = a)) <=> ~(val a <= val b)) /\
   (!(a:N word) (b:N word). (~(b = a) /\ val b <= val a) <=> ~(val a <= val b)) /\
   (!(a:int32) (b:int64). (val a < val b \/ word_zx a = b) <=> val a <= val b) /\
   (!(a:int32) (b:int64). (word_zx a = b \/ val a < val b) <=> val a <= val b) /\
   (!(a:int32) (b:int64). (val a < val b \/ b = word_zx a) <=> val a <= val b) /\
   (!(a:int32) (b:int64). (b = word_zx a \/ val a < val b) <=> val a <= val b) /\
   (!(a:int32) (b:int64). (~(val b <= val a) \/ word_zx a = b) <=> val a <= val b) /\
   (!(a:int32) (b:int64). (word_zx a = b \/ ~(val b <= val a)) <=> val a <= val b)`,
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_32_64] THEN ARITH_TAC));;

let CMP32_CF_EQ = CONJ CMP32_CF_EQ (prove
 (`(!x:int32 n.
      (((&(val x):int) - &n = &(val (word_sub x (word n)))) <=> n <= val x)) /\
   (!n (y:int32). val (word n:int32) = n ==>
      (((&n:int) - &(val y) = &(val (word_sub (word n) y))) <=> val y <= n)) /\
   (!n (y:int32). n < 2 EXP 32 ==>
      (((&n:int) - &(val y) = &(val (word_sub (word n) y))) <=> val y <= n)) /\
   (!x:int32 y:int32. ((&0:int) = &(val (word_sub x y))) <=> val x = val y)`,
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
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[INT_OF_NUM_EQ] THEN
    GEN_REWRITE_TAC LAND_CONV [EQ_SYM_EQ] THEN REWRITE_TAC[VAL_WORD_SUB_EQ_0]
  ]));;

let CMP64_CF_EQ = CONJ CMP64_CF_EQ (prove
 (`(!x:int64 n.
      (((&(val x):int) - &n = &(val (word_sub x (word n)))) <=> n <= val x)) /\
   (!n (y:int64). val (word n:int64) = n ==>
      (((&n:int) - &(val y) = &(val (word_sub (word n) y))) <=> val y <= n)) /\
   (!n (y:int64). n < 2 EXP 64 ==>
      (((&n:int) - &(val y) = &(val (word_sub (word n) y))) <=> val y <= n)) /\
   (!x:int64 y:int64. ((&0:int) = &(val (word_sub x y))) <=> val x = val y)`,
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
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[INT_OF_NUM_EQ] THEN
    GEN_REWRITE_TAC LAND_CONV [EQ_SYM_EQ] THEN REWRITE_TAC[VAL_WORD_SUB_EQ_0]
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
    else if not (ho_term_has_x86state w) then solve_pc gl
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
        if not (ho_term_has_x86state c) && not (is_forall c) && not (is_imp c) &&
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

let HO_IVAL_WORD_0 = prove
 (`ival (word 0:int64) = &0`,
  REWRITE_TAC[ival; VAL_WORD_0; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let HO_IVAL_WORD_NEG1 = prove
 (`ival (word 0xffffffffffffffff:int64) = --(&1)`,
  REWRITE_TAC[ival; VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let HO_BIT63_EQ_IVAL_LT_0 = prove
 (`!x:int64. bit 63 x <=> ival x < &0`,
  REWRITE_TAC[GSYM MSB_IVAL; DIMINDEX_64; ARITH_RULE `64 - 1 = 63`]);;

let HO_NODE_ADDR_SIB = prove
 (`!(nodes:int64) (t:int32).
     word_add nodes (word_shl (word_add (word_zx t:int64) (word (4 * val (word_zx t:int64)))) 3) =
     word_add nodes (word (40 * val t)) /\
     word_add (word_shl (word_add (word_zx t:int64) (word (4 * val (word_zx t:int64)))) 3) nodes =
     word_add nodes (word (40 * val t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_40_MUL; WORD_40_MUL_ZX] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE);;

let HO_WORD_4_MUL_ZX32 = prove
 (`!(x:int32) (p:int64).
     word_add p (word (4 * val (word_zx x:int64))) = word_add p (word (4 * val x))`,
  REWRITE_TAC[VAL_WORD_ZX_32_64]);;

let HO_WORD_1_MUL_40_VAL = prove
 (`!(p:int64) (n:num).
     word_add p (word (1 * val (word (40 * n):int64))) = word_add p (word (40 * n))`,
  REWRITE_TAC[MULT_CLAUSES; WORD_VAL]);;

let HO_WORD_ADD_COMM_40 = prove
 (`!(base:int64) (n:num).
     word_add (word (40 * n)) base = word_add base (word (40 * n))`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_RULE);;

let PREP_HO_SIB_MEM_TAC : tactic =
  let has_40_addr tm =
    can (find_term (fun x ->
      match x with
      | Comb(Const("word", _), Comb(Comb(Const("*", _), k), _))
          when k = `40` -> true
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
            add_if (ONCE_REWRITE_RULE[GSYM HO_WORD_1_MUL_40_VAL] th) acc0
          else acc0 in
        if has_4_addr (lhs c) then
          add_if (ONCE_REWRITE_RULE[GSYM HO_WORD_4_MUL_ZX32] th) acc1
        else acc1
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
             not (ho_term_has_x86state c)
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

let ENSURES_FINAL_STATE_TAC =
  let base_final = ENSURES_FINAL_STATE_TAC in
  PROP_NO_WRITE_MEM_TAC THEN base_final THEN PROP_NO_WRITE_MEM_TAC;;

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
     PREP_HO_SIB_MEM_TAC THEN
     base_step exec n THEN
     RULE_ASSUM_TAC (fun th ->
       let c = concl th in
       if is_eq c && not (is_mem_tm (lhs c)) &&
          can (find_term (fun t -> is_var t && fst (dest_var t) = st_nm)) (lhs c) &&
          can (find_term (fun t -> is_const t &&
                mem (fst (dest_const t)) ["word_zx"; "word_sx"; "word_subword"; "word_shl"; "word_add"; "word_mul"])) (rhs c)
       then ONCE_REWRITE_RULE[HO_WORD_ADD_COMM_40]
              (REWRITE_RULE (subw_eqs @ [WORD_1_MUL_64; WORD_1_MUL_VAL; WORD_ADD_VAL_1; WORD_ADD_0; WORD_SX_64_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_WORD_32; WORD_40_MUL; HO_NODE_ADDR_SIB]) th)
       else th)) gl;;

let X86_STEPS_NORM_TAC exec ns =
  EVERY (map (X86_STEP_NORM_TAC exec) ns);;

let EXPAND_DROP_TAC (s:string) : tactic =
  FIRST_X_ASSUM (SUBST1_TAC o SYM o check (fun th ->
    is_eq (concl th) && is_var (rhs (concl th)) && fst (dest_var (rhs (concl th))) = s)) THEN
  BETA_TAC;;

let HO_WORD_ADD_4_MUL_8 = prove
 (`!(p:int64) (i:num).
     word_add (word_add p (word (8 * i))) (word 4) = word_add p (word (8 * i + 4))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD; GSYM WORD_ADD_ASSOC]);;

let HO_TESTL_BIT31 = prove
 (`!(w:int32). (val (word_and w (word 2147483648):int32) = 0) <=> ~bit 31 w`,
  GEN_TAC THEN
  MP_TAC (SPECL [`w:int32`; `31`] TESTL_BIT) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let HO_AND_MASK31_CLEAR = prove
 (`!(w:int32). word_and w (word 2147483647:int32) = word (val w MOD 2 EXP 31)`,
  GEN_TAC THEN
  SUBGOAL_THEN `2147483647 = 2 EXP 31 - 1` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_AND_MASK_WORD; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC (SPECL [`val (w:int32)`; `2 EXP 31`] DIVISION) THEN
  ARITH_TAC);;

let HO_BIT31_OR_MASK = prove
 (`!(x:int32). val x < 2 EXP 31 ==>
     bit 31 (word_or x (word 2147483648:int32)) /\
     word_and (word_or x (word 2147483648:int32)) (word 2147483647:int32) = x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL [
    CONV_TAC WORD_BLAST;
    SUBGOAL_THEN `~bit 31 (x:int32)` ASSUME_TAC THENL [
      REWRITE_TAC[BIT_VAL] THEN
      SUBGOAL_THEN `val (x:int32) DIV 2 EXP 31 = 0` (fun th -> REWRITE_TAC[th; ARITH_RULE `~(ODD 0)`]) THEN
      MATCH_MP_TAC DIV_LT THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `word_and (x:int32) (word 2147483648) = word 0` MP_TAC THENL [
        REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; HO_TESTL_BIT31] THEN ASM_REWRITE_TAC[];
        CONV_TAC WORD_BLAST
      ]
    ]
  ]);;

let HO_NONOVERLAPPING_ARRAY_SLOT = prove
 (`!(base:int64) (sz:num) (i:num) (j:num) (cap:num).
     i < cap /\ j < cap /\ ~(i = j) /\ sz * cap <= 2 EXP 64
     ==> nonoverlapping (word_add base (word (sz * i)), sz)
                        (word_add base (word (sz * j)), sz)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nonoverlapping; DIMINDEX_64] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_64_OFFSET_BOTH THEN
  SUBGOAL_THEN `sz * i + sz <= sz * j \/ sz * j + sz <= sz * i` MP_TAC THENL
  [DISJ_CASES_TAC (ARITH_RULE `i + 1 <= j \/ j + 1 <= i \/ i = j`) THENL
   [DISJ1_TAC THEN
    MATCH_MP_TAC (ARITH_RULE `sz * (i + 1) <= sz * j ==> sz * i + sz <= sz * j`) THEN
    ASM_SIMP_TAC[LE_MULT_LCANCEL];
    POP_ASSUM DISJ_CASES_TAC THENL
    [DISJ2_TAC THEN
     MATCH_MP_TAC (ARITH_RULE `sz * (j + 1) <= sz * i ==> sz * j + sz <= sz * i`) THEN
     ASM_SIMP_TAC[LE_MULT_LCANCEL];
     ASM_MESON_TAC[]]];
   STRIP_TAC THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `sz * j + sz <= sz * cap` MP_TAC THENL
    [REWRITE_TAC[ARITH_RULE `sz * j + sz = sz * (j + 1)`] THEN
     MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC;
     ASM_ARITH_TAC];
    DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `sz * i + sz <= sz * cap` MP_TAC THENL
    [REWRITE_TAC[ARITH_RULE `sz * i + sz = sz * (i + 1)`] THEN
     MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC;
     ASM_ARITH_TAC]]]);;

let HO_NONOVERLAPPING_TRAIL_HALVES = prove
 (`!(base:int64) (i:num) (j:num) (cap:num).
     i < cap /\ j < cap /\ ~(i = j) /\ 8 * cap <= 2 EXP 64
     ==> nonoverlapping (word_add base (word (8 * i)), 4) (word_add base (word (8 * j)), 4) /\
         nonoverlapping (word_add base (word (8 * i)), 4) (word_add base (word (8 * j + 4)), 4) /\
         nonoverlapping (word_add base (word (8 * i + 4)), 4) (word_add base (word (8 * j)), 4) /\
         nonoverlapping (word_add base (word (8 * i + 4)), 4) (word_add base (word (8 * j + 4)), 4)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`base:int64`; `8`; `i:num`; `j:num`; `cap:num`] HO_NONOVERLAPPING_ARRAY_SLOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM HO_WORD_ADD_4_MUL_8] THEN NONOVERLAPPING_TAC);;

let READ_BOTTOM_32_WORD = prove
 (`!n. read bottom_32 (word n:int64) = (word n:int32)`,
  GEN_TAC THEN REWRITE_TAC[bottom_32; bottomhalf; read; subword; EXP; DIV_1;
    GSYM VAL_EQ; VAL_WORD; DIMINDEX_32; DIMINDEX_64; MOD_MOD_REFL;
    MOD_MOD_EXP_MIN; ARITH_RULE `MIN 64 32 = 32`; ARITH_RULE `MIN 32 32 = 32`]);;

let HO_SETE_ZBL_64 = prove
 (`!(hi:(56)word) (b:bool).
     word_zx (word_zx (word (val (word_join hi (if b then (word 1:byte) else (word 0:byte)):int64) MOD 256):byte):int32):int64 =
     if b then word 1 else word 0`,
  REWRITE_TAC[SETCC_JOIN_ZBL_64]);;

let HO_MAYCHANGE_BYTES_0 = prove
 (`!a:int64. MAYCHANGE [memory :> bytes (a, 0)] = (=)`,
  GEN_TAC THEN
  SUBGOAL_THEN `!m v. write (bytes (a:int64, 0)) v m = m` ASSUME_TAC THENL
  [REPEAT GEN_TAC THEN
   MP_TAC (AP_THM (AP_THM (ISPEC `a:int64` (CONJUNCT1 ASSIGNS_BYTES)) `m:int64->byte`)
                  `write (bytes (a:int64, 0)) v m`) THEN
   REWRITE_TAC[ASSIGNS_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `extensionally_valid_component (memory:(x86state,int64->byte)component)` MP_TAC THENL
  [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[extensionally_valid_component; MAYCHANGE; SEQ_ID; FUN_EQ_THM;
              ASSIGNS_THM; WRITE_COMPONENT_COMPOSE] THEN
  ASM_MESON_TAC[]);;

(* ========================================================================= *)
(* Unified mutable workspace frame & direct-call intern contract             *)
(* ========================================================================= *)

let ho_ws_frame = new_definition
 `ho_ws_frame (ho:int64) (mut_nodes:int64) (mut_argv:int64) (slots:int64)
              (bind_p:int64) (env_p:int64) (trail_p:int64) (local_lvl:int64) (scratch:int64)
              (capnodes:int64) (capargv:int64) (nslots:int64)
              (capbind:int32) (capenv:int32) (captrail:int64) (capscratch:int64) =
    MAYCHANGE [memory :> bytes64 (word_add ho (word 56));
               memory :> bytes64 (word_add ho (word 112));
               memory :> bytes64 (word_add ho (word 136));
               memory :> bytes64 (word_add ho (word 144));
               memory :> bytes64 (word_add ho (word 256));
               memory :> bytes64 (word_add ho (word 272));
               memory :> bytes64 (word_add ho (word 400))] ,,
    MAYCHANGE [memory :> bytes32 (word_add ho (word 216));
               memory :> bytes32 (word_add ho (word 220));
               memory :> bytes32 (word_add ho (word 348))] ,,
    MAYCHANGE [memory :> bytes (mut_nodes, 40 * val capnodes);
               memory :> bytes (mut_argv, 4 * val capargv);
               memory :> bytes (slots, 4 * val nslots);
               memory :> bytes (bind_p, 4 * val capbind);
               memory :> bytes (env_p, 4 * val capenv);
               memory :> bytes (trail_p, 8 * val captrail);
               memory :> bytes (local_lvl, if local_lvl = word 0 then 0 else 4 * val capenv);
               memory :> bytes (scratch, 4 * val capscratch)]`;;

let ho_intern_contract = new_definition
 `ho_intern_contract (pc:num) (ho:int64)
                     (intern_f:A->int32->int64->int32->(num->int32)->int64#A)
                     (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A kind:int32 vl:int64 nargs:int32 args_p:int64 args_fn:num->int32
     stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      nonoverlapping (word_sub stk_p (word 104), 112) (args_p, 4 * val nargs)
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                 read RIP s = word (pc + 0x0257) /\
                 read RSP s = stk_p /\
                 read (memory :> bytes64 stk_p) s = ret /\
                 read RDI s = ho /\ read ESI s = kind /\ read RDX s = vl /\
                 read ECX s = nargs /\ read R8 s = args_p /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 (!i:num. i < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * i)))) s = args_fn i) /\
                 ho_mem st s)
            (\s. read RIP s = ret /\
                 read RSP s = word_add stk_p (word 8) /\
                 read RAX s = FST (intern_f st kind vl nargs args_fn) /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 ho_mem (SND (intern_f st kind vl nargs args_fn)) s)
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (word_sub stk_p (word 104), 104)] ,,
             ws_frame ,,
             MAYCHANGE [events])`;;

(* ========================================================================= *)
(* Slice 1: .Lho_undo [0x0000 .. 0x0055) (85 bytes)                          *)
(* ========================================================================= *)

let tcalc_x86_ho_undo_mc =
  assert_elf_slice "tcalc_x86_ho_undo_mc" tcalc_x86_core_object 0x0000
[
  0x48; 0x8b; 0x4f; 0x70;                   (* 0x0000 (+0x000): mov    0x70(%rdi),%rcx *)
  0x4c; 0x8b; 0x47; 0x20;                   (* 0x0004 (+0x004): mov    0x20(%rdi),%r8 *)
  0x4c; 0x8b; 0x4f; 0x10;                   (* 0x0008 (+0x008): mov    0x10(%rdi),%r9 *)
  0x4c; 0x8b; 0x57; 0x18;                   (* 0x000c (+0x00c): mov    0x18(%rdi),%r10 *)
  0x48; 0x39; 0xf1;                         (* 0x0010 (+0x010): cmp    %rsi,%rcx *)
  0x76; 0x24;                               (* 0x0013 (+0x013): jbe    0x0039 (+0x039) *)
  0x48; 0xff; 0xc9;                         (* 0x0015 (+0x015): dec    %rcx *)
  0x41; 0x8b; 0x04; 0xc8;                   (* 0x0018 (+0x018): mov    (%r8,%rcx,8),%eax *)
  0x45; 0x8b; 0x5c; 0xc8; 0x04;             (* 0x001c (+0x01c): mov    0x4(%r8,%rcx,8),%r11d *)
  0xa9; 0x00; 0x00; 0x00; 0x80;             (* 0x0021 (+0x021): test   $0x80000000,%eax *)
  0x75; 0x06;                               (* 0x0026 (+0x026): jne    0x002e (+0x02e) *)
  0x45; 0x89; 0x1c; 0x81;                   (* 0x0028 (+0x028): mov    %r11d,(%r9,%rax,4) *)
  0xeb; 0xe2;                               (* 0x002c (+0x02c): jmp    0x0010 (+0x010) *)
  0x25; 0xff; 0xff; 0xff; 0x7f;             (* 0x002e (+0x02e): and    $0x7fffffff,%eax *)
  0x45; 0x89; 0x1c; 0x82;                   (* 0x0033 (+0x033): mov    %r11d,(%r10,%rax,4) *)
  0xeb; 0xd7;                               (* 0x0037 (+0x037): jmp    0x0010 (+0x010) *)
  0x48; 0x89; 0x77; 0x70;                   (* 0x0039 (+0x039): mov    %rsi,0x70(%rdi) *)
  0x8b; 0x87; 0xdc; 0x00; 0x00; 0x00;       (* 0x003d (+0x03d): mov    0xdc(%rdi),%eax *)
  0x48; 0x39; 0xf0;                         (* 0x0043 (+0x043): cmp    %rsi,%rax *)
  0x76; 0x06;                               (* 0x0046 (+0x046): jbe    0x004e (+0x04e) *)
  0x89; 0xb7; 0xdc; 0x00; 0x00; 0x00;       (* 0x0048 (+0x048): mov    %esi,0xdc(%rdi) *)
  0x89; 0x97; 0x5c; 0x01; 0x00; 0x00;       (* 0x004e (+0x04e): mov    %edx,0x15c(%rdi) *)
  0xc3                                      (* 0x0054 (+0x054): ret *)
];;

let TCALC_X86_HO_UNDO_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_undo_mc;;
let BYTES_LOADED_HO_UNDO = prove_ho_slice_loaded 0x0000 tcalc_x86_ho_undo_mc;;

let ho_undo_bind_rec = new_recursive_definition num_RECURSION
 `(ho_undo_bind_rec 0 (mark:num) (tr_slot:num->int32) (tr_old:num->int32) (bind_fn:int32->int32) = bind_fn) /\
  (ho_undo_bind_rec (SUC n) mark tr_slot tr_old bind_fn =
     let idx = mark + n in
     let sl = tr_slot idx in
     let bind1 = if ~bit 31 sl then (\i. if i = sl then tr_old idx else bind_fn i) else bind_fn in
     ho_undo_bind_rec n mark tr_slot tr_old bind1)`;;

let ho_undo_env_rec = new_recursive_definition num_RECURSION
 `(ho_undo_env_rec 0 (mark:num) (tr_slot:num->int32) (tr_old:num->int32) (env_fn:int32->int32) = env_fn) /\
  (ho_undo_env_rec (SUC n) mark tr_slot tr_old env_fn =
     let idx = mark + n in
     let sl = tr_slot idx in
     let env1 = if bit 31 sl then (\i. if i = word_and sl (word 2147483647) then tr_old idx else env_fn i) else env_fn in
     ho_undo_env_rec n mark tr_slot tr_old env1)`;;

let ho_bind_mem = new_definition
 `ho_bind_mem (bind_p:int64) (capbind:int32) (bind_fn:int32->int32) (s:x86state) <=>
    !i:int32. val i < val capbind ==> read (memory :> bytes32 (word_add bind_p (word (4 * val i)))) s = bind_fn i`;;

let ho_env_mem = new_definition
 `ho_env_mem (env_p:int64) (capenv:int32) (env_fn:int32->int32) (s:x86state) <=>
    !i:int32. val i < val capenv ==> read (memory :> bytes32 (word_add env_p (word (4 * val i)))) s = env_fn i`;;

let ho_trail_mem = new_definition
 `ho_trail_mem (trail_p:int64) (ntrail:num) (tr_slot:num->int32) (tr_old:num->int32) (s:x86state) <=>
    !j:num. j < ntrail
      ==> read (memory :> bytes32 (word_add trail_p (word (8 * j)))) s = tr_slot j /\
          read (memory :> bytes32 (word_add trail_p (word (8 * j + 4)))) s = tr_old j`;;
let () = ro_mem_defs := ho_bind_mem :: ho_env_mem :: ho_trail_mem :: !ro_mem_defs;;

let TCALC_X86_HO_UNDO_LOOP = prove
 (`!(rem_n:num) (pc:num) (ho:int64) (bind_p:int64) (env_p:int64) (trail_p:int64)
    (capbind:int32) (capenv:int32) (captrail:int64)
    (mark:int64) (cur:int64) (sep_mark:int32) (saved_top:int32)
    (tr_slot:num->int32) (tr_old:num->int32) (bind_fn:int32->int32) (env_fn:int32->int32)
    (stackpointer:int64) (returnaddress:int64).
     val cur - val mark = rem_n /\
     val cur <= val captrail /\
     4 * val capbind <= 2 EXP 64 /\ 4 * val capenv <= 2 EXP 64 /\ 8 * val captrail <= 2 EXP 64 /\
     (!j:num. val mark <= j /\ j < val cur
        ==> (~bit 31 (tr_slot j) ==> val (tr_slot j) < val capbind) /\
            (bit 31 (tr_slot j) ==> val (word_and (tr_slot j) (word 2147483647)) < val capenv)) /\
     nonoverlapping (word pc, 85) (ho, 456) /\
     nonoverlapping (word pc, 85) (bind_p, 4 * val capbind) /\
     nonoverlapping (word pc, 85) (env_p, 4 * val capenv) /\
     nonoverlapping (stackpointer, 8) (ho, 456) /\
     nonoverlapping (stackpointer, 8) (bind_p, 4 * val capbind) /\
     nonoverlapping (stackpointer, 8) (env_p, 4 * val capenv) /\
     nonoverlapping (ho, 456) (bind_p, 4 * val capbind) /\
     nonoverlapping (ho, 456) (env_p, 4 * val capenv) /\
     nonoverlapping (ho, 456) (trail_p, 8 * val captrail) /\
     nonoverlapping (bind_p, 4 * val capbind) (env_p, 4 * val capenv) /\
     nonoverlapping (bind_p, 4 * val capbind) (trail_p, 8 * val captrail) /\
     nonoverlapping (env_p, 4 * val capenv) (trail_p, 8 * val captrail)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_ho_undo_mc /\
                read RIP s = word (pc + 0x010) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ho /\ read RSI s = mark /\ read EDX s = saved_top /\
                read RCX s = cur /\ read R8 s = trail_p /\ read R9 s = bind_p /\ read R10 s = env_p /\
                read (memory :> bytes32 (word_add ho (word 220))) s = sep_mark /\
                ho_bind_mem bind_p capbind bind_fn s /\
                ho_env_mem env_p capenv env_fn s /\
                ho_trail_mem trail_p (val cur) tr_slot tr_old s)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read (memory :> bytes64 (word_add ho (word 112))) s = mark /\
                read (memory :> bytes32 (word_add ho (word 220))) s =
                  (if val sep_mark <= val mark then sep_mark else word_zx mark) /\
                read (memory :> bytes32 (word_add ho (word 348))) s = saved_top /\
                ho_bind_mem bind_p capbind (ho_undo_bind_rec rem_n (val mark) tr_slot tr_old bind_fn) s /\
                ho_env_mem env_p capenv (ho_undo_env_rec rem_n (val mark) tr_slot tr_old env_fn) s)
           (MAYCHANGE [RIP; RSP; RAX; RCX; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes64 (word_add ho (word 112))] ,,
            MAYCHANGE [memory :> bytes32 (word_add ho (word 220));
                       memory :> bytes32 (word_add ho (word 348))] ,,
            MAYCHANGE [memory :> bytes (bind_p, 4 * val capbind);
                       memory :> bytes (env_p, 4 * val capenv)] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ho_undo_bind_rec; ho_undo_env_rec; SOME_FLAGS; LET_DEF; LET_END_DEF] THENL [
    (* Base case: val cur <= val mark *)
    STRIP_TAC THEN
    SUBGOAL_THEN `val (cur:int64) <= val (mark:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `val (sep_mark:int32) <= val (mark:int64)` THENL [
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_UNDO_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; JBE_SIMP; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_UNDO_EXEC (3--6) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; JBE_SIMP; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_ZX_32_64] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_UNDO_EXEC (7--8) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[ho_bind_mem] THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_bind_mem] o check (fun th -> can (find_term ((=) `ho_bind_mem`)) (concl th))) THEN
           ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[ho_env_mem] THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_env_mem] o check (fun th -> can (find_term ((=) `ho_env_mem`)) (concl th))) THEN
           ASM_SIMP_TAC[] THEN NO_TAC) THEN
      SAFE_MONOTONE_MAYCHANGE_TAC;
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_UNDO_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; JBE_SIMP; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_UNDO_EXEC (3--6) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; JBE_SIMP; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_ZX_32_64] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_UNDO_EXEC (7--9) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[ho_bind_mem] THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_bind_mem] o check (fun th -> can (find_term ((=) `ho_bind_mem`)) (concl th))) THEN
           ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[ho_env_mem] THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_env_mem] o check (fun th -> can (find_term ((=) `ho_env_mem`)) (concl th))) THEN
           ASM_SIMP_TAC[] THEN NO_TAC) THEN
      SAFE_MONOTONE_MAYCHANGE_TAC
    ];
    (* Inductive step: val mark < val cur, cur1 = word_sub cur (word 1), val cur1 = val mark + rem *)
    STRIP_TAC THEN
    ABBREV_TAC `cur1:int64 = word_sub cur (word 1)` THEN
    SUBGOAL_THEN `~(val (cur:int64) <= val (mark:int64)) /\ val (cur1:int64) = val mark + rem_n /\
                  val cur1 < val cur /\ val cur1 < val (captrail:int64) /\
                  val mark <= val cur1 /\ val cur1 - val mark = rem_n` STRIP_ASSUME_TAC THENL
    [SUBGOAL_THEN `val (cur1:int64) = val (cur:int64) - 1` ASSUME_TAC THENL
     [EXPAND_TAC "cur1" THEN REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD_1] THEN
      SUBGOAL_THEN `1 <= val (cur:int64)` (fun th -> REWRITE_TAC[th]) THEN SAFE_ARITH_TAC;
      SAFE_ARITH_TAC]; ALL_TAC] THEN
    ABBREV_TAC `sl:int32 = (tr_slot:num->int32) (val (cur1:int64))` THEN
    ABBREV_TAC `ov:int32 = (tr_old:num->int32) (val (cur1:int64))` THEN
    ABBREV_TAC `bind1:int32->int32 = if ~bit 31 sl then (\i. if i = sl then ov else bind_fn i) else bind_fn` THEN
    ABBREV_TAC `env1:int32->int32 = if bit 31 sl then (\i. if i = word_and sl (word 2147483647) then ov else env_fn i) else env_fn` THEN
    ENSURES_SEQUENCE_TAC `pc + 0x010`
     `\s. bytes_loaded s (word pc) tcalc_x86_ho_undo_mc /\
          read RSP s = stackpointer /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RDI s = ho /\ read RSI s = mark /\ read EDX s = saved_top /\
          read RCX s = cur1 /\ read R8 s = trail_p /\ read R9 s = bind_p /\ read R10 s = env_p /\
          read (memory :> bytes32 (word_add ho (word 220))) s = sep_mark /\
          ho_bind_mem bind_p capbind bind1 s /\
          ho_env_mem env_p capenv env1 s /\
          ho_trail_mem trail_p (val cur1) tr_slot tr_old s` THEN
    CONJ_TAC THENL [
      ASM_CASES_TAC `bit 31 (sl:int32)` THENL [
        (* Local binding undo *)
        ABBREV_TAC `li:int32 = word_and sl (word 2147483647)` THEN
        SUBGOAL_THEN `val (li:int32) < val (capenv:int32) /\
                      val (word_zx (li:int32):int64) < val (capenv:int32)` STRIP_ASSUME_TAC THENL
        [REWRITE_TAC[VAL_WORD_ZX_32_64] THEN
         FIRST_ASSUM (MP_TAC o SPEC `val (cur1:int64)` o check (fun th -> is_forall (concl th) && fst (dest_var (fst (dest_forall (concl th)))) = "j" && can (find_term ((=) `tr_slot:num->int32`)) (concl th))) THEN
         ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ASSUME `(tr_slot:num->int32) (val (cur1:int64)) = sl`; ASSUME `word_and (sl:int32) (word 2147483647) = li`; ASSUME `bit 31 (sl:int32)`] THEN SIMP_TAC[]]; ALL_TAC] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `ho_trail_mem`)) (concl th) then
            STRIP_ASSUME_TAC (MP (SPEC `val (cur1:int64)` (REWRITE_RULE[ho_trail_mem] th)) (ASSUME `val (cur1:int64) < val (cur:int64)`))
          else fail()) THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_UNDO_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; JBE_SIMP; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_UNDO_EXEC [3] THEN
        RULE_ASSUM_TAC (fun th ->
          if can (find_term (fun t -> is_var t && fst (dest_var t) = "s3")) (concl th)
          then REWRITE_RULE[ASSUME `val (cur1:int64) = val (mark:int64) + rem_n`]
                 (REWRITE_RULE[ASSUME `word_sub cur (word 1):int64 = cur1`;
                               ASSUME `(tr_slot:num->int32) (val (cur1:int64)) = sl`;
                               ASSUME `(tr_old:num->int32) (val (cur1:int64)) = ov`] th)
          else th) THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_UNDO_EXEC (4--7) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_TESTL_BIT31] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_UNDO_EXEC [8] THEN
        RULE_ASSUM_TAC (fun th ->
          if can (find_term (fun t -> is_var t && fst (dest_var t) = "s8")) (concl th)
          then REWRITE_RULE[ASSUME `word_and (sl:int32) (word 2147483647) = li`] th
          else th) THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_UNDO_EXEC (9--10) THEN
        ENSURES_FINAL_STATE_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64]) THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (UNABBREV_TAC "bind1" THEN ASM_REWRITE_TAC[] THEN
             REWRITE_TAC[ho_bind_mem] THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_bind_mem] o check (fun th -> can (find_term ((=) `ho_bind_mem`)) (concl th))) THEN
             ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (UNABBREV_TAC "env1" THEN ASM_REWRITE_TAC[] THEN
             REWRITE_TAC[ho_env_mem] THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN BETA_TAC THEN
             ASM_CASES_TAC `i:int32 = li` THENL [
               ASM_REWRITE_TAC[];
               ASM_REWRITE_TAC[] THEN
               SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * val (i:int32))), 4)
                                            (word_add env_p (word (4 * val (li:int32))), 4)`
                 ASSUME_TAC THENL
               [MATCH_MP_TAC HO_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capenv:int32)` THEN
                ASM_REWRITE_TAC[VAL_EQ]; ALL_TAC] THEN
               PRESERVE_READ_BY_MAYCHANGE_TAC THEN
               FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_env_mem] o check (fun th -> can (find_term ((=) `ho_env_mem`)) (concl th))) THEN
               ASM_SIMP_TAC[]
             ] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[ho_trail_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_trail_mem] o check (fun th -> can (find_term ((=) `ho_trail_mem`)) (concl th))) THEN
             DISCH_THEN (MP_TAC o SPEC `j:num`) THEN (ANTS_TAC THENL [SAFE_ARITH_TAC; SIMP_TAC[]]) THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC;
        (* Frame variable binding undo *)
        SUBGOAL_THEN `val (sl:int32) < val (capbind:int32) /\
                      val (word_zx (sl:int32):int64) < val (capbind:int32)` STRIP_ASSUME_TAC THENL
        [REWRITE_TAC[VAL_WORD_ZX_32_64] THEN
         FIRST_ASSUM (MP_TAC o SPEC `val (cur1:int64)` o check (fun th -> is_forall (concl th) && fst (dest_var (fst (dest_forall (concl th)))) = "j" && can (find_term ((=) `tr_slot:num->int32`)) (concl th))) THEN
         ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ASSUME `(tr_slot:num->int32) (val (cur1:int64)) = sl`; ASSUME `~bit 31 (sl:int32)`] THEN SIMP_TAC[]]; ALL_TAC] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `ho_trail_mem`)) (concl th) then
            STRIP_ASSUME_TAC (MP (SPEC `val (cur1:int64)` (REWRITE_RULE[ho_trail_mem] th)) (ASSUME `val (cur1:int64) < val (cur:int64)`))
          else fail()) THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_UNDO_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; JBE_SIMP; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_UNDO_EXEC [3] THEN
        RULE_ASSUM_TAC (fun th ->
          if can (find_term (fun t -> is_var t && fst (dest_var t) = "s3")) (concl th)
          then REWRITE_RULE[ASSUME `val (cur1:int64) = val (mark:int64) + rem_n`]
                 (REWRITE_RULE[ASSUME `word_sub cur (word 1):int64 = cur1`;
                               ASSUME `(tr_slot:num->int32) (val (cur1:int64)) = sl`;
                               ASSUME `(tr_old:num->int32) (val (cur1:int64)) = ov`] th)
          else th) THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_UNDO_EXEC (4--7) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_TESTL_BIT31] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_UNDO_EXEC (8--9) THEN
        ENSURES_FINAL_STATE_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64]) THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (UNABBREV_TAC "bind1" THEN ASM_REWRITE_TAC[] THEN
             REWRITE_TAC[ho_bind_mem] THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN BETA_TAC THEN
             ASM_CASES_TAC `i:int32 = sl` THENL [
               ASM_REWRITE_TAC[];
               ASM_REWRITE_TAC[] THEN
               SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * val (i:int32))), 4)
                                            (word_add bind_p (word (4 * val (sl:int32))), 4)`
                 ASSUME_TAC THENL
               [MATCH_MP_TAC HO_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capbind:int32)` THEN
                ASM_REWRITE_TAC[VAL_EQ]; ALL_TAC] THEN
               PRESERVE_READ_BY_MAYCHANGE_TAC THEN
               FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_bind_mem] o check (fun th -> can (find_term ((=) `ho_bind_mem`)) (concl th))) THEN
               ASM_SIMP_TAC[]
             ] THEN NO_TAC) THEN
        TRY (UNABBREV_TAC "env1" THEN ASM_REWRITE_TAC[] THEN
             REWRITE_TAC[ho_env_mem] THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_env_mem] o check (fun th -> can (find_term ((=) `ho_env_mem`)) (concl th))) THEN
             ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[ho_trail_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_trail_mem] o check (fun th -> can (find_term ((=) `ho_trail_mem`)) (concl th))) THEN
             DISCH_THEN (MP_TAC o SPEC `j:num`) THEN (ANTS_TAC THENL [SAFE_ARITH_TAC; SIMP_TAC[]]) THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC
      ];
      (* IH on rem, cur1, bind1, env1 *)
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`pc:num`; `ho:int64`; `bind_p:int64`; `env_p:int64`; `trail_p:int64`;
         `capbind:int32`; `capenv:int32`; `captrail:int64`;
         `mark:int64`; `cur1:int64`; `sep_mark:int32`; `saved_top:int32`;
         `tr_slot:num->int32`; `tr_old:num->int32`; `bind1:int32->int32`; `env1:int32->int32`;
         `stackpointer:int64`; `returnaddress:int64`]) THEN
      ANTS_TAC THENL [
        ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
        X_GEN_TAC `j:num` THEN STRIP_TAC THEN
        FIRST_ASSUM (MP_TAC o SPEC `j:num` o check (fun th -> is_forall (concl th) && fst (dest_var (fst (dest_forall (concl th)))) = "j" && can (find_term ((=) `tr_slot:num->int32`)) (concl th))) THEN
        ANTS_TAC THENL [SAFE_ARITH_TAC; SIMP_TAC[]];
        REWRITE_TAC[GSYM (ASSUME `val (cur1:int64) = val (mark:int64) + rem_n`)] THEN
        ASM_REWRITE_TAC[SOME_FLAGS] THEN IH_ENSURES_TAC
      ]
    ]
  ]);;

let TCALC_X86_HO_UNDO_CORRECT = prove
 (`!(pc:num) (ho:int64) (bind_p:int64) (env_p:int64) (trail_p:int64)
    (capbind:int32) (capenv:int32) (captrail:int64)
    (mark:int64) (ntrail:int64) (sep_mark:int32) (saved_top:int32)
    (tr_slot:num->int32) (tr_old:num->int32) (bind_fn:int32->int32) (env_fn:int32->int32)
    (stackpointer:int64) (returnaddress:int64).
     val ntrail <= val captrail /\
     4 * val capbind <= 2 EXP 64 /\ 4 * val capenv <= 2 EXP 64 /\ 8 * val captrail <= 2 EXP 64 /\
     (!j:num. val mark <= j /\ j < val ntrail
        ==> (~bit 31 (tr_slot j) ==> val (tr_slot j) < val capbind) /\
            (bit 31 (tr_slot j) ==> val (word_and (tr_slot j) (word 2147483647)) < val capenv)) /\
     nonoverlapping (word pc, 85) (ho, 456) /\
     nonoverlapping (word pc, 85) (bind_p, 4 * val capbind) /\
     nonoverlapping (word pc, 85) (env_p, 4 * val capenv) /\
     nonoverlapping (stackpointer, 8) (ho, 456) /\
     nonoverlapping (stackpointer, 8) (bind_p, 4 * val capbind) /\
     nonoverlapping (stackpointer, 8) (env_p, 4 * val capenv) /\
     nonoverlapping (ho, 456) (bind_p, 4 * val capbind) /\
     nonoverlapping (ho, 456) (env_p, 4 * val capenv) /\
     nonoverlapping (ho, 456) (trail_p, 8 * val captrail) /\
     nonoverlapping (bind_p, 4 * val capbind) (env_p, 4 * val capenv) /\
     nonoverlapping (bind_p, 4 * val capbind) (trail_p, 8 * val captrail) /\
     nonoverlapping (env_p, 4 * val capenv) (trail_p, 8 * val captrail)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_ho_undo_mc /\
                read RIP s = word pc /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ho /\ read RSI s = mark /\ read EDX s = saved_top /\
                read (memory :> bytes64 (word_add ho (word 16))) s = bind_p /\
                read (memory :> bytes64 (word_add ho (word 24))) s = env_p /\
                read (memory :> bytes64 (word_add ho (word 32))) s = trail_p /\
                read (memory :> bytes64 (word_add ho (word 112))) s = ntrail /\
                read (memory :> bytes32 (word_add ho (word 220))) s = sep_mark /\
                ho_bind_mem bind_p capbind bind_fn s /\
                ho_env_mem env_p capenv env_fn s /\
                ho_trail_mem trail_p (val ntrail) tr_slot tr_old s)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read (memory :> bytes64 (word_add ho (word 112))) s = mark /\
                read (memory :> bytes32 (word_add ho (word 220))) s =
                  (if val sep_mark <= val mark then sep_mark else word_zx mark) /\
                read (memory :> bytes32 (word_add ho (word 348))) s = saved_top /\
                ho_bind_mem bind_p capbind (ho_undo_bind_rec (val ntrail - val mark) (val mark) tr_slot tr_old bind_fn) s /\
                ho_env_mem env_p capenv (ho_undo_env_rec (val ntrail - val mark) (val mark) tr_slot tr_old env_fn) s)
           (MAYCHANGE [RIP; RSP; RAX; RCX; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes64 (word_add ho (word 112))] ,,
            MAYCHANGE [memory :> bytes32 (word_add ho (word 220));
                       memory :> bytes32 (word_add ho (word 348))] ,,
            MAYCHANGE [memory :> bytes (bind_p, 4 * val capbind);
                       memory :> bytes (env_p, 4 * val capenv)] ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x010`
   `\s. bytes_loaded s (word pc) tcalc_x86_ho_undo_mc /\
        read RSP s = stackpointer /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read RDI s = ho /\ read RSI s = mark /\ read EDX s = saved_top /\
        read RCX s = ntrail /\ read R8 s = trail_p /\ read R9 s = bind_p /\ read R10 s = env_p /\
        read (memory :> bytes32 (word_add ho (word 220))) s = sep_mark /\
        ho_bind_mem bind_p capbind bind_fn s /\
        ho_env_mem env_p capenv env_fn s /\
        ho_trail_mem trail_p (val ntrail) tr_slot tr_old s` THEN
  CONJ_TAC THENL [
    ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_UNDO_EXEC (1--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `read memory s4 = read memory s0`
      (fun th -> ASSUME_TAC th THEN
                 PURE_REWRITE_TAC[ho_bind_mem; READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[GSYM ho_bind_mem] THEN
                 PURE_REWRITE_TAC[ho_env_mem; READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[GSYM ho_env_mem] THEN
                 PURE_REWRITE_TAC[ho_trail_mem; READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[GSYM ho_trail_mem]) THENL
    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN SAFE_MONOTONE_MAYCHANGE_TAC];
    MP_TAC (SPECL
      [`val (ntrail:int64) - val (mark:int64)`; `pc:num`; `ho:int64`;
       `bind_p:int64`; `env_p:int64`; `trail_p:int64`;
       `capbind:int32`; `capenv:int32`; `captrail:int64`;
       `mark:int64`; `ntrail:int64`; `sep_mark:int32`; `saved_top:int32`;
       `tr_slot:num->int32`; `tr_old:num->int32`; `bind_fn:int32->int32`; `env_fn:int32->int32`;
       `stackpointer:int64`; `returnaddress:int64`] TCALC_X86_HO_UNDO_LOOP) THEN
    ASM_REWRITE_TAC[SOME_FLAGS] THEN IH_ENSURES_TAC
  ]);;

(* ========================================================================= *)
(* Slice 2: .Lho_fuel_tick [0x0055 .. 0x0084) (47 bytes)                     *)
(* ========================================================================= *)

let tcalc_x86_ho_fuel_tick_mc =
  assert_elf_slice "tcalc_x86_ho_fuel_tick_mc" tcalc_x86_core_object 0x0055
[
  0x83; 0xbf; 0xb0; 0x00; 0x00; 0x00; 0x00; (* 0x0055 (+0x000): cmpl   $0x0,0xb0(%rdi) *)
  0x74; 0x16;                               (* 0x005c (+0x007): je     0x0074 (+0x01f) *)
  0x48; 0x8b; 0x87; 0x90; 0x00; 0x00; 0x00; (* 0x005e (+0x009): mov    0x90(%rdi),%rax *)
  0x48; 0x85; 0xc0;                         (* 0x0065 (+0x010): test   %rax,%rax *)
  0x74; 0x12;                               (* 0x0068 (+0x013): je     0x007c (+0x027) *)
  0x48; 0xff; 0xc8;                         (* 0x006a (+0x015): dec    %rax *)
  0x48; 0x89; 0x87; 0x90; 0x00; 0x00; 0x00; (* 0x006d (+0x018): mov    %rax,0x90(%rdi) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00; (* 0x0074 (+0x01f): mov    $0x1,%rax *)
  0xc3;                                     (* 0x007b (+0x026): ret *)
  0x48; 0xc7; 0xc0; 0xfe; 0xff; 0xff; 0xff; (* 0x007c (+0x027): mov    $-2,%rax *)
  0xc3                                      (* 0x0083 (+0x02e): ret *)
];;

let TCALC_X86_HO_FUEL_TICK_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_fuel_tick_mc;;
let BYTES_LOADED_HO_FUEL_TICK = prove_ho_slice_loaded 0x0055 tcalc_x86_ho_fuel_tick_mc;;

let TCALC_X86_HO_FUEL_TICK_CORRECT = prove
 (`!pc ho fuel_en fuel stackpointer returnaddress.
     nonoverlapping (word (pc + 0x0055), 47) (word_add ho (word 144), 8) /\
     nonoverlapping (stackpointer, 8) (word_add ho (word 144), 8)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0055)) tcalc_x86_ho_fuel_tick_mc /\
                read RIP s = word (pc + 0x0055) /\
                read RDI s = ho /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes32 (word_add ho (word 176))) s = fuel_en /\
                read (memory :> bytes64 (word_add ho (word 144))) s = fuel)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = (if ~(fuel_en = word 0) /\ fuel = word 0 then word 0xfffffffffffffffe else word 1) /\
                read (memory :> bytes64 (word_add ho (word 144))) s =
                  (if ~(fuel_en = word 0) /\ ~(fuel = word 0) then word_sub fuel (word 1) else fuel))
           (MAYCHANGE [RIP; RSP; RAX] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_add ho (word 144), 8)] ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `fuel_en:int32 = word 0` THENL [
    ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_ft = pc + 0x0055` THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_FUEL_TICK_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_FUEL_TICK_EXEC (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY SAFE_MONOTONE_MAYCHANGE_TAC;
    ASM_CASES_TAC `fuel:int64 = word 0` THENL [
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
      ABBREV_TAC `pc_ft = pc + 0x0055` THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_FUEL_TICK_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_FUEL_TICK_EXEC (3--5) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_FUEL_TICK_EXEC (6--7) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY SAFE_MONOTONE_MAYCHANGE_TAC;
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
      ABBREV_TAC `pc_ft = pc + 0x0055` THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_FUEL_TICK_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_FUEL_TICK_EXEC (3--5) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_FUEL_TICK_EXEC (6--9) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY SAFE_MONOTONE_MAYCHANGE_TAC
    ]
  ]);;

let TCALC_X86_HO_FUEL_TICK_NOCHANGE = prove
 (`!pc ho fuel_en fuel stackpointer returnaddress.
     (fuel_en = word 0 \/ fuel = word 0)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0055)) tcalc_x86_ho_fuel_tick_mc /\
                read RIP s = word (pc + 0x0055) /\
                read RDI s = ho /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes32 (word_add ho (word 176))) s = fuel_en /\
                read (memory :> bytes64 (word_add ho (word 144))) s = fuel)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = (if ~(fuel_en = word 0) /\ fuel = word 0 then word 0xfffffffffffffffe else word 1))
           (MAYCHANGE [RIP; RSP; RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THENL [
    ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_ft = pc + 0x0055` THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_FUEL_TICK_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_FUEL_TICK_EXEC (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY SAFE_MONOTONE_MAYCHANGE_TAC;
    ASM_CASES_TAC `fuel_en:int32 = word 0` THENL [
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
      ABBREV_TAC `pc_ft = pc + 0x0055` THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_FUEL_TICK_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_FUEL_TICK_EXEC (3--4) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY SAFE_MONOTONE_MAYCHANGE_TAC;
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
      ABBREV_TAC `pc_ft = pc + 0x0055` THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_FUEL_TICK_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_FUEL_TICK_EXEC (3--5) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_FUEL_TICK_EXEC (6--7) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY SAFE_MONOTONE_MAYCHANGE_TAC
    ]
  ]);;

(* ========================================================================= *)
(* Slice 3: .Lho_var_level [0x0084 .. 0x00e2) (94 bytes)                     *)
(* ========================================================================= *)

let tcalc_x86_ho_var_level_mc =
  assert_elf_slice "tcalc_x86_ho_var_level_mc" tcalc_x86_core_object 0x0084
[
  0x89; 0xf0;                               (* 0x0084 (+0x000): mov    %esi,%eax *)
  0x48; 0x8d; 0x04; 0x80;                   (* 0x0086 (+0x002): lea    (%rax,%rax,4),%rax *)
  0x48; 0xc1; 0xe0; 0x03;                   (* 0x008a (+0x006): shl    $0x3,%rax *)
  0x48; 0x03; 0x07;                         (* 0x008e (+0x00a): add    (%rdi),%rax *)
  0x0f; 0xb6; 0x08;                         (* 0x0091 (+0x00d): movzbl (%rax),%ecx *)
  0x48; 0x8b; 0x50; 0x18;                   (* 0x0094 (+0x010): mov    0x18(%rax),%rdx *)
  0x83; 0xf9; 0x03;                         (* 0x0098 (+0x014): cmp    $0x3,%ecx *)
  0x74; 0x08;                               (* 0x009b (+0x017): je     0x00a5 (+0x021) *)
  0x83; 0xf9; 0x04;                         (* 0x009d (+0x019): cmp    $0x4,%ecx *)
  0x74; 0x20;                               (* 0x00a0 (+0x01c): je     0x00c2 (+0x03e) *)
  0x31; 0xc0;                               (* 0x00a2 (+0x01e): xor    %eax,%eax *)
  0xc3;                                     (* 0x00a4 (+0x020): ret *)
  0x4c; 0x8b; 0x87; 0x28; 0x01; 0x00; 0x00; (* 0x00a5 (+0x021): mov    0x128(%rdi),%r8 *)
  0x4d; 0x85; 0xc0;                         (* 0x00ac (+0x028): test   %r8,%r8 *)
  0x74; 0x2e;                               (* 0x00af (+0x02b): je     0x00df (+0x05b) *)
  0x44; 0x8b; 0x8f; 0xa0; 0x00; 0x00; 0x00; (* 0x00b1 (+0x02d): mov    0xa0(%rdi),%r9d *)
  0x4c; 0x39; 0xca;                         (* 0x00b8 (+0x034): cmp    %r9,%rdx *)
  0x73; 0x22;                               (* 0x00bb (+0x037): jae    0x00df (+0x05b) *)
  0x41; 0x8b; 0x04; 0x90;                   (* 0x00bd (+0x039): mov    (%r8,%rdx,4),%eax *)
  0xc3;                                     (* 0x00c1 (+0x03d): ret *)
  0x4c; 0x8b; 0x87; 0x30; 0x01; 0x00; 0x00; (* 0x00c2 (+0x03e): mov    0x130(%rdi),%r8 *)
  0x4d; 0x85; 0xc0;                         (* 0x00c9 (+0x045): test   %r8,%r8 *)
  0x74; 0x11;                               (* 0x00cc (+0x048): je     0x00df (+0x05b) *)
  0x44; 0x8b; 0x8f; 0xa4; 0x00; 0x00; 0x00; (* 0x00ce (+0x04a): mov    0xa4(%rdi),%r9d *)
  0x4c; 0x39; 0xca;                         (* 0x00d5 (+0x051): cmp    %r9,%rdx *)
  0x73; 0x05;                               (* 0x00d8 (+0x054): jae    0x00df (+0x05b) *)
  0x41; 0x8b; 0x04; 0x90;                   (* 0x00da (+0x056): mov    (%r8,%rdx,4),%eax *)
  0xc3;                                     (* 0x00de (+0x05a): ret *)
  0x31; 0xc0;                               (* 0x00df (+0x05b): xor    %eax,%eax *)
  0xc3                                      (* 0x00e1 (+0x05d): ret *)
];;

let TCALC_X86_HO_VAR_LEVEL_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_var_level_mc;;
let BYTES_LOADED_HO_VAR_LEVEL = prove_ho_slice_loaded 0x0084 tcalc_x86_ho_var_level_mc;;

let ho_var_level_spec = new_definition
 `ho_var_level_spec (nk:byte) (nv:int64)
                    (var_lvl_p:int64) (capbind:int32) (vl_fn:int64->int32)
                    (loc_lvl_p:int64) (capenv:int32) (ll_fn:int64->int32) : int32 =
    if nk = word 3 then
      if ~(var_lvl_p = word 0) /\ val nv < val capbind then vl_fn nv else word 0
    else if nk = word 4 then
      if ~(loc_lvl_p = word 0) /\ val nv < val capenv then ll_fn nv else word 0
    else word 0`;;

let TCALC_X86_HO_VAR_LEVEL_CORRECT = prove
 (`!pc ho nodes t nk nv var_lvl_p capbind vl_fn loc_lvl_p capenv ll_fn stackpointer returnaddress.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x0084)) tcalc_x86_ho_var_level_mc /\
            read RIP s = word (pc + 0x0084) /\
            read RSP s = stackpointer /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RDI s = ho /\ read ESI s = t /\
            read (memory :> bytes64 ho) s = nodes /\
            read (memory :> bytes8 (word_add nodes (word (40 * val t)))) s = nk /\
            read (memory :> bytes64 (word_add (word_add nodes (word (40 * val t))) (word 24))) s = nv /\
            read (memory :> bytes64 (word_add ho (word 296))) s = var_lvl_p /\
            read (memory :> bytes32 (word_add ho (word 160))) s = capbind /\
            read (memory :> bytes64 (word_add ho (word 304))) s = loc_lvl_p /\
            read (memory :> bytes32 (word_add ho (word 164))) s = capenv /\
            (~(var_lvl_p = word 0) /\ val nv < val capbind
             ==> read (memory :> bytes32 (word_add var_lvl_p (word (4 * val nv)))) s = vl_fn nv) /\
            (~(loc_lvl_p = word 0) /\ val nv < val capenv
             ==> read (memory :> bytes32 (word_add loc_lvl_p (word (4 * val nv)))) s = ll_fn nv))
       (\s. read RIP s = returnaddress /\
            read RSP s = word_add stackpointer (word 8) /\
            read RAX s = word_zx (ho_var_level_spec nk nv var_lvl_p capbind vl_fn loc_lvl_p capenv ll_fn))
       (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; R8; R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ho_var_level_spec; SOME_FLAGS] THEN
  ASM_CASES_TAC `nk:byte = word 3` THENL [
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `var_lvl_p:int64 = word 0` THENL [
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_vl = pc + 0x0084` THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (1--4) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (5--8) THEN
      RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `3 < 256`] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (9--11) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (12--13) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_0];
      ASM_CASES_TAC `val (nv:int64) < val (capbind:int32)` THENL [
        ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_vl = pc + 0x0084` THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (1--4) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (5--8) THEN
        RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `3 < 256`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (9--11) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (12--14) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64; GSYM NOT_LT] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (15--16) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_vl = pc + 0x0084` THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (1--4) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (5--8) THEN
        RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `3 < 256`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (9--11) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (12--14) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64; ARITH_RULE `b <= a <=> ~(a < b)`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (15--16) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_0]
      ]
    ];
    ASM_CASES_TAC `nk:byte = word 4` THENL [
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `loc_lvl_p:int64 = word 0` THENL [
        ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_vl = pc + 0x0084` THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (1--4) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (5--8) THEN
        RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `3 < 256`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (9--10) THEN
        RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `4 < 256`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (11--13) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (14--15) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_0];
        ASM_CASES_TAC `val (nv:int64) < val (capenv:int32)` THENL [
          ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_vl = pc + 0x0084` THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (1--4) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (5--8) THEN
          RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `3 < 256`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (9--10) THEN
          RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `4 < 256`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (11--13) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (14--16) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64; GSYM NOT_LT] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (17--18) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_vl = pc + 0x0084` THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (1--4) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (5--8) THEN
          RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `3 < 256`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (9--10) THEN
          RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `4 < 256`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (11--13) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (14--16) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64; ARITH_RULE `b <= a <=> ~(a < b)`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (17--18) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_0]
        ]
      ];
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_vl = pc + 0x0084` THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (1--4) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (5--8) THEN
      RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `3 < 256`] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (9--10) THEN
      RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `4 < 256`] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_VAR_LEVEL_EXEC (11--12) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_0]
    ]
  ]);;

(* ========================================================================= *)
(* Slice 4: .Lho_name_level [0x00e2 .. 0x0101) (31 bytes)                    *)
(* ========================================================================= *)

let tcalc_x86_ho_name_level_mc =
  assert_elf_slice "tcalc_x86_ho_name_level_mc" tcalc_x86_core_object 0x00e2
[
  0x4c; 0x8b; 0x87; 0x38; 0x01; 0x00; 0x00; (* 0x00e2 (+0x000): mov    0x138(%rdi),%r8 *)
  0x4d; 0x85; 0xc0;                         (* 0x00e9 (+0x007): test   %r8,%r8 *)
  0x74; 0x10;                               (* 0x00ec (+0x00a): je     0x00fe (+0x01c) *)
  0x8b; 0x8f; 0x58; 0x01; 0x00; 0x00;       (* 0x00ee (+0x00c): mov    0x158(%rdi),%ecx *)
  0x48; 0x39; 0xce;                         (* 0x00f4 (+0x012): cmp    %rcx,%rsi *)
  0x73; 0x05;                               (* 0x00f7 (+0x015): jae    0x00fe (+0x01c) *)
  0x41; 0x8b; 0x04; 0xb0;                   (* 0x00f9 (+0x017): mov    (%r8,%rsi,4),%eax *)
  0xc3;                                     (* 0x00fd (+0x01b): ret *)
  0x31; 0xc0;                               (* 0x00fe (+0x01c): xor    %eax,%eax *)
  0xc3                                      (* 0x0100 (+0x01e): ret *)
];;

let TCALC_X86_HO_NAME_LEVEL_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_name_level_mc;;
let BYTES_LOADED_HO_NAME_LEVEL = prove_ho_slice_loaded 0x00e2 tcalc_x86_ho_name_level_mc;;

let TCALC_X86_HO_NAME_LEVEL_CORRECT = prove
 (`!pc ho name_lvl_p capnames idx nl_fn stackpointer returnaddress.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x00e2)) tcalc_x86_ho_name_level_mc /\
            read RIP s = word (pc + 0x00e2) /\
            read RSP s = stackpointer /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RDI s = ho /\ read RSI s = idx /\
            read (memory :> bytes64 (word_add ho (word 312))) s = name_lvl_p /\
            read (memory :> bytes32 (word_add ho (word 344))) s = capnames /\
            (~(name_lvl_p = word 0) /\ val idx < val capnames
             ==> read (memory :> bytes32 (word_add name_lvl_p (word (4 * val idx)))) s = nl_fn idx))
       (\s. read RIP s = returnaddress /\
            read RSP s = word_add stackpointer (word 8) /\
            read RAX s = word_zx (if ~(name_lvl_p = word 0) /\ val idx < val capnames then nl_fn idx else word 0))
       (MAYCHANGE [RIP; RSP; RAX; RCX; R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ASM_CASES_TAC `name_lvl_p:int64 = word 0` THENL [
    ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_nl = pc + 0x00e2` THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_NAME_LEVEL_EXEC (1--3) THEN
    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_NAME_LEVEL_EXEC (4--5) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_0];
    ASM_CASES_TAC `val (idx:int64) < val (capnames:int32)` THENL [
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_nl = pc + 0x00e2` THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_NAME_LEVEL_EXEC (1--3) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_NAME_LEVEL_EXEC (4--6) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64; GSYM NOT_LT] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_NAME_LEVEL_EXEC (7--8) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_nl = pc + 0x00e2` THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_NAME_LEVEL_EXEC (1--3) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_NAME_LEVEL_EXEC (4--6) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64; ARITH_RULE `b <= a <=> ~(a < b)`] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_NAME_LEVEL_EXEC (7--8) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_0]
    ]
  ]);;

(* ========================================================================= *)
(* Slice 5: .Lho_is_apply [0x0101 .. 0x011e) (29 bytes)                      *)
(* ========================================================================= *)

let tcalc_x86_ho_is_apply_mc =
  assert_elf_slice "tcalc_x86_ho_is_apply_mc" tcalc_x86_core_object 0x0101
[
  0x48; 0x3b; 0xb7; 0x50; 0x01; 0x00; 0x00; (* 0x0101 (+0x000): cmp    0x150(%rdi),%rsi *)
  0x73; 0x11;                               (* 0x0108 (+0x007): jae    0x011b (+0x01a) *)
  0x48; 0x8b; 0x87; 0x48; 0x01; 0x00; 0x00; (* 0x010a (+0x009): mov    0x148(%rdi),%rax *)
  0x48; 0x85; 0xc0;                         (* 0x0111 (+0x010): test   %rax,%rax *)
  0x74; 0x05;                               (* 0x0114 (+0x013): je     0x011b (+0x01a) *)
  0x0f; 0xb6; 0x04; 0x30;                   (* 0x0116 (+0x015): movzbl (%rax,%rsi,1),%eax *)
  0xc3;                                     (* 0x011a (+0x019): ret *)
  0x31; 0xc0;                               (* 0x011b (+0x01a): xor    %eax,%eax *)
  0xc3                                      (* 0x011d (+0x01c): ret *)
];;

let TCALC_X86_HO_IS_APPLY_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_is_apply_mc;;
let BYTES_LOADED_HO_IS_APPLY = prove_ho_slice_loaded 0x0101 tcalc_x86_ho_is_apply_mc;;

let TCALC_X86_HO_IS_APPLY_CORRECT = prove
 (`!pc ho is_app_p nsyms sym ia_fn stackpointer returnaddress.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x0101)) tcalc_x86_ho_is_apply_mc /\
            read RIP s = word (pc + 0x0101) /\
            read RSP s = stackpointer /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RDI s = ho /\ read RSI s = sym /\
            read (memory :> bytes64 (word_add ho (word 328))) s = is_app_p /\
            read (memory :> bytes64 (word_add ho (word 336))) s = nsyms /\
            (val sym < val nsyms /\ ~(is_app_p = word 0)
             ==> read (memory :> bytes8 (word_add is_app_p sym)) s = ia_fn sym))
       (\s. read RIP s = returnaddress /\
            read RSP s = word_add stackpointer (word 8) /\
            read RAX s = word_zx (if val sym < val nsyms /\ ~(is_app_p = word 0) then ia_fn sym else word 0))
       (MAYCHANGE [RIP; RSP; RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ASM_CASES_TAC `val (sym:int64) < val (nsyms:int64)` THENL [
    ASM_CASES_TAC `is_app_p:int64 = word 0` THENL [
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_ia = pc + 0x0101` THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_IS_APPLY_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_IS_APPLY_EXEC (3--5) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_IS_APPLY_EXEC (6--7) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_0];
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_ia = pc + 0x0101` THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_IS_APPLY_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_IS_APPLY_EXEC (3--5) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
      SUBGOAL_THEN `read (memory :> bytes8 (word_add is_app_p (word (1 * val (sym:int64))))) s5 = ia_fn sym` ASSUME_TAC THENL
      [ASM_REWRITE_TAC[WORD_1_MUL_VAL]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_IS_APPLY_EXEC (6--7) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_8_32_64; WORD_VAL]
    ];
    ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_ia = pc + 0x0101` THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_IS_APPLY_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[CMP64_CF_EQ; ARITH_RULE `b <= a <=> ~(a < b)`] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_IS_APPLY_EXEC (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_0]
  ]);;

(* ========================================================================= *)
(* Slice 6: .Lho_bind_node [0x011e .. 0x019e) (128 bytes)                    *)
(* ========================================================================= *)

let tcalc_x86_ho_bind_node_mc =
  assert_elf_slice "tcalc_x86_ho_bind_node_mc" tcalc_x86_core_object 0x011e
[
  0x48; 0x8b; 0x4f; 0x70;                   (* 0x011e (+0x000): mov    0x70(%rdi),%rcx *)
  0x48; 0x3b; 0x4f; 0x78;                   (* 0x0122 (+0x004): cmp    0x78(%rdi),%rcx *)
  0x73; 0x6e;                               (* 0x0126 (+0x008): jae    0x0196 (+0x078) *)
  0x89; 0xf0;                               (* 0x0128 (+0x00a): mov    %esi,%eax *)
  0x48; 0x8d; 0x04; 0x80;                   (* 0x012a (+0x00c): lea    (%rax,%rax,4),%rax *)
  0x48; 0xc1; 0xe0; 0x03;                   (* 0x012e (+0x010): shl    $0x3,%rax *)
  0x48; 0x03; 0x07;                         (* 0x0132 (+0x014): add    (%rdi),%rax *)
  0x44; 0x0f; 0xb6; 0x00;                   (* 0x0135 (+0x017): movzbl (%rax),%r8d *)
  0x44; 0x8b; 0x48; 0x18;                   (* 0x0139 (+0x01b): mov    0x18(%rax),%r9d *)
  0x4c; 0x8b; 0x57; 0x20;                   (* 0x013d (+0x01f): mov    0x20(%rdi),%r10 *)
  0x41; 0x83; 0xf8; 0x03;                   (* 0x0141 (+0x023): cmp    $0x3,%r8d *)
  0x74; 0x2b;                               (* 0x0145 (+0x027): je     0x0172 (+0x054) *)
  0x4c; 0x8b; 0x5f; 0x18;                   (* 0x0147 (+0x029): mov    0x18(%rdi),%r11 *)
  0x43; 0x8b; 0x04; 0x8b;                   (* 0x014b (+0x02d): mov    (%r11,%r9,4),%eax *)
  0x43; 0x89; 0x14; 0x8b;                   (* 0x014f (+0x031): mov    %edx,(%r11,%r9,4) *)
  0x41; 0x81; 0xc9; 0x00; 0x00; 0x00; 0x80; (* 0x0153 (+0x035): or     $0x80000000,%r9d *)
  0x45; 0x89; 0x0c; 0xca;                   (* 0x015a (+0x03c): mov    %r9d,(%r10,%rcx,8) *)
  0x41; 0x89; 0x44; 0xca; 0x04;             (* 0x015e (+0x040): mov    %eax,0x4(%r10,%rcx,8) *)
  0x48; 0xff; 0xc1;                         (* 0x0163 (+0x045): inc    %rcx *)
  0x48; 0x89; 0x4f; 0x70;                   (* 0x0166 (+0x048): mov    %rcx,0x70(%rdi) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00; (* 0x016a (+0x04c): mov    $0x1,%rax *)
  0xc3;                                     (* 0x0171 (+0x053): ret *)
  0x4c; 0x8b; 0x5f; 0x10;                   (* 0x0172 (+0x054): mov    0x10(%rdi),%r11 *)
  0x43; 0x8b; 0x04; 0x8b;                   (* 0x0176 (+0x058): mov    (%r11,%r9,4),%eax *)
  0x43; 0x89; 0x14; 0x8b;                   (* 0x017a (+0x05c): mov    %edx,(%r11,%r9,4) *)
  0x45; 0x89; 0x0c; 0xca;                   (* 0x017e (+0x060): mov    %r9d,(%r10,%rcx,8) *)
  0x41; 0x89; 0x44; 0xca; 0x04;             (* 0x0182 (+0x064): mov    %eax,0x4(%r10,%rcx,8) *)
  0x48; 0xff; 0xc1;                         (* 0x0187 (+0x069): inc    %rcx *)
  0x48; 0x89; 0x4f; 0x70;                   (* 0x018a (+0x06c): mov    %rcx,0x70(%rdi) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00; (* 0x018e (+0x070): mov    $0x1,%rax *)
  0xc3;                                     (* 0x0195 (+0x077): ret *)
  0x48; 0xc7; 0xc0; 0xfc; 0xff; 0xff; 0xff; (* 0x0196 (+0x078): mov    $-4,%rax *)
  0xc3                                      (* 0x019d (+0x07f): ret *)
];;

let TCALC_X86_HO_BIND_NODE_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_bind_node_mc;;
let BYTES_LOADED_HO_BIND_NODE = prove_ho_slice_loaded 0x011e tcalc_x86_ho_bind_node_mc;;

let TCALC_X86_HO_BIND_NODE_CORRECT = prove
 (`!pc ho nodes bind_p env_p trail_p capbind capenv captrail ntrail
    vterm valterm nk vidx bind_fn env_fn tr_slot tr_old stackpointer returnaddress.
     4 * val capbind <= 2 EXP 64 /\ 4 * val capenv <= 2 EXP 64 /\ 8 * val captrail <= 2 EXP 64 /\
     (nk = word 3 ==> val vidx < val capbind) /\
     (~(nk = word 3) ==> val vidx < val capenv) /\
     nonoverlapping (word (pc + 0x011e), 128) (ho, 456) /\
     nonoverlapping (word (pc + 0x011e), 128) (bind_p, 4 * val capbind) /\
     nonoverlapping (word (pc + 0x011e), 128) (env_p, 4 * val capenv) /\
     nonoverlapping (word (pc + 0x011e), 128) (trail_p, 8 * val captrail) /\
     nonoverlapping (stackpointer, 8) (ho, 456) /\
     nonoverlapping (stackpointer, 8) (bind_p, 4 * val capbind) /\
     nonoverlapping (stackpointer, 8) (env_p, 4 * val capenv) /\
     nonoverlapping (stackpointer, 8) (trail_p, 8 * val captrail) /\
     nonoverlapping (ho, 456) (bind_p, 4 * val capbind) /\
     nonoverlapping (ho, 456) (env_p, 4 * val capenv) /\
     nonoverlapping (ho, 456) (trail_p, 8 * val captrail) /\
     nonoverlapping (bind_p, 4 * val capbind) (env_p, 4 * val capenv) /\
     nonoverlapping (bind_p, 4 * val capbind) (trail_p, 8 * val captrail) /\
     nonoverlapping (env_p, 4 * val capenv) (trail_p, 8 * val captrail)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x011e)) tcalc_x86_ho_bind_node_mc /\
                read RIP s = word (pc + 0x011e) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ho /\ read ESI s = vterm /\ read EDX s = valterm /\
                read (memory :> bytes64 ho) s = nodes /\
                read (memory :> bytes64 (word_add ho (word 16))) s = bind_p /\
                read (memory :> bytes64 (word_add ho (word 24))) s = env_p /\
                read (memory :> bytes64 (word_add ho (word 32))) s = trail_p /\
                read (memory :> bytes64 (word_add ho (word 112))) s = ntrail /\
                read (memory :> bytes64 (word_add ho (word 120))) s = captrail /\
                read (memory :> bytes8 (word_add nodes (word (40 * val vterm)))) s = nk /\
                read (memory :> bytes32 (word_add (word_add nodes (word (40 * val vterm))) (word 24))) s = vidx /\
                ho_bind_mem bind_p capbind bind_fn s /\
                ho_env_mem env_p capenv env_fn s /\
                ho_trail_mem trail_p (val ntrail) tr_slot tr_old s)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                if val captrail <= val ntrail then
                  read RAX s = word 0xfffffffffffffffc /\
                  read (memory :> bytes64 (word_add ho (word 112))) s = ntrail /\
                  ho_bind_mem bind_p capbind bind_fn s /\
                  ho_env_mem env_p capenv env_fn s /\
                  ho_trail_mem trail_p (val ntrail) tr_slot tr_old s
                else
                  let ntrail1 = word_add ntrail (word 1) in
                  let slot_val = if nk = word 3 then vidx else word_or vidx (word 2147483648) in
                  let old_val = if nk = word 3 then bind_fn vidx else env_fn vidx in
                  let bind1 = if nk = word 3 then (\i. if i = vidx then valterm else bind_fn i) else bind_fn in
                  let env1 = if nk = word 3 then env_fn else (\i. if i = vidx then valterm else env_fn i) in
                  let tr_s1 = (\j. if j = val ntrail then slot_val else tr_slot j) in
                  let tr_o1 = (\j. if j = val ntrail then old_val else tr_old j) in
                  read RAX s = word 1 /\
                  read (memory :> bytes64 (word_add ho (word 112))) s = ntrail1 /\
                  ho_bind_mem bind_p capbind bind1 s /\
                  ho_env_mem env_p capenv env1 s /\
                  ho_trail_mem trail_p (val ntrail + 1) tr_s1 tr_o1 s)
           (MAYCHANGE [RIP; RSP; RAX; RCX; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes64 (word_add ho (word 112))] ,,
            MAYCHANGE [memory :> bytes (bind_p, 4 * val capbind);
                       memory :> bytes (env_p, 4 * val capenv);
                       memory :> bytes (trail_p, 8 * val captrail)] ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  ASM_CASES_TAC `val (captrail:int64) <= val (ntrail:int64)` THENL [
    ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_bn = pc + 0x011e` THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_BIND_NODE_EXEC (1--3) THEN
    RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_BIND_NODE_EXEC (4--5) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `read memory s5 = read memory s0`
      (fun th -> ASSUME_TAC th THEN
                 PURE_REWRITE_TAC[ho_bind_mem; READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[GSYM ho_bind_mem] THEN
                 PURE_REWRITE_TAC[ho_env_mem; READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[GSYM ho_env_mem] THEN
                 PURE_REWRITE_TAC[ho_trail_mem; READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[GSYM ho_trail_mem]) THENL
    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN SAFE_MONOTONE_MAYCHANGE_TAC];
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `val (ntrail:int64) < val (captrail:int64) /\ 8 * val ntrail + 8 <= 8 * val captrail` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL [SAFE_ARITH_TAC;
      REWRITE_TAC[ARITH_RULE `8 * a + 8 = 8 * (a + 1)`] THEN MATCH_MP_TAC LE_MULT_LCANCEL_IMP THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
    ASM_CASES_TAC `nk:byte = word 3` THENL [
      (* Frame variable binding *)
      SUBGOAL_THEN `val (vidx:int32) < val (capbind:int32) /\ val (word_zx (vidx:int32):int64) < val (capbind:int32) /\ 4 * val vidx + 4 <= 4 * val capbind` STRIP_ASSUME_TAC THENL
      [SUBGOAL_THEN `val (vidx:int32) < val (capbind:int32)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
       ASM_REWRITE_TAC[VAL_WORD_ZX_32_64; ARITH_RULE `4 * a + 4 = 4 * (a + 1)`] THEN MATCH_MP_TAC LE_MULT_LCANCEL_IMP THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (fun th ->
        if can (find_term ((=) `ho_bind_mem`)) (concl th) then
          ASSUME_TAC (MP (SPEC `vidx:int32` (REWRITE_RULE[ho_bind_mem] th)) (ASSUME `val (vidx:int32) < val (capbind:int32)`))
        else fail()) THEN
      ABBREV_TAC `pc_bn = pc + 0x011e` THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_BIND_NODE_EXEC (1--3) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_BIND_NODE_EXEC (4--7) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_BIND_NODE_EXEC (8--12) THEN
      RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `3 < 256`] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_BIND_NODE_EXEC (13--21) THEN
      ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; HO_WORD_ADD_4_MUL_8]) THEN
      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; HO_WORD_ADD_4_MUL_8] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[ho_bind_mem] THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN BETA_TAC THEN
           ASM_CASES_TAC `i:int32 = vidx` THENL [
             ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
             ASM_REWRITE_TAC[] THEN
             SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * val (i:int32))), 4)
                                          (word_add bind_p (word (4 * val (vidx:int32))), 4)` ASSUME_TAC THENL
             [MATCH_MP_TAC HO_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capbind:int32)` THEN ASM_REWRITE_TAC[VAL_EQ]; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_bind_mem] o check (fun th -> can (find_term ((=) `ho_bind_mem`)) (concl th))) THEN
             ASM_SIMP_TAC[]
           ] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[ho_env_mem] THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_env_mem] o check (fun th -> can (find_term ((=) `ho_env_mem`)) (concl th))) THEN
           ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[ho_trail_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN
           ASM_CASES_TAC `j = val (ntrail:int64)` THENL [
             ASM_REWRITE_TAC[] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
             ASM_REWRITE_TAC[] THEN
             SUBGOAL_THEN `j < val (ntrail:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             MP_TAC (SPECL [`trail_p:int64`; `j:num`; `val (ntrail:int64)`; `val (captrail:int64)`] HO_NONOVERLAPPING_TRAIL_HALVES) THEN
             ANTS_TAC THENL [SAFE_ARITH_TAC; STRIP_TAC] THEN
             CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_trail_mem] o check (fun th -> can (find_term ((=) `ho_trail_mem`)) (concl th))) THEN
             ASM_SIMP_TAC[]
           ] THEN NO_TAC) THEN
      SAFE_MONOTONE_MAYCHANGE_TAC;
      (* Local variable binding *)
      SUBGOAL_THEN `val (vidx:int32) < val (capenv:int32) /\ val (word_zx (vidx:int32):int64) < val (capenv:int32) /\ 4 * val vidx + 4 <= 4 * val capenv` STRIP_ASSUME_TAC THENL
      [SUBGOAL_THEN `val (vidx:int32) < val (capenv:int32)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
       ASM_REWRITE_TAC[VAL_WORD_ZX_32_64; ARITH_RULE `4 * a + 4 = 4 * (a + 1)`] THEN MATCH_MP_TAC LE_MULT_LCANCEL_IMP THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (fun th ->
        if can (find_term ((=) `ho_env_mem`)) (concl th) then
          ASSUME_TAC (MP (SPEC `vidx:int32` (REWRITE_RULE[ho_env_mem] th)) (ASSUME `val (vidx:int32) < val (capenv:int32)`))
        else fail()) THEN
      ABBREV_TAC `pc_bn = pc + 0x011e` THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_BIND_NODE_EXEC (1--3) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_BIND_NODE_EXEC (4--7) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_BIND_NODE_EXEC (8--12) THEN
      RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `3 < 256`] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_BIND_NODE_EXEC (13--22) THEN
      ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; HO_WORD_ADD_4_MUL_8]) THEN
      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; HO_WORD_ADD_4_MUL_8] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[ho_bind_mem] THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_bind_mem] o check (fun th -> can (find_term ((=) `ho_bind_mem`)) (concl th))) THEN
           ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[ho_env_mem] THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN BETA_TAC THEN
           ASM_CASES_TAC `i:int32 = vidx` THENL [
             ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
             ASM_REWRITE_TAC[] THEN
             SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * val (i:int32))), 4)
                                          (word_add env_p (word (4 * val (vidx:int32))), 4)` ASSUME_TAC THENL
             [MATCH_MP_TAC HO_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capenv:int32)` THEN ASM_REWRITE_TAC[VAL_EQ]; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_env_mem] o check (fun th -> can (find_term ((=) `ho_env_mem`)) (concl th))) THEN
             ASM_SIMP_TAC[]
           ] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[ho_trail_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN
           ASM_CASES_TAC `j = val (ntrail:int64)` THENL [
             ASM_REWRITE_TAC[] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
             ASM_REWRITE_TAC[] THEN
             SUBGOAL_THEN `j < val (ntrail:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             MP_TAC (SPECL [`trail_p:int64`; `j:num`; `val (ntrail:int64)`; `val (captrail:int64)`] HO_NONOVERLAPPING_TRAIL_HALVES) THEN
             ANTS_TAC THENL [SAFE_ARITH_TAC; STRIP_TAC] THEN
             CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_trail_mem] o check (fun th -> can (find_term ((=) `ho_trail_mem`)) (concl th))) THEN
             ASM_SIMP_TAC[]
           ] THEN NO_TAC) THEN
      SAFE_MONOTONE_MAYCHANGE_TAC
    ]
  ]);;

(* ========================================================================= *)
(* Slice 7: .Lho_bind_first [0x019e .. 0x01de) (64 bytes)                    *)
(* ========================================================================= *)

let tcalc_x86_ho_bind_first_mc =
  assert_elf_slice "tcalc_x86_ho_bind_first_mc" tcalc_x86_core_object 0x019e
[
  0x89; 0xf0;                               (* 0x019e (+0x000): mov    %esi,%eax *)
  0x48; 0x8d; 0x04; 0x80;                   (* 0x01a0 (+0x002): lea    (%rax,%rax,4),%rax *)
  0x48; 0xc1; 0xe0; 0x03;                   (* 0x01a4 (+0x006): shl    $0x3,%rax *)
  0x48; 0x03; 0x07;                         (* 0x01a8 (+0x00a): add    (%rdi),%rax *)
  0x89; 0xd1;                               (* 0x01ab (+0x00d): mov    %edx,%ecx *)
  0x48; 0x8d; 0x0c; 0x89;                   (* 0x01ad (+0x00f): lea    (%rcx,%rcx,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                   (* 0x01b1 (+0x013): shl    $0x3,%rcx *)
  0x48; 0x03; 0x0f;                         (* 0x01b5 (+0x017): add    (%rdi),%rcx *)
  0x44; 0x0f; 0xb6; 0x00;                   (* 0x01b8 (+0x01a): movzbl (%rax),%r8d *)
  0x44; 0x0f; 0xb6; 0x09;                   (* 0x01bc (+0x01e): movzbl (%rcx),%r9d *)
  0x45; 0x39; 0xc8;                         (* 0x01c0 (+0x022): cmp    %r9d,%r8d *)
  0x74; 0x0a;                               (* 0x01c3 (+0x025): je     0x01cf (+0x031) *)
  0x31; 0xc0;                               (* 0x01c5 (+0x027): xor    %eax,%eax *)
  0x41; 0x83; 0xf8; 0x04;                   (* 0x01c7 (+0x029): cmp    $0x4,%r8d *)
  0x0f; 0x94; 0xc0;                         (* 0x01cb (+0x02d): sete   %al *)
  0xc3;                                     (* 0x01ce (+0x030): ret *)
  0x4c; 0x8b; 0x40; 0x18;                   (* 0x01cf (+0x031): mov    0x18(%rax),%r8 *)
  0x4c; 0x3b; 0x41; 0x18;                   (* 0x01d3 (+0x035): cmp    0x18(%rcx),%r8 *)
  0x0f; 0x97; 0xc0;                         (* 0x01d7 (+0x039): seta   %al *)
  0x0f; 0xb6; 0xc0;                         (* 0x01da (+0x03c): movzbl %al,%eax *)
  0xc3                                      (* 0x01dd (+0x03f): ret *)
];;

let TCALC_X86_HO_BIND_FIRST_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_bind_first_mc;;
let BYTES_LOADED_HO_BIND_FIRST = prove_ho_slice_loaded 0x019e tcalc_x86_ho_bind_first_mc;;

let ho_bind_first_spec = new_definition
 `ho_bind_first_spec (kx:byte) (vx:int64) (ky:byte) (vy:int64) : bool <=>
    if kx = ky then val vy < val vx else kx = word 4`;;

let HO_BIND_FIRST_ANTISYM = prove
 (`!(kx:byte) (vx:int64) (ky:byte) (vy:int64).
     (kx = word 3 \/ kx = word 4) /\ (ky = word 3 \/ ky = word 4) /\ ~(kx = ky /\ vx = vy)
     ==> (ho_bind_first_spec kx vx ky vy <=> ~ho_bind_first_spec ky vy kx vx)`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[ho_bind_first_spec] THEN
  ASM_CASES_TAC `kx:byte = ky` THENL [
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(val (vx:int64) = val (vy:int64))` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[VAL_EQ] THEN ASM_MESON_TAC[]; ASM_ARITH_TAC];
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(ky:byte = kx)` (fun th -> REWRITE_TAC[th]) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_MESON_TAC[prove (`~(word 3:byte = word 4)`, CONV_TAC WORD_BLAST)]
  ]);;

let TCALC_X86_HO_BIND_FIRST_CORRECT = prove
 (`!pc ho nodes x y kx vx ky vy stackpointer returnaddress.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x019e)) tcalc_x86_ho_bind_first_mc /\
            read RIP s = word (pc + 0x019e) /\
            read RSP s = stackpointer /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RDI s = ho /\ read ESI s = x /\ read EDX s = y /\
            read (memory :> bytes64 ho) s = nodes /\
            read (memory :> bytes8 (word_add nodes (word (40 * val x)))) s = kx /\
            read (memory :> bytes64 (word_add (word_add nodes (word (40 * val x))) (word 24))) s = vx /\
            read (memory :> bytes8 (word_add nodes (word (40 * val y)))) s = ky /\
            read (memory :> bytes64 (word_add (word_add nodes (word (40 * val y))) (word 24))) s = vy)
       (\s. read RIP s = returnaddress /\
            read RSP s = word_add stackpointer (word 8) /\
            read RAX s = (if ho_bind_first_spec kx vx ky vy then word 1 else word 0))
       (MAYCHANGE [RIP; RSP; RAX; RCX; R8; R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ho_bind_first_spec; SOME_FLAGS] THEN
  ASM_CASES_TAC `kx:byte = ky` THENL [
    ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_bf = pc + 0x019e` THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_BIND_FIRST_EXEC (1--8) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_BIND_FIRST_EXEC (9--12) THEN
    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; WORD_ZX_8_32_INJ] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_BIND_FIRST_EXEC (13--17) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[CMP64_CF_EQ; JA_SIMP; VAL_WORD_SUB_EQ_0; VAL_EQ; HO_SETE_ZBL_64; SETCC_JOIN_ZBL_64;
                    ARITH_RULE `!(a:num) b. ~(a < b \/ a = b) <=> b < a`];
    ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_bf = pc + 0x019e` THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_BIND_FIRST_EXEC (1--8) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_BIND_FIRST_EXEC (9--12) THEN
    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; WORD_ZX_8_32_INJ] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_BIND_FIRST_EXEC (13--16) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `4 < 256`] THEN
    ASM_CASES_TAC `kx:byte = word 4` THENL [
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
      SUBGOAL_THEN `~(word 4:byte = kx)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST
    ]
  ]);;

(* ========================================================================= *)
(* Slice 8: .Lho_fresh_local [0x01de .. 0x0257) (121 bytes)                  *)
(* ========================================================================= *)

let tcalc_x86_ho_fresh_local_mc =
  assert_elf_slice "tcalc_x86_ho_fresh_local_mc" tcalc_x86_core_object 0x01de
[
  0x53;                                     (* 0x01de (+0x000): push   %rbx *)
  0x55;                                     (* 0x01df (+0x001): push   %rbp *)
  0x41; 0x54;                               (* 0x01e0 (+0x002): push   %r12 *)
  0x48; 0x89; 0xfb;                         (* 0x01e2 (+0x004): mov    %rdi,%rbx *)
  0x89; 0xf5;                               (* 0x01e5 (+0x007): mov    %esi,%ebp *)
  0x44; 0x8b; 0xa3; 0x5c; 0x01; 0x00; 0x00; (* 0x01e7 (+0x009): mov    0x15c(%rbx),%r12d *)
  0x41; 0x81; 0xfc; 0x00; 0x00; 0x00; 0x80; (* 0x01ee (+0x010): cmp    $0x80000000,%r12d *)
  0x73; 0x54;                               (* 0x01f5 (+0x017): jae    0x024b (+0x06d) *)
  0x44; 0x3b; 0xa3; 0xa4; 0x00; 0x00; 0x00; (* 0x01f7 (+0x019): cmp    0xa4(%rbx),%r12d *)
  0x73; 0x42;                               (* 0x01fe (+0x020): jae    0x0242 (+0x064) *)
  0x48; 0x89; 0xdf;                         (* 0x0200 (+0x022): mov    %rbx,%rdi *)
  0xbe; 0x04; 0x00; 0x00; 0x00;             (* 0x0203 (+0x025): mov    $0x4,%esi *)
  0x44; 0x89; 0xe2;                         (* 0x0208 (+0x02a): mov    %r12d,%edx *)
  0x31; 0xc9;                               (* 0x020b (+0x02d): xor    %ecx,%ecx *)
  0x45; 0x31; 0xc0;                         (* 0x020d (+0x02f): xor    %r8d,%r8d *)
  0xe8; 0x42; 0x00; 0x00; 0x00;             (* 0x0210 (+0x032): call   0x0257 (intern) *)
  0x48; 0x85; 0xc0;                         (* 0x0215 (+0x037): test   %rax,%rax *)
  0x78; 0x38;                               (* 0x0218 (+0x03a): js     0x0252 (+0x074) *)
  0x48; 0x8b; 0x4b; 0x18;                   (* 0x021a (+0x03c): mov    0x18(%rbx),%rcx *)
  0x42; 0xc7; 0x04; 0xa1; 0x00; 0x00; 0x00; 0x00; (* 0x021e (+0x040): movl $0x0,(%rcx,%r12,4) *)
  0x48; 0x8b; 0x8b; 0x30; 0x01; 0x00; 0x00; (* 0x0226 (+0x048): mov    0x130(%rbx),%rcx *)
  0x48; 0x85; 0xc9;                         (* 0x022d (+0x04f): test   %rcx,%rcx *)
  0x74; 0x04;                               (* 0x0230 (+0x052): je     0x0236 (+0x058) *)
  0x42; 0x89; 0x2c; 0xa1;                   (* 0x0232 (+0x054): mov    %ebp,(%rcx,%r12,4) *)
  0x41; 0xff; 0xc4;                         (* 0x0236 (+0x058): inc    %r12d *)
  0x44; 0x89; 0xa3; 0x5c; 0x01; 0x00; 0x00; (* 0x0239 (+0x05b): mov    %r12d,0x15c(%rbx) *)
  0xeb; 0x10;                               (* 0x0240 (+0x062): jmp    0x0252 (+0x074) *)
  0x48; 0xc7; 0xc0; 0xf1; 0xff; 0xff; 0xff; (* 0x0242 (+0x064): mov    $-15,%rax *)
  0xeb; 0x07;                               (* 0x0249 (+0x06b): jmp    0x0252 (+0x074) *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff; (* 0x024b (+0x06d): mov    $-7,%rax *)
  0x41; 0x5c;                               (* 0x0252 (+0x074): pop    %r12 *)
  0x5d;                                     (* 0x0254 (+0x076): pop    %rbp *)
  0x5b;                                     (* 0x0255 (+0x077): pop    %rbx *)
  0xc3                                      (* 0x0256 (+0x078): ret *)
];;

let TCALC_X86_HO_FRESH_LOCAL_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_fresh_local_mc;;
let BYTES_LOADED_HO_FRESH_LOCAL = prove_ho_slice_loaded 0x01de tcalc_x86_ho_fresh_local_mc;;
let HO_FRESH_LOCAL_NONOVERLAP_SLICE = prove_ho_slice_nonoverlap 0x01de tcalc_x86_ho_fresh_local_mc;;

let ho_fresh_local_spec = new_definition
 `ho_fresh_local_spec (ho_top_of:A->int32) (commit_local:A->int32->int32->A)
                      (intern_f:A->int32->int64->int32->(num->int32)->int64#A)
                      (capenv:int32) (lvl:int32) (st:A) : int64#A =
    let idx = ho_top_of st in
    if 2147483648 <= val idx then (word 0xfffffffffffffff9, st)
    else if val capenv <= val idx then (word 0xfffffffffffffff1, st)
    else
      let ir = intern_f st (word 4) (word_zx idx) (word 0) (\i. word 0) in
      if ival (FST ir) < &0 then ir
      else (FST ir, commit_local (SND ir) idx lvl)`;;

let TCALC_X86_HO_FRESH_LOCAL_CORRECT = prove
 (`!pc ho mut_nodes mut_argv slots bind_p env_p trail_p local_lvl scratch
    capnodes capargv nslots capbind capenv captrail capscratch
    ho_mem ho_top_of commit_local intern_f lvl (st:A)
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     4 * val capenv <= 2 EXP 64 /\
     ho_intern_contract pc ho intern_f ho_mem
       (ho_ws_frame ho mut_nodes mut_argv slots bind_p env_p trail_p local_lvl scratch
                    capnodes capargv nslots capbind capenv captrail capscratch) /\
     (!st0:A s. ho_mem st0 s
        ==> read (memory :> bytes32 (word_add ho (word 348))) s = ho_top_of st0 /\
            read (memory :> bytes32 (word_add ho (word 164))) s = capenv /\
            read (memory :> bytes64 (word_add ho (word 24))) s = env_p /\
            read (memory :> bytes64 (word_add ho (word 304))) s = local_lvl) /\
     (!st0:A s s'.
        ho_mem st0 s /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 136), 136)] ,,
         MAYCHANGE [events]) s s'
        ==> ho_mem st0 s') /\
     (!st0:A idx l s s'.
        ho_mem st0 s /\ val idx < val capenv /\
        read (memory :> bytes32 (word_add env_p (word (4 * val idx)))) s' = word 0 /\
        (~(local_lvl = word 0) ==> read (memory :> bytes32 (word_add local_lvl (word (4 * val idx)))) s' = l) /\
        read (memory :> bytes32 (word_add ho (word 348))) s' = word_add idx (word 1) /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 136), 136);
                    memory :> bytes (local_lvl, if local_lvl = word 0 then 0 else 4 * val capenv)] ,,
         MAYCHANGE [memory :> bytes32 (word_add env_p (word (4 * val idx)));
                    memory :> bytes32 (word_add ho (word 348))] ,,
         MAYCHANGE [events]) s s'
        ==> ho_mem (commit_local st0 idx l) s') /\
     nonoverlapping (word pc, 11816) (word_sub stackpointer (word 136), 144) /\
     nonoverlapping (word pc, 11816) (ho, 456) /\
     nonoverlapping (word pc, 11816) (mut_nodes, 40 * val capnodes) /\
     nonoverlapping (word pc, 11816) (mut_argv, 4 * val capargv) /\
     nonoverlapping (word pc, 11816) (slots, 4 * val nslots) /\
     nonoverlapping (word pc, 11816) (bind_p, 4 * val capbind) /\
     nonoverlapping (word pc, 11816) (env_p, 4 * val capenv) /\
     nonoverlapping (word pc, 11816) (trail_p, 8 * val captrail) /\
     nonoverlapping (word pc, 11816) (local_lvl, if local_lvl = word 0 then 0 else 4 * val capenv) /\
     nonoverlapping (word pc, 11816) (scratch, 4 * val capscratch) /\
     nonoverlapping (word_sub stackpointer (word 136), 144) (ho, 456) /\
     nonoverlapping (word_sub stackpointer (word 136), 144) (mut_nodes, 40 * val capnodes) /\
     nonoverlapping (word_sub stackpointer (word 136), 144) (mut_argv, 4 * val capargv) /\
     nonoverlapping (word_sub stackpointer (word 136), 144) (slots, 4 * val nslots) /\
     nonoverlapping (word_sub stackpointer (word 136), 144) (bind_p, 4 * val capbind) /\
     nonoverlapping (word_sub stackpointer (word 136), 144) (env_p, 4 * val capenv) /\
     nonoverlapping (word_sub stackpointer (word 136), 144) (trail_p, 8 * val captrail) /\
     nonoverlapping (word_sub stackpointer (word 136), 144) (local_lvl, if local_lvl = word 0 then 0 else 4 * val capenv) /\
     nonoverlapping (word_sub stackpointer (word 136), 144) (scratch, 4 * val capscratch) /\
     nonoverlapping (ho, 456) (env_p, 4 * val capenv) /\
     nonoverlapping (ho, 456) (local_lvl, if local_lvl = word 0 then 0 else 4 * val capenv) /\
     nonoverlapping (env_p, 4 * val capenv) (local_lvl, if local_lvl = word 0 then 0 else 4 * val capenv)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                read RIP s = word (pc + 0x01de) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ho /\ read ESI s = lvl /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                ho_mem st s)
           (\s. let res = ho_fresh_local_spec ho_top_of commit_local intern_f capenv lvl st in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                ho_mem (SND res) s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 136), 136)] ,,
            ho_ws_frame ho mut_nodes mut_argv slots bind_p env_p trail_p local_lvl scratch
                        capnodes capargv nslots capbind capenv captrail capscratch ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ho_fresh_local_spec; ho_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  MAP_EVERY ENSURES_EXISTING_PRESERVED_TAC [`RBX`; `RBP`; `R12`] THEN
  EVERY_ASSUM (fun th ->
    if can (MATCH_MP HO_FRESH_LOCAL_NONOVERLAP_SLICE) th
    then ASSUME_TAC (MATCH_MP HO_FRESH_LOCAL_NONOVERLAP_SLICE th) else ALL_TAC) THEN
  ABBREV_TAC `idx:int32 = (ho_top_of:A->int32) st` THEN
  let FL_HO_PRES =
    FIRST_ASSUM (fun pth ->
      if is_forall (concl pth) && can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) &&
         can (find_term ((=) `136`)) (concl pth) && not (can (find_term ((=) `commit_local:A->int32->int32->A`)) (concl pth)) then
        MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN CONJ_TAC THENL [
          FIRST_X_ASSUM (fun h ->
            if is_comb (concl h) && is_comb (rator (concl h)) &&
               rator (rator (concl h)) = `ho_mem:A->x86state->bool` && rand (concl h) = `s0:x86state`
            then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC
            else fail());
          ASM_REWRITE_TAC[SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `136`
        ]
      else fail()) in
  let EXTRACT_HO_HEADER_TAC =
    FIRST_ASSUM (fun h ->
      if is_comb (concl h) && is_comb (rator (concl h)) &&
         rator (rator (concl h)) = `ho_mem:A->x86state->bool` && rand (concl h) = `s0:x86state` then
        let st_tm = rand (rator (concl h)) in
        FIRST_ASSUM (fun fh ->
          if is_forall (concl fh) && can (find_term ((=) `ho_top_of:A->int32`)) (concl fh) then
            STRIP_ASSUME_TAC (MP (SPECL [st_tm; `s0:x86state`] fh) h)
          else fail())
      else fail()) THEN
    RULE_ASSUM_TAC (fun th ->
      if can (find_term (fun t -> is_var t && fst (dest_var t) = "s0")) (concl th) &&
         can (find_term ((=) `(ho_top_of:A->int32) st`)) (concl th)
      then REWRITE_RULE[ASSUME `(ho_top_of:A->int32) st = idx`] th else th) in
  ASM_CASES_TAC `2147483648 <= val (idx:int32)` THENL [
    ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_FRESH_LOCAL) THEN
    EXTRACT_HO_HEADER_TAC THEN
    ABBREV_TAC `pc_fl = pc + 0x01de` THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_FRESH_LOCAL_EXEC (1--8) THEN
    RESOLVE_RIP_TAC[CMP32_CF_EQ; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD; DIMINDEX_32;
                    ARITH_RULE `2147483648 MOD 2 EXP 32 = 2147483648`] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_FRESH_LOCAL_EXEC (9--13) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `136`)) THEN REWRITE_TAC (stack_frame_rews `136`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (FL_HO_PRES THEN NO_TAC) THEN
    STACK_MAYCHANGE_TAC `136`;
    ASM_CASES_TAC `val (capenv:int32) <= val (idx:int32)` THENL [
      ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_FRESH_LOCAL) THEN
      EXTRACT_HO_HEADER_TAC THEN
      ABBREV_TAC `pc_fl = pc + 0x01de` THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_FRESH_LOCAL_EXEC (1--8) THEN
      RESOLVE_RIP_TAC[CMP32_CF_EQ; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD; DIMINDEX_32;
                      ARITH_RULE `2147483648 MOD 2 EXP 32 = 2147483648`] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_FRESH_LOCAL_EXEC (9--10) THEN
      RESOLVE_RIP_TAC[CMP32_CF_EQ; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_FRESH_LOCAL_EXEC (11--16) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `136`)) THEN REWRITE_TAC (stack_frame_rews `136`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (FL_HO_PRES THEN NO_TAC) THEN
      STACK_MAYCHANGE_TAC `136`;
      (* Valid index: call intern(ho, 4, idx, 0, NULL) *)
      SUBGOAL_THEN `val (idx:int32) < val (capenv:int32) /\ val (word_zx (idx:int32):int64) < val (capenv:int32) /\ 4 * val idx + 4 <= 4 * val capenv` STRIP_ASSUME_TAC THENL
      [REWRITE_TAC[VAL_WORD_ZX_32_64] THEN REPEAT CONJ_TAC THEN TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
       REWRITE_TAC[ARITH_RULE `4 * a + 4 = 4 * (a + 1)`] THEN MATCH_MP_TAC LE_MULT_LCANCEL_IMP THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `ir:int64#A = (intern_f:A->int32->int64->int32->(num->int32)->int64#A) st (word 4) (word_zx (idx:int32)) (word 0) (\i. word 0)` THEN
      ABBREV_TUPLE_TAC "ir" ["irc"; "st1"] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x0215`
       `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
            read RSP s = word_sub stackpointer (word 24) /\
            read RAX s = irc /\
            read RBX s = ho /\ read RBP s = word_zx (lvl:int32) /\ read R12 s = word_zx (idx:int32) /\
            read R13 s = r13_0 /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            (ho_mem:A->x86state->bool) (st1:A) s` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x0257`
         `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
              read RSP s = word_sub stackpointer (word 32) /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = word (pc + 0x0215) /\
              read RDI s = ho /\ read ESI s = word 4 /\ read RDX s = word_zx (idx:int32) /\
              read ECX s = word 0 /\ read R8 s = word 0 /\
              read RBX s = ho /\ read RBP s = word_zx (lvl:int32) /\ read R12 s = word_zx (idx:int32) /\
              read R13 s = r13_0 /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              (ho_mem:A->x86state->bool) (st:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_FRESH_LOCAL) THEN
          EXTRACT_HO_HEADER_TAC THEN
          ABBREV_TAC `pc_fl = pc + 0x01de` THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_FRESH_LOCAL_EXEC (1--8) THEN
          RESOLVE_RIP_TAC[CMP32_CF_EQ; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD; DIMINDEX_32;
                          ARITH_RULE `2147483648 MOD 2 EXP 32 = 2147483648`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_FRESH_LOCAL_EXEC (9--10) THEN
          RESOLVE_RIP_TAC[CMP32_CF_EQ; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_FRESH_LOCAL_EXEC (11--16) THEN
          ENSURES_FINAL_STATE_TAC THEN
          ASM_REWRITE_TAC[ESI; ECX; READ_COMPONENT_COMPOSE; READ_BOTTOM_32_WORD; READ_BOTTOM_32_ZX;
                          WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_XOR_REFL] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_HO_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_fl" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `136`)) THEN REWRITE_TAC (stack_frame_rews `136`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (FL_HO_PRES THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `136`;
          FIRST_ASSUM (fun cth ->
            if can (find_term (fun t -> is_const t && fst (dest_const t) = "ho_intern_contract")) (concl cth) then
              let ic = MP (SPECL [`st:A`; `word 4:int32`; `word_zx (idx:int32):int64`;
                                  `word 0:int32`; `word 0:int64`; `(\i:num. word 0:int32)`;
                                  `word_sub (stackpointer:int64) (word 32)`; `word (pc + 0x0215):int64`;
                                  `ho:int64`; `word_zx (lvl:int32):int64`; `word_zx (idx:int32):int64`;
                                  `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                                 (REWRITE_RULE[ho_intern_contract] cth))
                          (prove (`nonoverlapping (word_sub (word_sub (stackpointer:int64) (word 32)) (word 104), 112)
                                                  (word 0:int64, 4 * val (word 0:int32))`,
                                  REWRITE_TAC[VAL_WORD_0; MULT_CLAUSES; NONOVERLAPPING_EMPTY])) in
              MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE ic))
            else fail()) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[VAL_WORD_0; LT];
            NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[ho_ws_frame; SOME_FLAGS] THEN
            REWRITE_TAC (stack_frame_rews `136`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
            RULE_ASSUM_TAC (REWRITE_RULE[ho_ws_frame; SOME_FLAGS]) THEN
            NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["irc"; "st1"; "ir"] THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_HO_BYTES_TAC THEN NO_TAC) THEN
            RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `136`)) THEN REWRITE_TAC (stack_frame_rews `136`) THEN
            PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
          ]
        ];
        (* Branch on ival irc < 0 *)
        ASM_CASES_TAC `ival (irc:int64) < &0` THENL [
          ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_FRESH_LOCAL) THEN
          ABBREV_TAC `pc_fl = pc + 0x01de` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_fl + 0x037)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fl" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_FRESH_LOCAL_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; HO_BIT63_EQ_IVAL_LT_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_FRESH_LOCAL_EXEC (3--6) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (FL_HO_PRES THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `136`;
          (* Commit env[idx]=0, optional local_lvl[idx]=lvl, ho_top=idx+1 *)
          ASM_REWRITE_TAC[FST; SND] THEN
          ASM_CASES_TAC `local_lvl:int64 = word 0` THENL [
            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_FRESH_LOCAL) THEN
            EXTRACT_HO_HEADER_TAC THEN
            ABBREV_TAC `pc_fl = pc + 0x01de` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_fl + 0x037)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fl" THEN WORD_PC_TAC; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_FRESH_LOCAL_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; HO_BIT63_EQ_IVAL_LT_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_FRESH_LOCAL_EXEC (3--7) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_FRESH_LOCAL_EXEC (8--14) THEN
            ENSURES_FINAL_STATE_TAC THEN
            RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64]) THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64] THEN
            REPEAT CONJ_TAC THEN
            TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `136`)) THEN REWRITE_TAC (stack_frame_rews `136`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (FIRST_ASSUM (fun pth ->
                   if is_forall (concl pth) && can (find_term ((=) `commit_local:A->int32->int32->A`)) (concl pth) then
                     MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                     ASM_REWRITE_TAC[SOME_FLAGS] THEN REPEAT CONJ_TAC THEN
                     TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                     STACK_MAYCHANGE_TAC `136`
                   else fail()) THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `136`;
            RULE_ASSUM_TAC (fun th ->
              if concl th = `~(local_lvl:int64 = word 0)` then th
              else REWRITE_RULE[ASSUME `~(local_lvl:int64 = word 0)`] th) THEN
            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_FRESH_LOCAL) THEN
            EXTRACT_HO_HEADER_TAC THEN
            ABBREV_TAC `pc_fl = pc + 0x01de` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_fl + 0x037)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fl" THEN WORD_PC_TAC; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_FRESH_LOCAL_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; HO_BIT63_EQ_IVAL_LT_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_FRESH_LOCAL_EXEC (3--7) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_FRESH_LOCAL_EXEC (8--15) THEN
            ENSURES_FINAL_STATE_TAC THEN
            RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64]) THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64] THEN
            REPEAT CONJ_TAC THEN
            TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `136`)) THEN REWRITE_TAC (stack_frame_rews `136`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (FIRST_ASSUM (fun pth ->
                   if is_forall (concl pth) && can (find_term ((=) `commit_local:A->int32->int32->A`)) (concl pth) then
                     MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                     ASM_REWRITE_TAC[SOME_FLAGS] THEN REPEAT CONJ_TAC THEN
                     TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                     STACK_MAYCHANGE_TAC `136`
                   else fail()) THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `136`
          ]
        ]
      ]
    ]
  ]);;

let () = Printf.printf "[PROVED] ho_link (8 leaf slices [0x0000..0x0257), 599B)\n%!";;
