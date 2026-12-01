(* ========================================================================= *)
(* HOL Light / s2n-bignum machine-code verification of higher-order De Bruijn*)
(* lifting, substitution, and beta-reduction / @apply flattening:            *)
(*   Slice 10: [0x059e .. 0x0794) (502B, tcalc_x86_ho_shift_bvar)            *)
(*   Slice 11: [0x0794 .. 0x09b1) (541B, tcalc_x86_ho_subst_bvar)            *)
(*   Slice 12: [0x09b1 .. 0x0bc1) (528B, tcalc_x86_ho_beta_reduce)           *)
(*                                                                           *)
(* Target: build/tcalc_x86_ho.o, 1,571 bytes total.                          *)
(* ========================================================================= *)

(* ========================================================================= *)
(* Abstract memory-only workspace frame closure (satisfied by ho_ws_frame)   *)
(* ========================================================================= *)

let is_mem_ws_frame = new_definition
 `is_mem_ws_frame (W:x86state->x86state->bool) <=>
    (!s. W s s) /\
    (W ,, W = W) /\
    (!c:(x86state,int64)component. orthogonal_components memory c ==> W ,, ASSIGNS c = ASSIGNS c ,, W) /\
    (!c:(x86state,bool)component. orthogonal_components memory c ==> W ,, ASSIGNS c = ASSIGNS c ,, W) /\
    (W ,, ASSIGNS events = ASSIGNS events ,, W) /\
    (!a n. W ,, ASSIGNS (memory :> bytes (a, n)) = ASSIGNS (memory :> bytes (a, n)) ,, W) /\
    (!c:(x86state,int64)component s s'. orthogonal_components memory c /\ W s s' ==> read c s' = read c s)`;;

let HO_SEQ_ASSOC = prove
 (`!(R1:x86state->x86state->bool) R2 R3. (R1 ,, R2) ,, R3 = R1 ,, (R2 ,, R3)`,
  REWRITE_TAC[seq; FUN_EQ_THM] THEN MESON_TAC[]);;

let HO_SEQ_ID = prove
 (`!(R:x86state->x86state->bool). ((=) ,, R = R) /\ (R ,, (=) = R)`,
  REWRITE_TAC[seq; FUN_EQ_THM] THEN MESON_TAC[]);;

let HO_ASSIGNS_MEM_BYTES_REFL = prove
 (`!(a:int64) (n:num) (s:x86state). ASSIGNS (memory :> bytes (a, n)) s s`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(=) subsumed ASSIGNS (memory :> bytes (a, n))`
    (fun th -> MP_TAC (REWRITE_RULE[subsumed] th) THEN MESON_TAC[]) THEN
  MATCH_MP_TAC SUBSUMED_ID_EXTENSIONALLY_VALID_COMPONENT THEN
  CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV);;

let IS_MEM_WS_FRAME_ID = prove
 (`is_mem_ws_frame (=)`,
  REWRITE_TAC[is_mem_ws_frame; HO_SEQ_ID] THEN SIMP_TAC[]);;

let IS_MEM_WS_FRAME_CONS_BYTES = prove
 (`!(a:int64) (n:num) (W:x86state->x86state->bool).
     is_mem_ws_frame W ==> is_mem_ws_frame (ASSIGNS (memory :> bytes (a, n)) ,, W)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_mem_ws_frame] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL [
    GEN_TAC THEN REWRITE_TAC[seq] THEN EXISTS_TAC `s:x86state` THEN
    ASM_REWRITE_TAC[HO_ASSIGNS_MEM_BYTES_REFL];
    REWRITE_TAC[HO_SEQ_ASSOC] THEN
    SUBGOAL_THEN `W ,, ASSIGNS (memory :> bytes (a, n)) ,, W = ASSIGNS (memory :> bytes (a, n)) ,, W`
      (fun th -> SUBST1_TAC th THEN REWRITE_TAC[GSYM HO_SEQ_ASSOC; ASSIGNS_MEM_BYTES_IDEMPOT]) THEN
    REWRITE_TAC[GSYM HO_SEQ_ASSOC] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[HO_SEQ_ASSOC] THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[HO_SEQ_ASSOC] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM HO_SEQ_ASSOC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_ACCEPT_TAC (CONJUNCT1 (MP (ISPECL [`c:(x86state,int64)component`; `bytes (a:int64, n:num)`] ASSIGNS_MEM_SUB_SWAP_ORTH)
                                    (ASSUME `orthogonal_components memory (c:(x86state,int64)component)`)));
    REPEAT STRIP_TAC THEN REWRITE_TAC[HO_SEQ_ASSOC] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM HO_SEQ_ASSOC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_ACCEPT_TAC (CONJUNCT1 (MP (ISPECL [`c:(x86state,bool)component`; `bytes (a:int64, n:num)`] ASSIGNS_MEM_SUB_SWAP_ORTH)
                                    (ASSUME `orthogonal_components memory (c:(x86state,bool)component)`)));
    REWRITE_TAC[HO_SEQ_ASSOC] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM HO_SEQ_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC (ISPECL [`events`; `bytes (a:int64, n:num)`] ASSIGNS_MEM_SUB_SWAP_ORTH) THEN
    ANTS_TAC THENL [CONV_TAC ORTHOGONAL_COMPONENTS_CONV; DISCH_THEN (ACCEPT_TAC o CONJUNCT1)];
    REPEAT GEN_TAC THEN REWRITE_TAC[HO_SEQ_ASSOC] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM HO_SEQ_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_ACCEPT_TAC ASSIGNS_MEM_BYTES_SWAP;
    REWRITE_TAC[seq; ASSIGNS_THM; WRITE_COMPONENT_COMPOSE] THEN
    MAP_EVERY X_GEN_TAC [`c:(x86state,int64)component`; `s:x86state`; `s':x86state`] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `s1:x86state`
        (CONJUNCTS_THEN2 (CHOOSE_THEN (ASSUME_TAC o SYM)) ASSUME_TAC))) THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `read (c:(x86state,int64)component) s1` THEN
    CONJ_TAC THENL [
      ASM_MESON_TAC[];
      ASM_REWRITE_TAC[REWRITE_RULE[orthogonal_components] (ASSUME `orthogonal_components memory (c:(x86state,int64)component)`)]
    ]
  ]);;

let IS_MEM_WS_FRAME_BYTES = prove
 (`!(a:int64) (n:num). is_mem_ws_frame (ASSIGNS (memory :> bytes (a, n)))`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[GSYM (CONJUNCT2 (SPEC_ALL HO_SEQ_ID))] THEN
  MATCH_MP_TAC IS_MEM_WS_FRAME_CONS_BYTES THEN
  MATCH_ACCEPT_TAC IS_MEM_WS_FRAME_ID);;

let HO_ASSIGNS_MEM_BYTES_EQ = prove
 (`(!a. ASSIGNS (memory :> bytes8 a) = ASSIGNS (memory :> bytes (a, 1))) /\
   (!a. ASSIGNS (memory :> bytes16 a) = ASSIGNS (memory :> bytes (a, 2))) /\
   (!a. ASSIGNS (memory :> bytes32 a) = ASSIGNS (memory :> bytes (a, 4))) /\
   (!a. ASSIGNS (memory :> bytes64 a) = ASSIGNS (memory :> bytes (a, 8)))`,
  let sub_eq = prove (`!(R1:x86state->x86state->bool) R2. R1 = R2 <=> R1 subsumed R2 /\ R2 subsumed R1`,
    REWRITE_TAC[subsumed; FUN_EQ_THM] THEN MESON_TAC[]) in
  REPEAT CONJ_TAC THEN GEN_TAC THEN REWRITE_TAC[sub_eq] THEN CONJ_TAC THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
  REWRITE_TAC[ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64; SUBSUMED_REFL]);;

let HO_READ_32_REGS_ZX = prove
 (`(!s. read EAX s = read bottom_32 (read RAX s)) /\
   (!s. read ECX s = read bottom_32 (read RCX s)) /\
   (!s. read EDX s = read bottom_32 (read RDX s)) /\
   (!s. read ESI s = read bottom_32 (read RSI s)) /\
   (!s. read EDI s = read bottom_32 (read RDI s)) /\
   (!s. read R8D s = read bottom_32 (read R8 s)) /\
   (!s. read R9D s = read bottom_32 (read R9 s)) /\
   (!x:int32. read bottom_32 (word_zx x:int64) = x) /\
   (!n. read bottom_32 (word n:int64) = (word n:int32))`,
  REWRITE_TAC[EAX; ECX; EDX; ESI; EDI; R8D; R9D; READ_COMPONENT_COMPOSE; READ_BOTTOM_32_ZX] THEN
  GEN_TAC THEN REWRITE_TAC[bottom_32; bottomhalf; read; subword; EXP; DIV_1;
                           GSYM VAL_EQ; VAL_WORD; DIMINDEX_32; DIMINDEX_64; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC);;

let HO_WS_FRAME_IS_MEM_WS_FRAME = prove
 (`!ho mut_nodes mut_argv slots bind_p env_p trail_p local_lvl scratch
    capnodes capargv nslots capbind capenv captrail capscratch.
     is_mem_ws_frame
       (ho_ws_frame ho mut_nodes mut_argv slots bind_p env_p trail_p local_lvl scratch
          capnodes capargv nslots capbind capenv captrail capscratch)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ho_ws_frame; MAYCHANGE; HO_ASSIGNS_MEM_BYTES_EQ; HO_SEQ_ASSOC; HO_SEQ_ID] THEN
  REPEAT (MATCH_MP_TAC IS_MEM_WS_FRAME_CONS_BYTES) THEN
  MATCH_ACCEPT_TAC IS_MEM_WS_FRAME_BYTES);;

let HO_WS_COMM_SEQ = prove
 (`!(W:x86state->x86state->bool) (A:x86state->x86state->bool) (B:x86state->x86state->bool) (C:x86state->x86state->bool).
     W ,, A = A ,, W /\ W ,, B = C ==> W ,, A ,, B = A ,, C`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM HO_SEQ_ASSOC] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[HO_SEQ_ASSOC] THEN ASM_REWRITE_TAC[]);;

let HO_WS_SEQ_IDEMPOT = prove
 (`!(A:x86state->x86state->bool) W.
     A ,, A = A /\ W ,, W = W /\ W ,, A = A ,, W ==> (A ,, W) ,, (A ,, W) = A ,, W`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HO_SEQ_ASSOC] THEN
  SUBGOAL_THEN `W ,, A ,, W = A ,, W`
    (fun th -> SUBST1_TAC th THEN REWRITE_TAC[GSYM HO_SEQ_ASSOC] THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[GSYM HO_SEQ_ASSOC] THEN
  FIRST_ASSUM (fun th -> SUBST1_TAC th) THEN
  REWRITE_TAC[HO_SEQ_ASSOC] THEN ASM_REWRITE_TAC[]);;

let HO_WS_DROP_RIGHT = prove
 (`!(R1:x86state->x86state->bool) (A:x86state->x86state->bool) (W:x86state->x86state->bool).
     (!s. W s s) /\ R1 subsumed A ==> R1 subsumed (A ,, W)`,
  REWRITE_TAC[subsumed; seq] THEN MESON_TAC[]);;

let HO_WS_KEEP_RIGHT = prove
 (`!(A1:x86state->x86state->bool) (A2:x86state->x86state->bool) (W:x86state->x86state->bool).
     A1 subsumed A2 ==> (A1 ,, W) subsumed (A2 ,, W)`,
  REWRITE_TAC[subsumed; seq] THEN MESON_TAC[]);;

let HO_WS_PULL_RIGHT = prove
 (`!(W:x86state->x86state->bool) (A:x86state->x86state->bool) (E:x86state->x86state->bool).
     W ,, E = E ,, W ==> (A ,, W ,, E) = (A ,, E) ,, W`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[HO_SEQ_ASSOC]);;

let WS_COMM_TAC (w_th:thm) : tactic =
  let cjs = CONJUNCTS (REWRITE_RULE[is_mem_ws_frame] w_th) in
  let c_i64 = el 2 cjs and c_bool = el 3 cjs and c_ev = el 4 cjs and c_mem = el 5 cjs in
  let rec go gl =
    (MATCH_ACCEPT_TAC c_ev ORELSE
     MATCH_ACCEPT_TAC (CONJUNCT2 (SPEC_ALL HO_SEQ_ID)) ORELSE
     (REWRITE_TAC[HO_SEQ_ID] THEN REFL_TAC) ORELSE
     MATCH_ACCEPT_TAC (SPEC_ALL c_mem) ORELSE
     (MATCH_MP_TAC c_i64 THEN CONV_TAC ORTHOGONAL_COMPONENTS_CONV THEN ACCEPT_TAC TRUTH) ORELSE
     (MATCH_MP_TAC c_bool THEN CONV_TAC ORTHOGONAL_COMPONENTS_CONV THEN ACCEPT_TAC TRUTH) ORELSE
     (MATCH_MP_TAC HO_WS_COMM_SEQ THEN CONJ_TAC THENL [go; go])) gl in
  REWRITE_TAC[SOME_FLAGS; MAYCHANGE; HO_ASSIGNS_MEM_BYTES_EQ;
              HO_SEQ_ID; HO_SEQ_ASSOC] THEN go;;

let find_ws_frame_assum asl =
  tryfind (fun (_, th) ->
    match concl th with
    | Comb(Const("is_mem_ws_frame", _), w) -> (w, th)
    | _ -> fail()) asl;;

let pull_ws_right_thm (w:term) (w_th:thm) (tm:term) : thm =
  let is_seq t =
    is_comb t && is_comb (rator t) &&
    let op = rator (rator t) in is_const op && fst (dest_const op) = ",," in
  let rec flatten t =
    if is_seq t then flatten (lhand t) @ flatten (rand t) else [t] in
  let seq_op = `(,,):(x86state->x86state->bool)->(x86state->x86state->bool)->x86state->x86state->bool` in
  let mk_seq a b = mk_comb (mk_comb (seq_op, a), b) in
  let parts = flatten tm in
  let rest = filter (fun t -> t <> w) parts in
  let target =
    match rest with
    | [] -> w
    | _ -> mk_seq (end_itlist mk_seq rest) w in
  let eq_tm = mk_eq (tm, target) in
  let prove_pull (lhs_parts:term list) : thm =
    let cur = end_itlist mk_seq lhs_parts in
    match lhs_parts with
    | [x] -> REFL x
    | x :: xs when x = w ->
        let tail_tm = end_itlist mk_seq xs in
        MP (prove (mk_imp (concl w_th, mk_eq (cur, mk_seq tail_tm w)),
                   DISCH_THEN WS_COMM_TAC)) w_th
    | _ ->
        let rec split_at_w acc = function
          | [] -> failwith "pull_ws_right_thm: w not found"
          | x :: xs when x = w -> (List.rev acc, xs)
          | x :: xs -> split_at_w (x :: acc) xs in
        let (_, post) = split_at_w [] lhs_parts in
        if post = [] then REFL cur
        else
          let post_tm = end_itlist mk_seq post in
          let comm_th = MP (prove (mk_imp (concl w_th, mk_eq (mk_seq w post_tm, mk_seq post_tm w)),
                                   DISCH_THEN WS_COMM_TAC)) w_th in
          MP (prove (mk_imp (concl comm_th, eq_tm),
                     DISCH_THEN (fun cth ->
                       REWRITE_TAC[HO_SEQ_ASSOC] THEN
                       ONCE_REWRITE_TAC[cth] THEN
                       REWRITE_TAC[HO_SEQ_ASSOC]))) comm_th in
  prove_pull parts;;

let WS_FRAME_IDEMPOT_TAC : tactic =
  fun (asl, w as gl) ->
    try FAST_MAYCHANGE_IDEMPOT_TAC gl
    with Failure _ ->
      let (ws, w_th) = find_ws_frame_assum asl in
      let c_tm = rand w in
      let pull_th = pull_ws_right_thm ws w_th c_tm in
      let idemp_w = CONJUNCT1 (CONJUNCT2 (REWRITE_RULE[is_mem_ws_frame] w_th)) in
      (REWRITE_TAC[pull_th] THEN
       MATCH_MP_TAC HO_WS_SEQ_IDEMPOT THEN
       REPEAT CONJ_TAC THENL [
         FAST_MAYCHANGE_IDEMPOT_TAC ORELSE MAYCHANGE_IDEMPOT_TAC;
         ACCEPT_TAC idemp_w;
         WS_COMM_TAC w_th
       ]) gl;;

let ENSURES_SEQUENCE_TAC =
  let raw_seq = ENSURES_SEQUENCE_TAC in
  let pth = prove
   (`forall program_decodes pcounter pc' Q.
        C ,, C = C /\
        ensures step (\s. program_decodes s /\
                          read pcounter s = word pc'' /\
                          P s)
                     (\s. program_decodes s /\
                          read pcounter s = word pc' /\
                          Q s)
                     C /\
        ensures step (\s. program_decodes s /\
                          read pcounter s = word pc' /\
                          Q s)
                     R C
        ==> ensures step (\s. program_decodes s /\
                              read pcounter s = word pc'' /\
                              P s)
                          R C`,
    REWRITE_TAC[ENSURES_TRANS_SIMPLE]) in
  fun n q (asl, w as gl) ->
    let q' = inst_goal_tyvars gl q in
    try raw_seq n q' gl
    with Failure _ ->
      (MATCH_MP_TAC pth THEN MAP_EVERY EXISTS_TAC [n; q'] THEN BETA_TAC THEN
       CONJ_TAC THENL [WS_FRAME_IDEMPOT_TAC; ALL_TAC]) gl;;

let ENSURES_EXISTING_PRESERVED_TAC =
  let raw_pres = ENSURES_EXISTING_PRESERVED_TAC in
  fun ctm (asl, w as gl) ->
    try raw_pres ctm gl
    with Failure msg ->
      (match (try Some (find_ws_frame_assum asl) with Failure _ -> None) with
       | None -> failwith msg
       | Some (ws, w_th) ->
           let r_tm = rand w in
           let pull_r = pull_ws_right_thm ws w_th r_tm in
           let c_pres = el 6 (CONJUNCTS (REWRITE_RULE[is_mem_ws_frame] w_th)) in
           let d_tm = rand (find (fun e -> is_eq e && free_in ctm (lhand e))
                                 (conjuncts (body (lhand (rator w))))) in
           (MATCH_MP_TAC (ISPEC ctm ENSURES_MAYCHANGE_EXISTING_PRESERVED) THEN
            EXISTS_TAC d_tm THEN
            CONJ_TAC THENL [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
            REWRITE_TAC[] THEN CONJ_TAC THENL [
              GEN_REWRITE_TAC (BINDER_CONV o BINDER_CONV o LAND_CONV o RATOR_CONV o RATOR_CONV) [pull_r] THEN
              ONCE_REWRITE_TAC[seq] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
              MAP_EVERY X_GEN_TAC [`s:x86state`; `s':x86state`; `s1:x86state`] THEN STRIP_TAC THEN
              MATCH_MP_TAC EQ_TRANS THEN
              EXISTS_TAC (mk_comb (mk_comb (`read:(x86state,int64)component->x86state->int64`, ctm), `s1:x86state`)) THEN
              CONJ_TAC THENL [
                MATCH_MP_TAC c_pres THEN CONJ_TAC THENL [
                  CONV_TAC ORTHOGONAL_COMPONENTS_CONV;
                  FIRST_ASSUM ACCEPT_TAC
                ];
                POP_ASSUM (K ALL_TAC) THEN POP_ASSUM MP_TAC THEN
                REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
                REWRITE_TAC[GSYM SEQ_ASSOC] THEN
                PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
                CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
                REWRITE_TAC[ASSIGNS_THM] THEN
                REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
                DISCH_THEN (SUBST1_TAC o SYM) THEN
                CONV_TAC (LAND_CONV (DEPTH_CONV COMPONENT_READ_OVER_WRITE_ORTHOGONAL_CONV)) THEN
                REFL_TAC
              ];
              ALL_TAC
            ] THEN
            CONJ_TAC THENL [
              REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
              REWRITE_TAC[GSYM CONJ_ASSOC; GSYM SEQ_ASSOC]
            ]) gl);;

let SAFE_SUBSUMED_MAYCHANGE_TAC : tactic =
  let raw = SAFE_SUBSUMED_MAYCHANGE_TAC in
  fun (asl, w as gl) ->
    try raw gl
    with Failure msg ->
      (match (try Some (find_ws_frame_assum asl) with Failure _ -> None) with
       | None -> failwith msg
       | Some (ws, w_th) ->
           let l_tm = lhand w and r_tm = rand w in
           let in_l = can (find_term ((=) ws)) l_tm in
           let in_r = can (find_term ((=) ws)) r_tm in
           if in_r && not in_l then
             let pull_r = pull_ws_right_thm ws w_th r_tm in
             let refl_w = CONJUNCT1 (REWRITE_RULE[is_mem_ws_frame] w_th) in
             (GEN_REWRITE_TAC RAND_CONV [pull_r] THEN
              MATCH_MP_TAC HO_WS_DROP_RIGHT THEN
              CONJ_TAC THENL [ACCEPT_TAC refl_w; raw]) gl
           else if in_l && in_r then
             let pull_l = pull_ws_right_thm ws w_th l_tm in
             let pull_r = pull_ws_right_thm ws w_th r_tm in
             (GEN_REWRITE_TAC LAND_CONV [pull_l] THEN
              GEN_REWRITE_TAC RAND_CONV [pull_r] THEN
              MATCH_MP_TAC HO_WS_KEEP_RIGHT THEN raw) gl
           else failwith msg);;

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
  RULE_ASSUM_TAC (REWRITE_RULE rews) THEN REWRITE_TAC rews THEN
  (((COND_CASES_TAC THEN (SAFE_MONOTONE_MAYCHANGE_TAC ORELSE MONOTONE_MAYCHANGE_TAC)) ORELSE
    (SAFE_MONOTONE_MAYCHANGE_TAC ORELSE MONOTONE_MAYCHANGE_TAC))
   ORELSE (fun (asl, w) ->
     let interesting = mapfilter (fun (_, th) ->
       let s = string_of_term (concl th) in
       if String.length s < 160 then s else fail()) asl in
     failwith ("STACK_MAYCHANGE_TAC failed on: " ^ string_of_term w ^
               "\n  short assums:\n  " ^ String.concat "\n  " interesting)));;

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

(* ========================================================================= *)
(* Slice 10: tcalc_x86_ho_shift_bvar [0x059e .. 0x0794) (502 bytes)          *)
(* ========================================================================= *)

let tcalc_x86_ho_shift_bvar_mc =
  assert_elf_slice "tcalc_x86_ho_shift_bvar_mc" tcalc_x86_core_object 0x059e
[
  0x45; 0x31; 0xc0;                                    (* 0x059e (+0x000): xor    %r8d,%r8d *)
  0x85; 0xd2;                                          (* 0x05a1 (+0x003): test   %edx,%edx *)
  0x75; 0x03;                                          (* 0x05a3 (+0x005): jne    0x05a8 (+0x00a) *)
  0x89; 0xf0;                                          (* 0x05a5 (+0x007): mov    %esi,%eax *)
  0xc3;                                                (* 0x05a7 (+0x009): ret *)
  0x44; 0x3b; 0x87; 0xb8; 0x01; 0x00; 0x00;            (* 0x05a8 (+0x00a): cmp    0x1b8(%rdi),%r8d *)
  0x0f; 0x87; 0xd7; 0x01; 0x00; 0x00;                  (* 0x05af (+0x011): ja     0x078c (+0x1ee) *)
  0x53;                                                (* 0x05b5 (+0x017): push   %rbx *)
  0x55;                                                (* 0x05b6 (+0x018): push   %rbp *)
  0x41; 0x54;                                          (* 0x05b7 (+0x019): push   %r12 *)
  0x41; 0x55;                                          (* 0x05b9 (+0x01b): push   %r13 *)
  0x41; 0x56;                                          (* 0x05bb (+0x01d): push   %r14 *)
  0x41; 0x57;                                          (* 0x05bd (+0x01f): push   %r15 *)
  0x48; 0x83; 0xec; 0x28;                              (* 0x05bf (+0x021): sub    $0x28,%rsp *)
  0x48; 0x89; 0xfb;                                    (* 0x05c3 (+0x025): mov    %rdi,%rbx *)
  0x41; 0x89; 0xf4;                                    (* 0x05c6 (+0x028): mov    %esi,%r12d *)
  0x89; 0x14; 0x24;                                    (* 0x05c9 (+0x02b): mov    %edx,(%rsp) *)
  0x89; 0x4c; 0x24; 0x04;                              (* 0x05cc (+0x02e): mov    %ecx,0x4(%rsp) *)
  0x44; 0x89; 0x44; 0x24; 0x08;                        (* 0x05d0 (+0x032): mov    %r8d,0x8(%rsp) *)
  0x44; 0x89; 0xe0;                                    (* 0x05d5 (+0x037): mov    %r12d,%eax *)
  0x48; 0x8d; 0x04; 0x80;                              (* 0x05d8 (+0x03a): lea    (%rax,%rax,4),%rax *)
  0x48; 0xc1; 0xe0; 0x03;                              (* 0x05dc (+0x03e): shl    $0x3,%rax *)
  0x48; 0x03; 0x03;                                    (* 0x05e0 (+0x042): add    (%rbx),%rax *)
  0x44; 0x0f; 0xb6; 0x08;                              (* 0x05e3 (+0x045): movzbl (%rax),%r9d *)
  0x41; 0x83; 0xf9; 0x07;                              (* 0x05e7 (+0x049): cmp    $0x7,%r9d *)
  0x0f; 0x84; 0x17; 0x01; 0x00; 0x00;                  (* 0x05eb (+0x04d): je     0x0708 (+0x16a) *)
  0x41; 0x83; 0xf9; 0x08;                              (* 0x05f1 (+0x053): cmp    $0x8,%r9d *)
  0x0f; 0x84; 0x2f; 0x01; 0x00; 0x00;                  (* 0x05f5 (+0x057): je     0x072a (+0x18c) *)
  0x41; 0x83; 0xf9; 0x00;                              (* 0x05fb (+0x05d): cmp    $0x0,%r9d *)
  0x0f; 0x85; 0x75; 0x01; 0x00; 0x00;                  (* 0x05ff (+0x061): jne    0x077a (+0x1dc) *)
  0x44; 0x8b; 0x68; 0x04;                              (* 0x0605 (+0x067): mov    0x4(%rax),%r13d *)
  0x45; 0x85; 0xed;                                    (* 0x0609 (+0x06b): test   %r13d,%r13d *)
  0x0f; 0x84; 0x68; 0x01; 0x00; 0x00;                  (* 0x060c (+0x06e): je     0x077a (+0x1dc) *)
  0x44; 0x89; 0x6c; 0x24; 0x10;                        (* 0x0612 (+0x074): mov    %r13d,0x10(%rsp) *)
  0x44; 0x8b; 0x50; 0x08;                              (* 0x0617 (+0x079): mov    0x8(%rax),%r10d *)
  0x44; 0x89; 0x54; 0x24; 0x14;                        (* 0x061b (+0x07d): mov    %r10d,0x14(%rsp) *)
  0x4c; 0x8b; 0x50; 0x18;                              (* 0x0620 (+0x082): mov    0x18(%rax),%r10 *)
  0x4c; 0x89; 0x54; 0x24; 0x18;                        (* 0x0624 (+0x086): mov    %r10,0x18(%rsp) *)
  0x4c; 0x8b; 0xb3; 0x90; 0x01; 0x00; 0x00;            (* 0x0629 (+0x08b): mov    0x190(%rbx),%r14 *)
  0x4c; 0x89; 0x74; 0x24; 0x20;                        (* 0x0630 (+0x092): mov    %r14,0x20(%rsp) *)
  0x4b; 0x8d; 0x04; 0x2e;                              (* 0x0635 (+0x097): lea    (%r14,%r13,1),%rax *)
  0x48; 0x3b; 0x83; 0x98; 0x01; 0x00; 0x00;            (* 0x0639 (+0x09b): cmp    0x198(%rbx),%rax *)
  0x0f; 0x87; 0xb9; 0x00; 0x00; 0x00;                  (* 0x0640 (+0x0a2): ja     0x06ff (+0x161) *)
  0x48; 0x89; 0x83; 0x90; 0x01; 0x00; 0x00;            (* 0x0646 (+0x0a8): mov    %rax,0x190(%rbx) *)
  0xc7; 0x44; 0x24; 0x0c; 0x00; 0x00; 0x00; 0x00;      (* 0x064d (+0x0af): movl   $0x0,0xc(%rsp) *)
  0x31; 0xed;                                          (* 0x0655 (+0x0b7): xor    %ebp,%ebp *)
  0x44; 0x39; 0xed;                                    (* 0x0657 (+0x0b9): cmp    %r13d,%ebp *)
  0x73; 0x4c;                                          (* 0x065a (+0x0bc): jae    0x06a8 (+0x10a) *)
  0x8b; 0x44; 0x24; 0x14;                              (* 0x065c (+0x0be): mov    0x14(%rsp),%eax *)
  0x01; 0xe8;                                          (* 0x0660 (+0x0c2): add    %ebp,%eax *)
  0x48; 0x8b; 0x4b; 0x08;                              (* 0x0662 (+0x0c4): mov    0x8(%rbx),%rcx *)
  0x44; 0x8b; 0x3c; 0x81;                              (* 0x0666 (+0x0c8): mov    (%rcx,%rax,4),%r15d *)
  0x48; 0x89; 0xdf;                                    (* 0x066a (+0x0cc): mov    %rbx,%rdi *)
  0x44; 0x89; 0xfe;                                    (* 0x066d (+0x0cf): mov    %r15d,%esi *)
  0x8b; 0x14; 0x24;                                    (* 0x0670 (+0x0d2): mov    (%rsp),%edx *)
  0x8b; 0x4c; 0x24; 0x04;                              (* 0x0673 (+0x0d5): mov    0x4(%rsp),%ecx *)
  0x44; 0x8b; 0x44; 0x24; 0x08;                        (* 0x0677 (+0x0d9): mov    0x8(%rsp),%r8d *)
  0x41; 0xff; 0xc0;                                    (* 0x067c (+0x0de): inc    %r8d *)
  0xe8; 0x1d; 0xff; 0xff; 0xff;                        (* 0x067f (+0x0e1): call   0x05a1 (.Lho_shift_bvar_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x0684 (+0x0e6): test   %rax,%rax *)
  0x78; 0x68;                                          (* 0x0687 (+0x0e9): js     0x06f1 (+0x153) *)
  0x48; 0x8b; 0x8b; 0x88; 0x01; 0x00; 0x00;            (* 0x0689 (+0x0eb): mov    0x188(%rbx),%rcx *)
  0x49; 0x8d; 0x14; 0x2e;                              (* 0x0690 (+0x0f2): lea    (%r14,%rbp,1),%rdx *)
  0x89; 0x04; 0x91;                                    (* 0x0694 (+0x0f6): mov    %eax,(%rcx,%rdx,4) *)
  0x44; 0x39; 0xf8;                                    (* 0x0697 (+0x0f9): cmp    %r15d,%eax *)
  0x74; 0x08;                                          (* 0x069a (+0x0fc): je     0x06a4 (+0x106) *)
  0xc7; 0x44; 0x24; 0x0c; 0x01; 0x00; 0x00; 0x00;      (* 0x069c (+0x0fe): movl   $0x1,0xc(%rsp) *)
  0xff; 0xc5;                                          (* 0x06a4 (+0x106): inc    %ebp *)
  0xeb; 0xaf;                                          (* 0x06a6 (+0x108): jmp    0x0657 (+0x0b9) *)
  0x83; 0x7c; 0x24; 0x0c; 0x00;                        (* 0x06a8 (+0x10a): cmpl   $0x0,0xc(%rsp) *)
  0x74; 0x31;                                          (* 0x06ad (+0x10f): je     0x06e0 (+0x142) *)
  0x4c; 0x8b; 0x83; 0x88; 0x01; 0x00; 0x00;            (* 0x06af (+0x111): mov    0x188(%rbx),%r8 *)
  0x4f; 0x8d; 0x04; 0xb0;                              (* 0x06b6 (+0x118): lea    (%r8,%r14,4),%r8 *)
  0x48; 0x89; 0xdf;                                    (* 0x06ba (+0x11c): mov    %rbx,%rdi *)
  0xbe; 0x00; 0x00; 0x00; 0x00;                        (* 0x06bd (+0x11f): mov    $0x0,%esi *)
  0x48; 0x8b; 0x54; 0x24; 0x18;                        (* 0x06c2 (+0x124): mov    0x18(%rsp),%rdx *)
  0x44; 0x89; 0xe9;                                    (* 0x06c7 (+0x129): mov    %r13d,%ecx *)
  0xe8; 0x88; 0xfb; 0xff; 0xff;                        (* 0x06ca (+0x12c): call   0x0257 (tcalc_x86_ho_intern) *)
  0x48; 0x8b; 0x4c; 0x24; 0x20;                        (* 0x06cf (+0x131): mov    0x20(%rsp),%rcx *)
  0x48; 0x89; 0x8b; 0x90; 0x01; 0x00; 0x00;            (* 0x06d4 (+0x136): mov    %rcx,0x190(%rbx) *)
  0xe9; 0x9d; 0x00; 0x00; 0x00;                        (* 0x06db (+0x13d): jmp    0x077d (+0x1df) *)
  0x48; 0x8b; 0x4c; 0x24; 0x20;                        (* 0x06e0 (+0x142): mov    0x20(%rsp),%rcx *)
  0x48; 0x89; 0x8b; 0x90; 0x01; 0x00; 0x00;            (* 0x06e5 (+0x147): mov    %rcx,0x190(%rbx) *)
  0xe9; 0x89; 0x00; 0x00; 0x00;                        (* 0x06ec (+0x14e): jmp    0x077a (+0x1dc) *)
  0x48; 0x8b; 0x4c; 0x24; 0x20;                        (* 0x06f1 (+0x153): mov    0x20(%rsp),%rcx *)
  0x48; 0x89; 0x8b; 0x90; 0x01; 0x00; 0x00;            (* 0x06f6 (+0x158): mov    %rcx,0x190(%rbx) *)
  0xeb; 0x7e;                                          (* 0x06fd (+0x15f): jmp    0x077d (+0x1df) *)
  0x48; 0xc7; 0xc0; 0xf0; 0xff; 0xff; 0xff;            (* 0x06ff (+0x161): mov    $-16,%rax *)
  0xeb; 0x75;                                          (* 0x0706 (+0x168): jmp    0x077d (+0x1df) *)
  0x8b; 0x50; 0x18;                                    (* 0x0708 (+0x16a): mov    0x18(%rax),%edx *)
  0x3b; 0x54; 0x24; 0x04;                              (* 0x070b (+0x16d): cmp    0x4(%rsp),%edx *)
  0x72; 0x69;                                          (* 0x070f (+0x171): jb     0x077a (+0x1dc) *)
  0x03; 0x14; 0x24;                                    (* 0x0711 (+0x173): add    (%rsp),%edx *)
  0x48; 0x89; 0xdf;                                    (* 0x0714 (+0x176): mov    %rbx,%rdi *)
  0xbe; 0x07; 0x00; 0x00; 0x00;                        (* 0x0717 (+0x179): mov    $0x7,%esi *)
  0x89; 0xd2;                                          (* 0x071c (+0x17e): mov    %edx,%edx *)
  0x31; 0xc9;                                          (* 0x071e (+0x180): xor    %ecx,%ecx *)
  0x45; 0x31; 0xc0;                                    (* 0x0720 (+0x182): xor    %r8d,%r8d *)
  0xe8; 0x2f; 0xfb; 0xff; 0xff;                        (* 0x0723 (+0x185): call   0x0257 (tcalc_x86_ho_intern) *)
  0xeb; 0x53;                                          (* 0x0728 (+0x18a): jmp    0x077d (+0x1df) *)
  0x8b; 0x48; 0x08;                                    (* 0x072a (+0x18c): mov    0x8(%rax),%ecx *)
  0x48; 0x8b; 0x53; 0x08;                              (* 0x072d (+0x18f): mov    0x8(%rbx),%rdx *)
  0x44; 0x8b; 0x3c; 0x8a;                              (* 0x0731 (+0x193): mov    (%rdx,%rcx,4),%r15d *)
  0x48; 0x89; 0xdf;                                    (* 0x0735 (+0x197): mov    %rbx,%rdi *)
  0x44; 0x89; 0xfe;                                    (* 0x0738 (+0x19a): mov    %r15d,%esi *)
  0x8b; 0x14; 0x24;                                    (* 0x073b (+0x19d): mov    (%rsp),%edx *)
  0x8b; 0x4c; 0x24; 0x04;                              (* 0x073e (+0x1a0): mov    0x4(%rsp),%ecx *)
  0xff; 0xc1;                                          (* 0x0742 (+0x1a4): inc    %ecx *)
  0x44; 0x8b; 0x44; 0x24; 0x08;                        (* 0x0744 (+0x1a6): mov    0x8(%rsp),%r8d *)
  0x41; 0xff; 0xc0;                                    (* 0x0749 (+0x1ab): inc    %r8d *)
  0xe8; 0x50; 0xfe; 0xff; 0xff;                        (* 0x074c (+0x1ae): call   0x05a1 (.Lho_shift_bvar_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x0751 (+0x1b3): test   %rax,%rax *)
  0x78; 0x27;                                          (* 0x0754 (+0x1b6): js     0x077d (+0x1df) *)
  0x44; 0x39; 0xf8;                                    (* 0x0756 (+0x1b8): cmp    %r15d,%eax *)
  0x74; 0x1f;                                          (* 0x0759 (+0x1bb): je     0x077a (+0x1dc) *)
  0x89; 0x44; 0x24; 0x0c;                              (* 0x075b (+0x1bd): mov    %eax,0xc(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x075f (+0x1c1): mov    %rbx,%rdi *)
  0xbe; 0x08; 0x00; 0x00; 0x00;                        (* 0x0762 (+0x1c4): mov    $0x8,%esi *)
  0x31; 0xd2;                                          (* 0x0767 (+0x1c9): xor    %edx,%edx *)
  0xb9; 0x01; 0x00; 0x00; 0x00;                        (* 0x0769 (+0x1cb): mov    $0x1,%ecx *)
  0x4c; 0x8d; 0x44; 0x24; 0x0c;                        (* 0x076e (+0x1d0): lea    0xc(%rsp),%r8 *)
  0xe8; 0xdf; 0xfa; 0xff; 0xff;                        (* 0x0773 (+0x1d5): call   0x0257 (tcalc_x86_ho_intern) *)
  0xeb; 0x03;                                          (* 0x0778 (+0x1da): jmp    0x077d (+0x1df) *)
  0x44; 0x89; 0xe0;                                    (* 0x077a (+0x1dc): mov    %r12d,%eax *)
  0x48; 0x83; 0xc4; 0x28;                              (* 0x077d (+0x1df): add    $0x28,%rsp *)
  0x41; 0x5f;                                          (* 0x0781 (+0x1e3): pop    %r15 *)
  0x41; 0x5e;                                          (* 0x0783 (+0x1e5): pop    %r14 *)
  0x41; 0x5d;                                          (* 0x0785 (+0x1e7): pop    %r13 *)
  0x41; 0x5c;                                          (* 0x0787 (+0x1e9): pop    %r12 *)
  0x5d;                                                (* 0x0789 (+0x1eb): pop    %rbp *)
  0x5b;                                                (* 0x078a (+0x1ec): pop    %rbx *)
  0xc3;                                                (* 0x078b (+0x1ed): ret *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff;            (* 0x078c (+0x1ee): mov    $-7,%rax *)
  0xc3                                                 (* 0x0793 (+0x1f5): ret *)
];;

let TCALC_X86_HO_SHIFT_BVAR_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_shift_bvar_mc;;
let BYTES_LOADED_HO_SHIFT_BVAR = prove_ho_slice_loaded 0x059e tcalc_x86_ho_shift_bvar_mc;;
let HO_SHIFT_BVAR_NONOVERLAP_SLICE = prove_ho_slice_nonoverlap 0x059e tcalc_x86_ho_shift_bvar_mc;;

(* ========================================================================= *)
(* Slice 11: tcalc_x86_ho_subst_bvar [0x0794 .. 0x09b1) (541 bytes)          *)
(* ========================================================================= *)

let tcalc_x86_ho_subst_bvar_mc =
  assert_elf_slice "tcalc_x86_ho_subst_bvar_mc" tcalc_x86_core_object 0x0794
[
  0x45; 0x31; 0xc0;                                    (* 0x0794 (+0x000): xor    %r8d,%r8d *)
  0x44; 0x3b; 0x87; 0xb8; 0x01; 0x00; 0x00;            (* 0x0797 (+0x003): cmp    0x1b8(%rdi),%r8d *)
  0x0f; 0x87; 0x05; 0x02; 0x00; 0x00;                  (* 0x079e (+0x00a): ja     0x09a9 (+0x215) *)
  0x53;                                                (* 0x07a4 (+0x010): push   %rbx *)
  0x55;                                                (* 0x07a5 (+0x011): push   %rbp *)
  0x41; 0x54;                                          (* 0x07a6 (+0x012): push   %r12 *)
  0x41; 0x55;                                          (* 0x07a8 (+0x014): push   %r13 *)
  0x41; 0x56;                                          (* 0x07aa (+0x016): push   %r14 *)
  0x41; 0x57;                                          (* 0x07ac (+0x018): push   %r15 *)
  0x48; 0x83; 0xec; 0x28;                              (* 0x07ae (+0x01a): sub    $0x28,%rsp *)
  0x48; 0x89; 0xfb;                                    (* 0x07b2 (+0x01e): mov    %rdi,%rbx *)
  0x41; 0x89; 0xf4;                                    (* 0x07b5 (+0x021): mov    %esi,%r12d *)
  0x89; 0x14; 0x24;                                    (* 0x07b8 (+0x024): mov    %edx,(%rsp) *)
  0x89; 0x4c; 0x24; 0x04;                              (* 0x07bb (+0x027): mov    %ecx,0x4(%rsp) *)
  0x44; 0x89; 0x44; 0x24; 0x08;                        (* 0x07bf (+0x02b): mov    %r8d,0x8(%rsp) *)
  0x44; 0x89; 0xe0;                                    (* 0x07c4 (+0x030): mov    %r12d,%eax *)
  0x48; 0x8d; 0x04; 0x80;                              (* 0x07c7 (+0x033): lea    (%rax,%rax,4),%rax *)
  0x48; 0xc1; 0xe0; 0x03;                              (* 0x07cb (+0x037): shl    $0x3,%rax *)
  0x48; 0x03; 0x03;                                    (* 0x07cf (+0x03b): add    (%rbx),%rax *)
  0x44; 0x0f; 0xb6; 0x08;                              (* 0x07d2 (+0x03e): movzbl (%rax),%r9d *)
  0x41; 0x83; 0xf9; 0x07;                              (* 0x07d6 (+0x042): cmp    $0x7,%r9d *)
  0x0f; 0x84; 0x1d; 0x01; 0x00; 0x00;                  (* 0x07da (+0x046): je     0x08fd (+0x169) *)
  0x41; 0x83; 0xf9; 0x08;                              (* 0x07e0 (+0x04c): cmp    $0x8,%r9d *)
  0x0f; 0x84; 0x3f; 0x01; 0x00; 0x00;                  (* 0x07e4 (+0x050): je     0x0929 (+0x195) *)
  0x41; 0x83; 0xf9; 0x00;                              (* 0x07ea (+0x056): cmp    $0x0,%r9d *)
  0x0f; 0x85; 0xa3; 0x01; 0x00; 0x00;                  (* 0x07ee (+0x05a): jne    0x0997 (+0x203) *)
  0x44; 0x8b; 0x68; 0x04;                              (* 0x07f4 (+0x060): mov    0x4(%rax),%r13d *)
  0x45; 0x85; 0xed;                                    (* 0x07f8 (+0x064): test   %r13d,%r13d *)
  0x0f; 0x84; 0x96; 0x01; 0x00; 0x00;                  (* 0x07fb (+0x067): je     0x0997 (+0x203) *)
  0x44; 0x89; 0x6c; 0x24; 0x10;                        (* 0x0801 (+0x06d): mov    %r13d,0x10(%rsp) *)
  0x44; 0x8b; 0x50; 0x08;                              (* 0x0806 (+0x072): mov    0x8(%rax),%r10d *)
  0x44; 0x89; 0x54; 0x24; 0x14;                        (* 0x080a (+0x076): mov    %r10d,0x14(%rsp) *)
  0x4c; 0x8b; 0x50; 0x18;                              (* 0x080f (+0x07b): mov    0x18(%rax),%r10 *)
  0x4c; 0x89; 0x54; 0x24; 0x18;                        (* 0x0813 (+0x07f): mov    %r10,0x18(%rsp) *)
  0x4c; 0x8b; 0xb3; 0x90; 0x01; 0x00; 0x00;            (* 0x0818 (+0x084): mov    0x190(%rbx),%r14 *)
  0x4c; 0x89; 0x74; 0x24; 0x20;                        (* 0x081f (+0x08b): mov    %r14,0x20(%rsp) *)
  0x4b; 0x8d; 0x04; 0x2e;                              (* 0x0824 (+0x090): lea    (%r14,%r13,1),%rax *)
  0x48; 0x3b; 0x83; 0x98; 0x01; 0x00; 0x00;            (* 0x0828 (+0x094): cmp    0x198(%rbx),%rax *)
  0x0f; 0x87; 0xbc; 0x00; 0x00; 0x00;                  (* 0x082f (+0x09b): ja     0x08f1 (+0x15d) *)
  0x48; 0x89; 0x83; 0x90; 0x01; 0x00; 0x00;            (* 0x0835 (+0x0a1): mov    %rax,0x190(%rbx) *)
  0xc7; 0x44; 0x24; 0x0c; 0x00; 0x00; 0x00; 0x00;      (* 0x083c (+0x0a8): movl   $0x0,0xc(%rsp) *)
  0x31; 0xed;                                          (* 0x0844 (+0x0b0): xor    %ebp,%ebp *)
  0x44; 0x39; 0xed;                                    (* 0x0846 (+0x0b2): cmp    %r13d,%ebp *)
  0x73; 0x4c;                                          (* 0x0849 (+0x0b5): jae    0x0897 (+0x103) *)
  0x8b; 0x44; 0x24; 0x14;                              (* 0x084b (+0x0b7): mov    0x14(%rsp),%eax *)
  0x01; 0xe8;                                          (* 0x084f (+0x0bb): add    %ebp,%eax *)
  0x48; 0x8b; 0x4b; 0x08;                              (* 0x0851 (+0x0bd): mov    0x8(%rbx),%rcx *)
  0x44; 0x8b; 0x3c; 0x81;                              (* 0x0855 (+0x0c1): mov    (%rcx,%rax,4),%r15d *)
  0x48; 0x89; 0xdf;                                    (* 0x0859 (+0x0c5): mov    %rbx,%rdi *)
  0x44; 0x89; 0xfe;                                    (* 0x085c (+0x0c8): mov    %r15d,%esi *)
  0x8b; 0x14; 0x24;                                    (* 0x085f (+0x0cb): mov    (%rsp),%edx *)
  0x8b; 0x4c; 0x24; 0x04;                              (* 0x0862 (+0x0ce): mov    0x4(%rsp),%ecx *)
  0x44; 0x8b; 0x44; 0x24; 0x08;                        (* 0x0866 (+0x0d2): mov    0x8(%rsp),%r8d *)
  0x41; 0xff; 0xc0;                                    (* 0x086b (+0x0d7): inc    %r8d *)
  0xe8; 0x24; 0xff; 0xff; 0xff;                        (* 0x086e (+0x0da): call   0x0797 (.Lho_subst_bvar_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x0873 (+0x0df): test   %rax,%rax *)
  0x78; 0x68;                                          (* 0x0876 (+0x0e2): js     0x08e0 (+0x14c) *)
  0x48; 0x8b; 0x8b; 0x88; 0x01; 0x00; 0x00;            (* 0x0878 (+0x0e4): mov    0x188(%rbx),%rcx *)
  0x49; 0x8d; 0x14; 0x2e;                              (* 0x087f (+0x0eb): lea    (%r14,%rbp,1),%rdx *)
  0x89; 0x04; 0x91;                                    (* 0x0883 (+0x0ef): mov    %eax,(%rcx,%rdx,4) *)
  0x44; 0x39; 0xf8;                                    (* 0x0886 (+0x0f2): cmp    %r15d,%eax *)
  0x74; 0x08;                                          (* 0x0889 (+0x0f5): je     0x0893 (+0x0ff) *)
  0xc7; 0x44; 0x24; 0x0c; 0x01; 0x00; 0x00; 0x00;      (* 0x088b (+0x0f7): movl   $0x1,0xc(%rsp) *)
  0xff; 0xc5;                                          (* 0x0893 (+0x0ff): inc    %ebp *)
  0xeb; 0xaf;                                          (* 0x0895 (+0x101): jmp    0x0846 (+0x0b2) *)
  0x83; 0x7c; 0x24; 0x0c; 0x00;                        (* 0x0897 (+0x103): cmpl   $0x0,0xc(%rsp) *)
  0x74; 0x31;                                          (* 0x089c (+0x108): je     0x08cf (+0x13b) *)
  0x4c; 0x8b; 0x83; 0x88; 0x01; 0x00; 0x00;            (* 0x089e (+0x10a): mov    0x188(%rbx),%r8 *)
  0x4f; 0x8d; 0x04; 0xb0;                              (* 0x08a5 (+0x111): lea    (%r8,%r14,4),%r8 *)
  0x48; 0x89; 0xdf;                                    (* 0x08a9 (+0x115): mov    %rbx,%rdi *)
  0xbe; 0x00; 0x00; 0x00; 0x00;                        (* 0x08ac (+0x118): mov    $0x0,%esi *)
  0x48; 0x8b; 0x54; 0x24; 0x18;                        (* 0x08b1 (+0x11d): mov    0x18(%rsp),%rdx *)
  0x44; 0x89; 0xe9;                                    (* 0x08b6 (+0x122): mov    %r13d,%ecx *)
  0xe8; 0x99; 0xf9; 0xff; 0xff;                        (* 0x08b9 (+0x125): call   0x0257 (tcalc_x86_ho_intern) *)
  0x48; 0x8b; 0x4c; 0x24; 0x20;                        (* 0x08be (+0x12a): mov    0x20(%rsp),%rcx *)
  0x48; 0x89; 0x8b; 0x90; 0x01; 0x00; 0x00;            (* 0x08c3 (+0x12f): mov    %rcx,0x190(%rbx) *)
  0xe9; 0xcb; 0x00; 0x00; 0x00;                        (* 0x08ca (+0x136): jmp    0x099a (+0x206) *)
  0x48; 0x8b; 0x4c; 0x24; 0x20;                        (* 0x08cf (+0x13b): mov    0x20(%rsp),%rcx *)
  0x48; 0x89; 0x8b; 0x90; 0x01; 0x00; 0x00;            (* 0x08d4 (+0x140): mov    %rcx,0x190(%rbx) *)
  0xe9; 0xb7; 0x00; 0x00; 0x00;                        (* 0x08db (+0x147): jmp    0x0997 (+0x203) *)
  0x48; 0x8b; 0x4c; 0x24; 0x20;                        (* 0x08e0 (+0x14c): mov    0x20(%rsp),%rcx *)
  0x48; 0x89; 0x8b; 0x90; 0x01; 0x00; 0x00;            (* 0x08e5 (+0x151): mov    %rcx,0x190(%rbx) *)
  0xe9; 0xa9; 0x00; 0x00; 0x00;                        (* 0x08ec (+0x158): jmp    0x099a (+0x206) *)
  0x48; 0xc7; 0xc0; 0xf0; 0xff; 0xff; 0xff;            (* 0x08f1 (+0x15d): mov    $-16,%rax *)
  0xe9; 0x9d; 0x00; 0x00; 0x00;                        (* 0x08f8 (+0x164): jmp    0x099a (+0x206) *)
  0x8b; 0x50; 0x18;                                    (* 0x08fd (+0x169): mov    0x18(%rax),%edx *)
  0x3b; 0x14; 0x24;                                    (* 0x0900 (+0x16c): cmp    (%rsp),%edx *)
  0x74; 0x1e;                                          (* 0x0903 (+0x16f): je     0x0923 (+0x18f) *)
  0x0f; 0x82; 0x8c; 0x00; 0x00; 0x00;                  (* 0x0905 (+0x171): jb     0x0997 (+0x203) *)
  0xff; 0xca;                                          (* 0x090b (+0x177): dec    %edx *)
  0x48; 0x89; 0xdf;                                    (* 0x090d (+0x179): mov    %rbx,%rdi *)
  0xbe; 0x07; 0x00; 0x00; 0x00;                        (* 0x0910 (+0x17c): mov    $0x7,%esi *)
  0x89; 0xd2;                                          (* 0x0915 (+0x181): mov    %edx,%edx *)
  0x31; 0xc9;                                          (* 0x0917 (+0x183): xor    %ecx,%ecx *)
  0x45; 0x31; 0xc0;                                    (* 0x0919 (+0x185): xor    %r8d,%r8d *)
  0xe8; 0x36; 0xf9; 0xff; 0xff;                        (* 0x091c (+0x188): call   0x0257 (tcalc_x86_ho_intern) *)
  0xeb; 0x77;                                          (* 0x0921 (+0x18d): jmp    0x099a (+0x206) *)
  0x8b; 0x44; 0x24; 0x04;                              (* 0x0923 (+0x18f): mov    0x4(%rsp),%eax *)
  0xeb; 0x71;                                          (* 0x0927 (+0x193): jmp    0x099a (+0x206) *)
  0x8b; 0x48; 0x08;                                    (* 0x0929 (+0x195): mov    0x8(%rax),%ecx *)
  0x48; 0x8b; 0x53; 0x08;                              (* 0x092c (+0x198): mov    0x8(%rbx),%rdx *)
  0x44; 0x8b; 0x3c; 0x8a;                              (* 0x0930 (+0x19c): mov    (%rdx,%rcx,4),%r15d *)
  0x48; 0x89; 0xdf;                                    (* 0x0934 (+0x1a0): mov    %rbx,%rdi *)
  0x8b; 0x74; 0x24; 0x04;                              (* 0x0937 (+0x1a3): mov    0x4(%rsp),%esi *)
  0xba; 0x01; 0x00; 0x00; 0x00;                        (* 0x093b (+0x1a7): mov    $0x1,%edx *)
  0x31; 0xc9;                                          (* 0x0940 (+0x1ac): xor    %ecx,%ecx *)
  0x44; 0x8b; 0x44; 0x24; 0x08;                        (* 0x0942 (+0x1ae): mov    0x8(%rsp),%r8d *)
  0x41; 0xff; 0xc0;                                    (* 0x0947 (+0x1b3): inc    %r8d *)
  0xe8; 0x52; 0xfc; 0xff; 0xff;                        (* 0x094a (+0x1b6): call   0x05a1 (.Lho_shift_bvar_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x094f (+0x1bb): test   %rax,%rax *)
  0x78; 0x46;                                          (* 0x0952 (+0x1be): js     0x099a (+0x206) *)
  0x48; 0x89; 0xdf;                                    (* 0x0954 (+0x1c0): mov    %rbx,%rdi *)
  0x44; 0x89; 0xfe;                                    (* 0x0957 (+0x1c3): mov    %r15d,%esi *)
  0x8b; 0x14; 0x24;                                    (* 0x095a (+0x1c6): mov    (%rsp),%edx *)
  0xff; 0xc2;                                          (* 0x095d (+0x1c9): inc    %edx *)
  0x89; 0xc1;                                          (* 0x095f (+0x1cb): mov    %eax,%ecx *)
  0x44; 0x8b; 0x44; 0x24; 0x08;                        (* 0x0961 (+0x1cd): mov    0x8(%rsp),%r8d *)
  0x41; 0xff; 0xc0;                                    (* 0x0966 (+0x1d2): inc    %r8d *)
  0xe8; 0x29; 0xfe; 0xff; 0xff;                        (* 0x0969 (+0x1d5): call   0x0797 (.Lho_subst_bvar_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x096e (+0x1da): test   %rax,%rax *)
  0x78; 0x27;                                          (* 0x0971 (+0x1dd): js     0x099a (+0x206) *)
  0x44; 0x39; 0xf8;                                    (* 0x0973 (+0x1df): cmp    %r15d,%eax *)
  0x74; 0x1f;                                          (* 0x0976 (+0x1e2): je     0x0997 (+0x203) *)
  0x89; 0x44; 0x24; 0x0c;                              (* 0x0978 (+0x1e4): mov    %eax,0xc(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x097c (+0x1e8): mov    %rbx,%rdi *)
  0xbe; 0x08; 0x00; 0x00; 0x00;                        (* 0x097f (+0x1eb): mov    $0x8,%esi *)
  0x31; 0xd2;                                          (* 0x0984 (+0x1f0): xor    %edx,%edx *)
  0xb9; 0x01; 0x00; 0x00; 0x00;                        (* 0x0986 (+0x1f2): mov    $0x1,%ecx *)
  0x4c; 0x8d; 0x44; 0x24; 0x0c;                        (* 0x098b (+0x1f7): lea    0xc(%rsp),%r8 *)
  0xe8; 0xc2; 0xf8; 0xff; 0xff;                        (* 0x0990 (+0x1fc): call   0x0257 (tcalc_x86_ho_intern) *)
  0xeb; 0x03;                                          (* 0x0995 (+0x201): jmp    0x099a (+0x206) *)
  0x44; 0x89; 0xe0;                                    (* 0x0997 (+0x203): mov    %r12d,%eax *)
  0x48; 0x83; 0xc4; 0x28;                              (* 0x099a (+0x206): add    $0x28,%rsp *)
  0x41; 0x5f;                                          (* 0x099e (+0x20a): pop    %r15 *)
  0x41; 0x5e;                                          (* 0x09a0 (+0x20c): pop    %r14 *)
  0x41; 0x5d;                                          (* 0x09a2 (+0x20e): pop    %r13 *)
  0x41; 0x5c;                                          (* 0x09a4 (+0x210): pop    %r12 *)
  0x5d;                                                (* 0x09a6 (+0x212): pop    %rbp *)
  0x5b;                                                (* 0x09a7 (+0x213): pop    %rbx *)
  0xc3;                                                (* 0x09a8 (+0x214): ret *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff;            (* 0x09a9 (+0x215): mov    $-7,%rax *)
  0xc3                                                 (* 0x09b0 (+0x21c): ret *)
];;

let TCALC_X86_HO_SUBST_BVAR_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_subst_bvar_mc;;
let BYTES_LOADED_HO_SUBST_BVAR = prove_ho_slice_loaded 0x0794 tcalc_x86_ho_subst_bvar_mc;;
let HO_SUBST_BVAR_NONOVERLAP_SLICE = prove_ho_slice_nonoverlap 0x0794 tcalc_x86_ho_subst_bvar_mc;;

(* ========================================================================= *)
(* Slice 12: tcalc_x86_ho_beta_reduce [0x09b1 .. 0x0bc1) (528 bytes)         *)
(* ========================================================================= *)

let tcalc_x86_ho_beta_reduce_mc =
  assert_elf_slice "tcalc_x86_ho_beta_reduce_mc" tcalc_x86_core_object 0x09b1
[
  0x53;                                                (* 0x09b1 (+0x000): push   %rbx *)
  0x55;                                                (* 0x09b2 (+0x001): push   %rbp *)
  0x41; 0x54;                                          (* 0x09b3 (+0x002): push   %r12 *)
  0x41; 0x55;                                          (* 0x09b5 (+0x004): push   %r13 *)
  0x41; 0x56;                                          (* 0x09b7 (+0x006): push   %r14 *)
  0x41; 0x57;                                          (* 0x09b9 (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x18;                              (* 0x09bb (+0x00a): sub    $0x18,%rsp *)
  0x48; 0x89; 0xfb;                                    (* 0x09bf (+0x00e): mov    %rdi,%rbx *)
  0x41; 0x89; 0xf4;                                    (* 0x09c2 (+0x011): mov    %esi,%r12d *)
  0x49; 0x89; 0xd5;                                    (* 0x09c5 (+0x014): mov    %rdx,%r13 *)
  0x41; 0x89; 0xce;                                    (* 0x09c8 (+0x017): mov    %ecx,%r14d *)
  0x31; 0xed;                                          (* 0x09cb (+0x01a): xor    %ebp,%ebp *)
  0x44; 0x39; 0xf5;                                    (* 0x09cd (+0x01c): cmp    %r14d,%ebp *)
  0x73; 0x3f;                                          (* 0x09d0 (+0x01f): jae    0x0a11 (+0x060) *)
  0x44; 0x89; 0xe0;                                    (* 0x09d2 (+0x021): mov    %r12d,%eax *)
  0x48; 0x8d; 0x04; 0x80;                              (* 0x09d5 (+0x024): lea    (%rax,%rax,4),%rax *)
  0x48; 0xc1; 0xe0; 0x03;                              (* 0x09d9 (+0x028): shl    $0x3,%rax *)
  0x48; 0x03; 0x03;                                    (* 0x09dd (+0x02c): add    (%rbx),%rax *)
  0x80; 0x38; 0x08;                                    (* 0x09e0 (+0x02f): cmpb   $0x8,(%rax) *)
  0x75; 0x34;                                          (* 0x09e3 (+0x032): jne    0x0a19 (+0x068) *)
  0x8b; 0x48; 0x08;                                    (* 0x09e5 (+0x034): mov    0x8(%rax),%ecx *)
  0x48; 0x8b; 0x53; 0x08;                              (* 0x09e8 (+0x037): mov    0x8(%rbx),%rdx *)
  0x8b; 0x34; 0x8a;                                    (* 0x09ec (+0x03b): mov    (%rdx,%rcx,4),%esi *)
  0x41; 0x8b; 0x4c; 0xad; 0x00;                        (* 0x09ef (+0x03e): mov    0x0(%r13,%rbp,4),%ecx *)
  0x48; 0x89; 0xdf;                                    (* 0x09f4 (+0x043): mov    %rbx,%rdi *)
  0x31; 0xd2;                                          (* 0x09f7 (+0x046): xor    %edx,%edx *)
  0x45; 0x31; 0xc0;                                    (* 0x09f9 (+0x048): xor    %r8d,%r8d *)
  0xe8; 0x96; 0xfd; 0xff; 0xff;                        (* 0x09fc (+0x04b): call   0x0797 (.Lho_subst_bvar_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x0a01 (+0x050): test   %rax,%rax *)
  0x0f; 0x88; 0xa8; 0x01; 0x00; 0x00;                  (* 0x0a04 (+0x053): js     0x0bb2 (+0x201) *)
  0x41; 0x89; 0xc4;                                    (* 0x0a0a (+0x059): mov    %eax,%r12d *)
  0xff; 0xc5;                                          (* 0x0a0d (+0x05c): inc    %ebp *)
  0xeb; 0xbc;                                          (* 0x0a0f (+0x05e): jmp    0x09cd (+0x01c) *)
  0x44; 0x89; 0xe0;                                    (* 0x0a11 (+0x060): mov    %r12d,%eax *)
  0xe9; 0x99; 0x01; 0x00; 0x00;                        (* 0x0a14 (+0x063): jmp    0x0bb2 (+0x201) *)
  0x45; 0x89; 0xf7;                                    (* 0x0a19 (+0x068): mov    %r14d,%r15d *)
  0x41; 0x29; 0xef;                                    (* 0x0a1c (+0x06b): sub    %ebp,%r15d *)
  0x44; 0x89; 0xe0;                                    (* 0x0a1f (+0x06e): mov    %r12d,%eax *)
  0x4c; 0x8d; 0x04; 0x80;                              (* 0x0a22 (+0x071): lea    (%rax,%rax,4),%r8 *)
  0x49; 0xc1; 0xe0; 0x03;                              (* 0x0a26 (+0x075): shl    $0x3,%r8 *)
  0x4c; 0x03; 0x03;                                    (* 0x0a2a (+0x079): add    (%rbx),%r8 *)
  0x41; 0x80; 0x38; 0x00;                              (* 0x0a2d (+0x07c): cmpb   $0x0,(%r8) *)
  0x0f; 0x85; 0xe2; 0x00; 0x00; 0x00;                  (* 0x0a31 (+0x080): jne    0x0b19 (+0x168) *)
  0x49; 0x8b; 0x70; 0x18;                              (* 0x0a37 (+0x086): mov    0x18(%r8),%rsi *)
  0x48; 0x89; 0xdf;                                    (* 0x0a3b (+0x08a): mov    %rbx,%rdi *)
  0xe8; 0xbe; 0xf6; 0xff; 0xff;                        (* 0x0a3e (+0x08d): call   0x0101 (.Lho_is_apply) *)
  0x85; 0xc0;                                          (* 0x0a43 (+0x092): test   %eax,%eax *)
  0x0f; 0x84; 0xce; 0x00; 0x00; 0x00;                  (* 0x0a45 (+0x094): je     0x0b19 (+0x168) *)
  0x44; 0x89; 0xe0;                                    (* 0x0a4b (+0x09a): mov    %r12d,%eax *)
  0x4c; 0x8d; 0x04; 0x80;                              (* 0x0a4e (+0x09d): lea    (%rax,%rax,4),%r8 *)
  0x49; 0xc1; 0xe0; 0x03;                              (* 0x0a52 (+0x0a1): shl    $0x3,%r8 *)
  0x4c; 0x03; 0x03;                                    (* 0x0a56 (+0x0a5): add    (%rbx),%r8 *)
  0x41; 0x8b; 0x48; 0x04;                              (* 0x0a59 (+0x0a8): mov    0x4(%r8),%ecx *)
  0x85; 0xc9;                                          (* 0x0a5d (+0x0ac): test   %ecx,%ecx *)
  0x0f; 0x84; 0xb4; 0x00; 0x00; 0x00;                  (* 0x0a5f (+0x0ae): je     0x0b19 (+0x168) *)
  0x42; 0x8d; 0x14; 0x39;                              (* 0x0a65 (+0x0b4): lea    (%rcx,%r15,1),%edx *)
  0x83; 0xfa; 0x21;                                    (* 0x0a69 (+0x0b8): cmp    $0x21,%edx *)
  0x0f; 0x87; 0x39; 0x01; 0x00; 0x00;                  (* 0x0a6c (+0x0bb): ja     0x0bab (+0x1fa) *)
  0x48; 0x8b; 0x83; 0x40; 0x01; 0x00; 0x00;            (* 0x0a72 (+0x0c1): mov    0x140(%rbx),%rax *)
  0x48; 0x85; 0xc0;                                    (* 0x0a79 (+0x0c8): test   %rax,%rax *)
  0x0f; 0x84; 0x29; 0x01; 0x00; 0x00;                  (* 0x0a7c (+0x0cb): je     0x0bab (+0x1fa) *)
  0x44; 0x8b; 0x0c; 0x90;                              (* 0x0a82 (+0x0d1): mov    (%rax,%rdx,4),%r9d *)
  0x41; 0x83; 0xf9; 0xff;                              (* 0x0a86 (+0x0d5): cmp    $0xffffffff,%r9d *)
  0x0f; 0x84; 0x1b; 0x01; 0x00; 0x00;                  (* 0x0a8a (+0x0d9): je     0x0bab (+0x1fa) *)
  0x4c; 0x8b; 0x93; 0x90; 0x01; 0x00; 0x00;            (* 0x0a90 (+0x0df): mov    0x190(%rbx),%r10 *)
  0x4c; 0x89; 0x14; 0x24;                              (* 0x0a97 (+0x0e6): mov    %r10,(%rsp) *)
  0x49; 0x8d; 0x04; 0x12;                              (* 0x0a9b (+0x0ea): lea    (%r10,%rdx,1),%rax *)
  0x48; 0x3b; 0x83; 0x98; 0x01; 0x00; 0x00;            (* 0x0a9f (+0x0ee): cmp    0x198(%rbx),%rax *)
  0x0f; 0x87; 0xf6; 0x00; 0x00; 0x00;                  (* 0x0aa6 (+0x0f5): ja     0x0ba2 (+0x1f1) *)
  0x48; 0x89; 0x83; 0x90; 0x01; 0x00; 0x00;            (* 0x0aac (+0x0fb): mov    %rax,0x190(%rbx) *)
  0x4c; 0x8b; 0x9b; 0x88; 0x01; 0x00; 0x00;            (* 0x0ab3 (+0x102): mov    0x188(%rbx),%r11 *)
  0x4f; 0x8d; 0x1c; 0x93;                              (* 0x0aba (+0x109): lea    (%r11,%r10,4),%r11 *)
  0x41; 0x8b; 0x40; 0x08;                              (* 0x0abe (+0x10d): mov    0x8(%r8),%eax *)
  0x48; 0x8b; 0x73; 0x08;                              (* 0x0ac2 (+0x111): mov    0x8(%rbx),%rsi *)
  0x31; 0xff;                                          (* 0x0ac6 (+0x115): xor    %edi,%edi *)
  0x44; 0x8d; 0x14; 0x38;                              (* 0x0ac8 (+0x117): lea    (%rax,%rdi,1),%r10d *)
  0x46; 0x8b; 0x14; 0x96;                              (* 0x0acc (+0x11b): mov    (%rsi,%r10,4),%r10d *)
  0x45; 0x89; 0x14; 0xbb;                              (* 0x0ad0 (+0x11f): mov    %r10d,(%r11,%rdi,4) *)
  0xff; 0xc7;                                          (* 0x0ad4 (+0x123): inc    %edi *)
  0x39; 0xcf;                                          (* 0x0ad6 (+0x125): cmp    %ecx,%edi *)
  0x72; 0xee;                                          (* 0x0ad8 (+0x127): jb     0x0ac8 (+0x117) *)
  0x31; 0xff;                                          (* 0x0ada (+0x129): xor    %edi,%edi *)
  0x8d; 0x44; 0x3d; 0x00;                              (* 0x0adc (+0x12b): lea    0x0(%rbp,%rdi,1),%eax *)
  0x41; 0x8b; 0x44; 0x85; 0x00;                        (* 0x0ae0 (+0x12f): mov    0x0(%r13,%rax,4),%eax *)
  0x44; 0x8d; 0x14; 0x39;                              (* 0x0ae5 (+0x134): lea    (%rcx,%rdi,1),%r10d *)
  0x43; 0x89; 0x04; 0x93;                              (* 0x0ae9 (+0x138): mov    %eax,(%r11,%r10,4) *)
  0xff; 0xc7;                                          (* 0x0aed (+0x13c): inc    %edi *)
  0x44; 0x39; 0xff;                                    (* 0x0aef (+0x13e): cmp    %r15d,%edi *)
  0x72; 0xe8;                                          (* 0x0af2 (+0x141): jb     0x0adc (+0x12b) *)
  0x48; 0x89; 0xdf;                                    (* 0x0af4 (+0x143): mov    %rbx,%rdi *)
  0xbe; 0x00; 0x00; 0x00; 0x00;                        (* 0x0af7 (+0x146): mov    $0x0,%esi *)
  0x89; 0xd1;                                          (* 0x0afc (+0x14b): mov    %edx,%ecx *)
  0x44; 0x89; 0xca;                                    (* 0x0afe (+0x14d): mov    %r9d,%edx *)
  0x4d; 0x89; 0xd8;                                    (* 0x0b01 (+0x150): mov    %r11,%r8 *)
  0xe8; 0x4e; 0xf7; 0xff; 0xff;                        (* 0x0b04 (+0x153): call   0x0257 (tcalc_x86_ho_intern) *)
  0x48; 0x8b; 0x0c; 0x24;                              (* 0x0b09 (+0x158): mov    (%rsp),%rcx *)
  0x48; 0x89; 0x8b; 0x90; 0x01; 0x00; 0x00;            (* 0x0b0d (+0x15c): mov    %rcx,0x190(%rbx) *)
  0xe9; 0x99; 0x00; 0x00; 0x00;                        (* 0x0b14 (+0x163): jmp    0x0bb2 (+0x201) *)
  0x41; 0x8d; 0x57; 0x01;                              (* 0x0b19 (+0x168): lea    0x1(%r15),%edx *)
  0x83; 0xfa; 0x21;                                    (* 0x0b1d (+0x16c): cmp    $0x21,%edx *)
  0x0f; 0x87; 0x85; 0x00; 0x00; 0x00;                  (* 0x0b20 (+0x16f): ja     0x0bab (+0x1fa) *)
  0x48; 0x8b; 0x83; 0x40; 0x01; 0x00; 0x00;            (* 0x0b26 (+0x175): mov    0x140(%rbx),%rax *)
  0x48; 0x85; 0xc0;                                    (* 0x0b2d (+0x17c): test   %rax,%rax *)
  0x74; 0x79;                                          (* 0x0b30 (+0x17f): je     0x0bab (+0x1fa) *)
  0x44; 0x8b; 0x0c; 0x90;                              (* 0x0b32 (+0x181): mov    (%rax,%rdx,4),%r9d *)
  0x41; 0x83; 0xf9; 0xff;                              (* 0x0b36 (+0x185): cmp    $0xffffffff,%r9d *)
  0x74; 0x6f;                                          (* 0x0b3a (+0x189): je     0x0bab (+0x1fa) *)
  0x4c; 0x8b; 0x93; 0x90; 0x01; 0x00; 0x00;            (* 0x0b3c (+0x18b): mov    0x190(%rbx),%r10 *)
  0x4c; 0x89; 0x14; 0x24;                              (* 0x0b43 (+0x192): mov    %r10,(%rsp) *)
  0x49; 0x8d; 0x04; 0x12;                              (* 0x0b47 (+0x196): lea    (%r10,%rdx,1),%rax *)
  0x48; 0x3b; 0x83; 0x98; 0x01; 0x00; 0x00;            (* 0x0b4b (+0x19a): cmp    0x198(%rbx),%rax *)
  0x77; 0x4e;                                          (* 0x0b52 (+0x1a1): ja     0x0ba2 (+0x1f1) *)
  0x48; 0x89; 0x83; 0x90; 0x01; 0x00; 0x00;            (* 0x0b54 (+0x1a3): mov    %rax,0x190(%rbx) *)
  0x4c; 0x8b; 0x9b; 0x88; 0x01; 0x00; 0x00;            (* 0x0b5b (+0x1aa): mov    0x188(%rbx),%r11 *)
  0x4f; 0x8d; 0x1c; 0x93;                              (* 0x0b62 (+0x1b1): lea    (%r11,%r10,4),%r11 *)
  0x45; 0x89; 0x23;                                    (* 0x0b66 (+0x1b5): mov    %r12d,(%r11) *)
  0x31; 0xff;                                          (* 0x0b69 (+0x1b8): xor    %edi,%edi *)
  0x8d; 0x44; 0x3d; 0x00;                              (* 0x0b6b (+0x1ba): lea    0x0(%rbp,%rdi,1),%eax *)
  0x41; 0x8b; 0x44; 0x85; 0x00;                        (* 0x0b6f (+0x1be): mov    0x0(%r13,%rax,4),%eax *)
  0x41; 0x89; 0x44; 0xbb; 0x04;                        (* 0x0b74 (+0x1c3): mov    %eax,0x4(%r11,%rdi,4) *)
  0xff; 0xc7;                                          (* 0x0b79 (+0x1c8): inc    %edi *)
  0x44; 0x39; 0xff;                                    (* 0x0b7b (+0x1ca): cmp    %r15d,%edi *)
  0x72; 0xeb;                                          (* 0x0b7e (+0x1cd): jb     0x0b6b (+0x1ba) *)
  0x48; 0x89; 0xdf;                                    (* 0x0b80 (+0x1cf): mov    %rbx,%rdi *)
  0xbe; 0x00; 0x00; 0x00; 0x00;                        (* 0x0b83 (+0x1d2): mov    $0x0,%esi *)
  0x89; 0xd1;                                          (* 0x0b88 (+0x1d7): mov    %edx,%ecx *)
  0x44; 0x89; 0xca;                                    (* 0x0b8a (+0x1d9): mov    %r9d,%edx *)
  0x4d; 0x89; 0xd8;                                    (* 0x0b8d (+0x1dc): mov    %r11,%r8 *)
  0xe8; 0xc2; 0xf6; 0xff; 0xff;                        (* 0x0b90 (+0x1df): call   0x0257 (tcalc_x86_ho_intern) *)
  0x48; 0x8b; 0x0c; 0x24;                              (* 0x0b95 (+0x1e4): mov    (%rsp),%rcx *)
  0x48; 0x89; 0x8b; 0x90; 0x01; 0x00; 0x00;            (* 0x0b99 (+0x1e8): mov    %rcx,0x190(%rbx) *)
  0xeb; 0x10;                                          (* 0x0ba0 (+0x1ef): jmp    0x0bb2 (+0x201) *)
  0x48; 0xc7; 0xc0; 0xf0; 0xff; 0xff; 0xff;            (* 0x0ba2 (+0x1f1): mov    $-16,%rax *)
  0xeb; 0x07;                                          (* 0x0ba9 (+0x1f8): jmp    0x0bb2 (+0x201) *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff;            (* 0x0bab (+0x1fa): mov    $-7,%rax *)
  0x48; 0x83; 0xc4; 0x18;                              (* 0x0bb2 (+0x201): add    $0x18,%rsp *)
  0x41; 0x5f;                                          (* 0x0bb6 (+0x205): pop    %r15 *)
  0x41; 0x5e;                                          (* 0x0bb8 (+0x207): pop    %r14 *)
  0x41; 0x5d;                                          (* 0x0bba (+0x209): pop    %r13 *)
  0x41; 0x5c;                                          (* 0x0bbc (+0x20b): pop    %r12 *)
  0x5d;                                                (* 0x0bbe (+0x20d): pop    %rbp *)
  0x5b;                                                (* 0x0bbf (+0x20e): pop    %rbx *)
  0xc3                                                 (* 0x0bc0 (+0x20f): ret *)
];;

let TCALC_X86_HO_BETA_REDUCE_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_beta_reduce_mc;;
let BYTES_LOADED_HO_BETA_REDUCE = prove_ho_slice_loaded 0x09b1 tcalc_x86_ho_beta_reduce_mc;;
let HO_BETA_REDUCE_NONOVERLAP_SLICE = prove_ho_slice_nonoverlap 0x09b1 tcalc_x86_ho_beta_reduce_mc;;

(* ========================================================================= *)
(* Compositional contracts for shift_bvar, subst_bvar, and beta_reduce       *)
(* ========================================================================= *)

let ho_shift_bvar_contract = new_definition
 `ho_shift_bvar_contract (pc:num) (ho:int64) (st_sz:num)
                         (shift_f:A->int32->int32->int32->int32->int64#A)
                         (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A t:int32 delta:int32 cutoff:int32 depth:int32
     stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ensures x86
        (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
             read RIP s = word (pc + 0x05a1) /\
             read RSP s = stk_p /\ read (memory :> bytes64 stk_p) s = ret /\
             read RDI s = ho /\ read ESI s = t /\ read EDX s = delta /\
             read ECX s = cutoff /\ read R8D s = depth /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add stk_p (word 8) /\
             read RAX s = FST (shift_f st t delta cutoff depth) /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem (SND (shift_f st t delta cutoff depth)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word st_sz), st_sz)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let ho_subst_bvar_contract = new_definition
 `ho_subst_bvar_contract (pc:num) (ho:int64) (st_sz:num)
                         (subst_f:A->int32->int32->int32->int32->int64#A)
                         (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A t:int32 idx:int32 repl:int32 depth:int32
     stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ensures x86
        (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
             read RIP s = word (pc + 0x0797) /\
             read RSP s = stk_p /\ read (memory :> bytes64 stk_p) s = ret /\
             read RDI s = ho /\ read ESI s = t /\ read EDX s = idx /\
             read ECX s = repl /\ read R8D s = depth /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add stk_p (word 8) /\
             read RAX s = FST (subst_f st t idx repl depth) /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem (SND (subst_f st t idx repl depth)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word st_sz), st_sz)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let ho_beta_reduce_contract = new_definition
 `ho_beta_reduce_contract (pc:num) (ho:int64) (st_sz:num)
                          (beta_f:A->int32->(num->int32)->int32->int64#A)
                          (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A fn_t:int32 args_p:int64 args_fn:num->int32 nargs:int32
     stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      nonoverlapping (word_sub stk_p (word st_sz), st_sz + 8) (args_p, 4 * val nargs)
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                 read RIP s = word (pc + 0x09b1) /\
                 read RSP s = stk_p /\ read (memory :> bytes64 stk_p) s = ret /\
                 read RDI s = ho /\ read ESI s = fn_t /\ read RDX s = args_p /\ read ECX s = nargs /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j) /\
                 ho_mem st s)
            (\s. read RIP s = ret /\
                 read RSP s = word_add stk_p (word 8) /\
                 read RAX s = FST (beta_f st fn_t args_fn nargs) /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 ho_mem (SND (beta_f st fn_t args_fn nargs)) s)
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (word_sub stk_p (word st_sz), st_sz)] ,,
             ws_frame ,,
             MAYCHANGE [events])`;;

(* ========================================================================= *)
(* Pure specifications of shift_bvar, subst_bvar, and beta_reduce            *)
(* ========================================================================= *)

let ho_shift_app_loop_spec = new_recursive_definition num_RECURSION
 `(ho_shift_app_loop_spec 0 (rec_f:A->int32->int32->int32->int32->int64#A)
                          (argv_of:A->num->int32) (scr_set:A->num->int32->A)
                          (base_off:num) (scr_base:num) (i:num)
                          (delta:int32) (cutoff:int32) (depth:int32)
                          (changed:bool) (st:A) =
     (word 1:int64, changed, st)) /\
  (ho_shift_app_loop_spec (SUC rem_n) rec_f argv_of scr_set base_off scr_base i
                          delta cutoff depth changed st =
     let ch_v = argv_of st (base_off + i) in
     let r = rec_f st ch_v delta cutoff (word_add depth (word 1)) in
     if ival (FST r) < &0 then (FST r, changed, SND r)
     else
       let ch_v' = word_zx (FST r) in
       let st1 = scr_set (SND r) (scr_base + i) ch_v' in
       let chg1 <=> changed \/ ~(ch_v' = ch_v) in
       ho_shift_app_loop_spec rem_n rec_f argv_of scr_set base_off scr_base (SUC i)
                              delta cutoff depth chg1 st1)`;;

let ho_shift_bvar_step_spec = new_definition
 `ho_shift_bvar_step_spec
    (depth_lim:int32) (capscratch:int64)
    (nk_of:A->int32->byte) (nna_of:A->int32->int32) (naoff_of:A->int32->int32)
    (nv_of:A->int32->int64) (argv_of:A->num->int32)
    (sp_of:A->int64) (sp_set:A->int64->A) (scr_set:A->num->int32->A) (scr_slice:A->num->num->int32)
    (intern_f:A->int32->int64->int32->(num->int32)->int64#A)
    (rec_f:A->int32->int32->int32->int32->int64#A)
    (st:A) (t:int32) (delta:int32) (cutoff:int32) (depth:int32) : int64#A =
    if delta = word 0 then (word_zx t, st)
    else if val depth_lim < val depth then (word 0xfffffffffffffff9, st)
    else
      let k = nk_of st t in
      if k = word 7 then
        let bv:int32 = word_zx (nv_of st t) in
        if val bv < val cutoff then (word_zx t, st)
        else intern_f st (word 7) (word_zx (word_add bv delta)) (word 0) (\j. word 0)
      else if k = word 8 then
        let body = argv_of st (val (naoff_of st t)) in
        let r = rec_f st body delta (word_add cutoff (word 1)) (word_add depth (word 1)) in
        if ival (FST r) < &0 then r
        else if word_zx (FST r) = body then (word_zx t, SND r)
        else intern_f (SND r) (word 8) (word 0) (word 1) (\j. word_zx (FST r))
      else if k = word 0 /\ ~(nna_of st t = word 0) then
        let na = nna_of st t in
        let saved = sp_of st in
        if val capscratch < val saved + val na then (word 0xfffffffffffffff0, st)
        else
          let st0 = sp_set st (word_add saved (word_zx na)) in
          let lr = ho_shift_app_loop_spec (val na) rec_f argv_of scr_set
                     (val (naoff_of st t)) (val saved) 0 delta cutoff depth F st0 in
          if ival (FST lr) < &0 then (FST lr, sp_set (SND (SND lr)) saved)
          else if ~(FST (SND lr)) then (word_zx t, sp_set (SND (SND lr)) saved)
          else
            let ir = intern_f (SND (SND lr)) (word 0) (nv_of st t) na (scr_slice (SND (SND lr)) (val saved)) in
            (FST ir, sp_set (SND ir) saved)
      else (word_zx t, st)`;;

let ho_subst_bvar_step_spec = new_definition
 `ho_subst_bvar_step_spec
    (depth_lim:int32) (capscratch:int64)
    (nk_of:A->int32->byte) (nna_of:A->int32->int32) (naoff_of:A->int32->int32)
    (nv_of:A->int32->int64) (argv_of:A->num->int32)
    (sp_of:A->int64) (sp_set:A->int64->A) (scr_set:A->num->int32->A) (scr_slice:A->num->num->int32)
    (intern_f:A->int32->int64->int32->(num->int32)->int64#A)
    (shift_f:A->int32->int32->int32->int32->int64#A)
    (rec_f:A->int32->int32->int32->int32->int64#A)
    (st:A) (t:int32) (idx:int32) (repl:int32) (depth:int32) : int64#A =
    if val depth_lim < val depth then (word 0xfffffffffffffff9, st)
    else
      let k = nk_of st t in
      if k = word 7 then
        let bv:int32 = word_zx (nv_of st t) in
        if bv = idx then (word_zx repl, st)
        else if val bv < val idx then (word_zx t, st)
        else intern_f st (word 7) (word_zx (word_sub bv (word 1))) (word 0) (\j. word 0)
      else if k = word 8 then
        let body = argv_of st (val (naoff_of st t)) in
        let sr = shift_f st repl (word 1) (word 0) (word_add depth (word 1)) in
        if ival (FST sr) < &0 then sr
        else
          let r = rec_f (SND sr) body (word_add idx (word 1)) (word_zx (FST sr)) (word_add depth (word 1)) in
          if ival (FST r) < &0 then r
          else if word_zx (FST r) = body then (word_zx t, SND r)
          else intern_f (SND r) (word 8) (word 0) (word 1) (\j. word_zx (FST r))
      else if k = word 0 /\ ~(nna_of st t = word 0) then
        let na = nna_of st t in
        let saved = sp_of st in
        if val capscratch < val saved + val na then (word 0xfffffffffffffff0, st)
        else
          let st0 = sp_set st (word_add saved (word_zx na)) in
          let lr = ho_shift_app_loop_spec (val na) rec_f argv_of scr_set
                     (val (naoff_of st t)) (val saved) 0 idx repl depth F st0 in
          if ival (FST lr) < &0 then (FST lr, sp_set (SND (SND lr)) saved)
          else if ~(FST (SND lr)) then (word_zx t, sp_set (SND (SND lr)) saved)
          else
            let ir = intern_f (SND (SND lr)) (word 0) (nv_of st t) na (scr_slice (SND (SND lr)) (val saved)) in
            (FST ir, sp_set (SND ir) saved)
      else (word_zx t, st)`;;

(* Beta-reduction loop over LAM heads: consumes pos..nargs-1 while cur is LAM *)
let ho_beta_lam_loop_spec = new_recursive_definition num_RECURSION
 `(ho_beta_lam_loop_spec 0 (nk_of:A->int32->byte) (naoff_of:A->int32->int32)
                         (argv_of:A->num->int32)
                         (subst_f:A->int32->int32->int32->int32->int64#A)
                         (args_fn:num->int32) (pos:num) (cur:int32) (st:A) =
     (word 1:int64, pos, cur, st)) /\
  (ho_beta_lam_loop_spec (SUC rem_n) nk_of naoff_of argv_of subst_f args_fn pos cur st =
     if ~(nk_of st cur = word 8) then (word 1:int64, pos, cur, st)
     else
       let body = argv_of st (val (naoff_of st cur)) in
       let r = subst_f st body (word 0) (args_fn pos) (word 0) in
       if ival (FST r) < &0 then (FST r, pos, cur, SND r)
       else ho_beta_lam_loop_spec rem_n nk_of naoff_of argv_of subst_f args_fn (SUC pos) (word_zx (FST r)) (SND r))`;;

let ho_beta_rem_spec = new_definition
 `ho_beta_rem_spec
    (capscratch:int64) (nsyms:int64) (is_app_p:int64) (ia_fn:int64->byte)
    (apply_syms_p:int64) (asym_fn:num->int32)
    (nk_of:A->int32->byte) (nna_of:A->int32->int32) (naoff_of:A->int32->int32)
    (nv_of:A->int32->int64) (argv_of:A->num->int32)
    (sp_of:A->int64) (sp_set:A->int64->A)
    (intern_f:A->int32->int64->int32->(num->int32)->int64#A)
    (args_fn:num->int32) (pos:num) (rem_n:num) (cur:int32) (st:A) : int64#A =
    let is_flat <=>
      nk_of st cur = word 0 /\
      val (nv_of st cur) < val nsyms /\ ~(is_app_p = word 0) /\ ~(ia_fn (nv_of st cur) = word 0) /\
      ~(nna_of st cur = word 0) in
    let prev = if is_flat then val (nna_of st cur) else 1 in
    let total = prev + rem_n in
    if 33 < total \/ apply_syms_p = word 0 \/ asym_fn total = word 0xffffffff then (word 0xfffffffffffffff9, st)
    else
      let saved = sp_of st in
      if val capscratch < val saved + total then (word 0xfffffffffffffff0, st)
      else
        let flat_args =
          if is_flat then (\k. if k < prev then argv_of st (val (naoff_of st cur) + k) else args_fn (pos + (k - prev)))
          else (\k. if k = 0 then cur else args_fn (pos + (k - 1))) in
        let ir = intern_f (sp_set st (word_add saved (word total))) (word 0) (word_zx (asym_fn total)) (word total) flat_args in
        (FST ir, sp_set (SND ir) saved)`;;

let ho_beta_reduce_spec = new_definition
 `ho_beta_reduce_spec
    (capscratch:int64) (nsyms:int64) (is_app_p:int64) (ia_fn:int64->byte)
    (apply_syms_p:int64) (asym_fn:num->int32)
    (nk_of:A->int32->byte) (nna_of:A->int32->int32) (naoff_of:A->int32->int32)
    (nv_of:A->int32->int64) (argv_of:A->num->int32)
    (sp_of:A->int64) (sp_set:A->int64->A)
    (subst_f:A->int32->int32->int32->int32->int64#A)
    (intern_f:A->int32->int64->int32->(num->int32)->int64#A)
    (st:A) (fn_t:int32) (args_fn:num->int32) (nargs:int32) : int64#A =
    let lr = ho_beta_lam_loop_spec (val nargs) nk_of naoff_of argv_of subst_f args_fn 0 fn_t st in
    let lrc = FST lr in
    let pos = FST (SND lr) in
    let cur = FST (SND (SND lr)) in
    let st1 = SND (SND (SND lr)) in
    if ival lrc < &0 then (lrc, st1)
    else if val nargs <= pos then (word_zx cur, st1)
    else ho_beta_rem_spec capscratch nsyms is_app_p ia_fn apply_syms_p asym_fn
           nk_of nna_of naoff_of nv_of argv_of sp_of sp_set intern_f
           args_fn pos (val nargs - pos) cur st1`;;

(* ========================================================================= *)
(* Fast-path & depth-bound machine-code proofs for Slices 10, 11, 12         *)
(* ========================================================================= *)

(* Entry wrapper: tcalc_x86_ho_shift_bvar sets depth = 0 and enters _rec *)
let TCALC_X86_HO_SHIFT_BVAR_ENTRY = prove
 (`!pc ho t delta cutoff stackpointer returnaddress.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x059e)) tcalc_x86_ho_shift_bvar_mc /\
            read RIP s = word (pc + 0x059e) /\
            read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RDI s = ho /\ read ESI s = t /\ read EDX s = delta /\ read ECX s = cutoff)
       (\s. read RIP s = word (pc + 0x05a1) /\
            read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RDI s = ho /\ read ESI s = t /\ read EDX s = delta /\
            read ECX s = cutoff /\ read R8 s = word 0)
       (MAYCHANGE [RIP; R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_sb = pc + 0x059e` THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_SHIFT_BVAR_EXEC [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_XOR_REFL] THEN
  EXPAND_TAC "pc_sb" THEN WORD_PC_TAC);;

(* Fast path 1: delta = 0 returns term immediately with 0 memory writes *)
let TCALC_X86_HO_SHIFT_BVAR_DELTA0 = prove
 (`!pc ho t cutoff depth stackpointer returnaddress.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x059e)) tcalc_x86_ho_shift_bvar_mc /\
            read RIP s = word (pc + 0x05a1) /\
            read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RDI s = ho /\ read ESI s = t /\ read EDX s = word 0 /\
            read ECX s = cutoff /\ read R8D s = depth)
       (\s. read RIP s = returnaddress /\
            read RSP s = word_add stackpointer (word 8) /\
            read RAX s = word_zx t)
       (MAYCHANGE [RIP; RSP; RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_sb = pc + 0x059e` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_sb + 0x003)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sb" THEN WORD_PC_TAC; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_SHIFT_BVAR_EXEC (1--2) THEN
  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_SHIFT_BVAR_EXEC (3--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]);;

(* Fast path 2: depth > ho_depth_lim returns TC_NEEDS_HOST (-7) with 0 memory writes *)
let TCALC_X86_HO_SHIFT_BVAR_DEPTH = prove
 (`!pc ho t delta cutoff depth depth_lim stackpointer returnaddress.
     ~(delta = word 0) /\ val depth_lim < val depth
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x059e)) tcalc_x86_ho_shift_bvar_mc /\
                read RIP s = word (pc + 0x05a1) /\
                read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ho /\ read ESI s = t /\ read EDX s = delta /\
                read ECX s = cutoff /\ read R8D s = depth /\
                read (memory :> bytes32 (word_add ho (word 440))) s = depth_lim)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = word 0xfffffffffffffff9)
           (MAYCHANGE [RIP; RSP; RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_sb = pc + 0x059e` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_sb + 0x003)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sb" THEN WORD_PC_TAC; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_SHIFT_BVAR_EXEC (1--2) THEN
  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_SHIFT_BVAR_EXEC (3--4) THEN
  RESOLVE_RIP_TAC[CMP32_CF_EQ; JA_SIMP; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_SHIFT_BVAR_EXEC (5--6) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* Shared epilogue for shift_bvar (+0x1df -> ret) *)
let TCALC_X86_HO_SHIFT_BVAR_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x059e)) tcalc_x86_ho_shift_bvar_mc /\
            read RIP s = word (pc + 0x077d) /\
            read RSP s = word_sub stackpointer (word 88) /\
            read RAX s = rv /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress)
       (\s. read RIP s = returnaddress /\
            read RSP s = word_add stackpointer (word 8) /\
            read RAX s = rv /\
            read RBX s = rbx0 /\ read RBP s = rbp0 /\
            read R12 s = r12_0 /\ read R13 s = r13_0 /\
            read R14 s = r14_0 /\ read R15 s = r15_0)
       (MAYCHANGE [RIP; RSP; RBX; RBP; R12; R13; R14; R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_sb = pc + 0x059e` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_sb + 0x1df)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sb" THEN WORD_PC_TAC; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_SHIFT_BVAR_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* Entry wrapper & depth-limit fast path for tcalc_x86_ho_subst_bvar *)
let TCALC_X86_HO_SUBST_BVAR_ENTRY = prove
 (`!pc ho t idx repl stackpointer returnaddress.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x0794)) tcalc_x86_ho_subst_bvar_mc /\
            read RIP s = word (pc + 0x0794) /\
            read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RDI s = ho /\ read ESI s = t /\ read EDX s = idx /\ read ECX s = repl)
       (\s. read RIP s = word (pc + 0x0797) /\
            read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RDI s = ho /\ read ESI s = t /\ read EDX s = idx /\
            read ECX s = repl /\ read R8 s = word 0)
       (MAYCHANGE [RIP; R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_su = pc + 0x0794` THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_SUBST_BVAR_EXEC [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_XOR_REFL] THEN
  EXPAND_TAC "pc_su" THEN WORD_PC_TAC);;

let TCALC_X86_HO_SUBST_BVAR_DEPTH = prove
 (`!pc ho t idx repl depth depth_lim stackpointer returnaddress.
     val depth_lim < val depth
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0794)) tcalc_x86_ho_subst_bvar_mc /\
                read RIP s = word (pc + 0x0797) /\
                read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ho /\ read ESI s = t /\ read EDX s = idx /\
                read ECX s = repl /\ read R8D s = depth /\
                read (memory :> bytes32 (word_add ho (word 440))) s = depth_lim)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = word 0xfffffffffffffff9)
           (MAYCHANGE [RIP; RSP; RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_su = pc + 0x0794` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_su + 0x003)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_su" THEN WORD_PC_TAC; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_SUBST_BVAR_EXEC (1--2) THEN
  RESOLVE_RIP_TAC[CMP32_CF_EQ; JA_SIMP; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_SUBST_BVAR_EXEC (3--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let TCALC_X86_HO_SUBST_BVAR_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x0794)) tcalc_x86_ho_subst_bvar_mc /\
            read RIP s = word (pc + 0x099a) /\
            read RSP s = word_sub stackpointer (word 88) /\
            read RAX s = rv /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress)
       (\s. read RIP s = returnaddress /\
            read RSP s = word_add stackpointer (word 8) /\
            read RAX s = rv /\
            read RBX s = rbx0 /\ read RBP s = rbp0 /\
            read R12 s = r12_0 /\ read R13 s = r13_0 /\
            read R14 s = r14_0 /\ read R15 s = r15_0)
       (MAYCHANGE [RIP; RSP; RBX; RBP; R12; R13; R14; R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_su = pc + 0x0794` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_su + 0x206)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_su" THEN WORD_PC_TAC; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_SUBST_BVAR_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* Beta-reduce epilogue (+0x201 -> ret) and 0-arg identity theorem *)
let TCALC_X86_HO_BETA_REDUCE_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x09b1)) tcalc_x86_ho_beta_reduce_mc /\
            read RIP s = word (pc + 0x0bb2) /\
            read RSP s = word_sub stackpointer (word 72) /\
            read RAX s = rv /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress)
       (\s. read RIP s = returnaddress /\
            read RSP s = word_add stackpointer (word 8) /\
            read RAX s = rv /\
            read RBX s = rbx0 /\ read RBP s = rbp0 /\
            read R12 s = r12_0 /\ read R13 s = r13_0 /\
            read R14 s = r14_0 /\ read R15 s = r15_0)
       (MAYCHANGE [RIP; RSP; RBX; RBP; R12; R13; R14; R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_br = pc + 0x09b1` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_br + 0x201)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_br" THEN WORD_PC_TAC; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_BETA_REDUCE_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let TCALC_X86_HO_BETA_REDUCE_ZERO = prove
 (`!pc ho fn_t args_p stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     nonoverlapping (word (pc + 0x09b1), 528) (word_sub stackpointer (word 72), 80)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x09b1)) tcalc_x86_ho_beta_reduce_mc /\
                read RIP s = word (pc + 0x09b1) /\
                read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ho /\ read ESI s = fn_t /\ read RDX s = args_p /\ read ECX s = word 0 /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = word_zx fn_t /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 72), 72)] ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  MAP_EVERY ENSURES_EXISTING_PRESERVED_TAC [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_br = pc + 0x09b1` THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_BETA_REDUCE_EXEC (1--14) THEN
  RESOLVE_RIP_TAC[CMP32_CF_EQ; WORD_XOR_REFL; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_0; LE_REFL] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_BETA_REDUCE_EXEC (15--24) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
  REPEAT CONJ_TAC THEN
  TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `72`)) THEN REWRITE_TAC (stack_frame_rews `72`) THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `72`)) THEN REWRITE_TAC (stack_frame_rews `72`) THEN
  SAFE_MONOTONE_MAYCHANGE_TAC);;

(* ========================================================================= *)
(* Full recursive beta-reduction LAM-peeling loop theorem                    *)
(* ========================================================================= *)

let TCALC_X86_HO_BETA_LAM_LOOP = prove
 (`!(rem_n:num) (pc:num) (ho:int64) (st_sz:num) (args_p:int64) (args_fn:num->int32)
    (nargs:int32) (pos:num) (cur:int32)
    (stackpointer:int64) (returnaddress:int64) (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64)
    (nk_of:A->int32->byte) (naoff_of:A->int32->int32) (argv_of:A->num->int32)
    (subst_f:A->int32->int32->int32->int32->int64#A)
    (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) (st:A).
     pos + rem_n = val nargs /\
     is_mem_ws_frame ws_frame /\
     ho_subst_bvar_contract pc ho st_sz subst_f ho_mem ws_frame /\
     (!s0 s1. (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
               MAYCHANGE SOME_FLAGS ,,
               MAYCHANGE [memory :> bytes (word_sub stackpointer (word (80 + st_sz)), st_sz)] ,,
               ws_frame ,, MAYCHANGE [events]) s0 s1
              ==> bytes_loaded s0 (word pc) tcalc_x86_ho_mc ==> bytes_loaded s1 (word pc) tcalc_x86_ho_mc) /\
     (!s0 s1 a. (a = word_sub stackpointer (word 48) \/ a = word_sub stackpointer (word 40) \/
                 a = word_sub stackpointer (word 32) \/ a = word_sub stackpointer (word 24) \/
                 a = word_sub stackpointer (word 16) \/ a = word_sub stackpointer (word 8) \/ a = stackpointer) /\
                (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                 MAYCHANGE SOME_FLAGS ,,
                 MAYCHANGE [memory :> bytes (word_sub stackpointer (word (80 + st_sz)), st_sz)] ,,
                 ws_frame ,, MAYCHANGE [events]) s0 s1
                ==> read (memory :> bytes64 a) s1 = read (memory :> bytes64 a) s0) /\
     (!s0 s1 j. j < val nargs /\
                (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                 MAYCHANGE SOME_FLAGS ,,
                 MAYCHANGE [memory :> bytes (word_sub stackpointer (word (80 + st_sz)), st_sz)] ,,
                 ws_frame ,, MAYCHANGE [events]) s0 s1
                ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s1 =
                    read (memory :> bytes32 (word_add args_p (word (4 * j)))) s0) /\
     (!st0 t s. ho_mem st0 s ==>
        let nodes = read (memory :> bytes64 ho) s in
        let argv = read (memory :> bytes64 (word_add ho (word 8))) s in
        read (memory :> bytes8 (word_add nodes (word (40 * val t)))) s = nk_of st0 t /\
        (nk_of st0 t = word 8 ==>
          read (memory :> bytes32 (word_add (word_add nodes (word (40 * val t))) (word 8))) s = naoff_of st0 t /\
          read (memory :> bytes32 (word_add argv (word (4 * val (naoff_of st0 t))))) s = argv_of st0 (val (naoff_of st0 t)))) /\
     (!st0 s0 s1. ho_mem st0 s0 /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBP; R12] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 80), 8)] ,,
         MAYCHANGE [events]) s0 s1 ==> ho_mem st0 s1) /\
     nonoverlapping (word (pc + 0x09b1), 528) (word_sub stackpointer (word 80), 88) /\
     nonoverlapping (word pc, 11816) (word_sub stackpointer (word 80), 88) /\
     nonoverlapping (word_sub stackpointer (word 80), 8) (args_p, 4 * val nargs)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                read RIP s = word (pc + 0x09cd) /\
                read RSP s = word_sub stackpointer (word 72) /\
                read RBX s = ho /\ read RBP s = word pos /\
                read R12 s = word_zx cur /\ read R13 s = args_p /\ read R14 s = word_zx nargs /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j) /\
                ho_mem st s)
           (\s. let lr = ho_beta_lam_loop_spec rem_n nk_of naoff_of argv_of subst_f args_fn pos cur st in
                let lrc = FST lr in
                let pos' = FST (SND lr) in
                let cur' = FST (SND (SND lr)) in
                let st' = SND (SND (SND lr)) in
                bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                read RSP s = word_sub stackpointer (word 72) /\
                read RBX s = ho /\ read R13 s = args_p /\ read R14 s = word_zx nargs /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j) /\
                ho_mem st' s /\
                if ival lrc < &0 then
                  read RIP s = word (pc + 0x0bb2) /\ read RAX s = lrc
                else if val nargs <= pos' then
                  read RIP s = word (pc + 0x0bb2) /\ read RAX s = word_zx cur'
                else
                  read RIP s = word (pc + 0x0a19) /\
                  read RBP s = word pos' /\ read R12 s = word_zx cur' /\
                  pos' < val nargs /\ ~(nk_of st' cur' = word 8))
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBP; R12] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word (80 + st_sz)), 8 + st_sz)] ,,
            ws_frame ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ho_beta_lam_loop_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THENL [
    (* Base case: rem = 0, pos = val nargs *)
    SUBGOAL_THEN `~(ival (word 1:int64) < &0) /\ val (nargs:int32) <= pos /\
                  val (word pos:int32) = val nargs` STRIP_ASSUME_TAC THENL
    [REPEAT CONJ_TAC THENL [
       REWRITE_TAC[ival; VAL_WORD_1; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC;
       SAFE_ARITH_TAC;
       SUBGOAL_THEN `pos = val (nargs:int32)` SUBST1_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
       MP_TAC (ISPEC `nargs:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN SAFE_ARITH_TAC
     ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_BETA_REDUCE) THEN
    ABBREV_TAC `pc_br = pc + 0x09b1` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_br + 0x01c)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_br" THEN WORD_PC_TAC; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_BETA_REDUCE_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[CMP32_CF_EQ; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; LE_REFL] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_BETA_REDUCE_EXEC (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
    REPEAT CONJ_TAC THEN
    TRY (EXPAND_TAC "pc_br" THEN WORD_PC_TAC THEN NO_TAC) THEN
    TRY (FIRST_ASSUM (fun pth ->
           if is_forall (concl pth) && can (find_term ((=) `word 80:int64`)) (concl pth) &&
              can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
             MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
             ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
           else fail()) THEN NO_TAC) THEN
    SAFE_MONOTONE_MAYCHANGE_TAC;
    (* Inductive step: pos < val nargs *)
    SUBGOAL_THEN `pos < val (nargs:int32) /\ pos < 2 EXP 32 /\ SUC pos < 2 EXP 32 /\
                  val (word pos:int32) = pos /\ val (word pos:int64) = pos` STRIP_ASSUME_TAC THENL
    [MP_TAC (ISPEC `nargs:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
     REPEAT CONJ_TAC THEN TRY (SAFE_ARITH_TAC THEN NO_TAC) THENL [
       REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
       REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC
     ]; ALL_TAC] THEN
    ASM_CASES_TAC `(nk_of:A->int32->byte) st cur = word 8` THENL [
      (* cur is LAM: call subst_bvar_rec(ho, body, 0, args[pos], 0) *)
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `body:int32 = (argv_of:A->num->int32) st (val ((naoff_of:A->int32->int32) st cur))` THEN
      ABBREV_TAC `sr:int64#A = (subst_f:A->int32->int32->int32->int32->int64#A) st body (word 0) ((args_fn:num->int32) (pos:num)) (word 0)` THEN
      ABBREV_TUPLE_TAC "sr" ["src"; "st1"] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x0a01`
       `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
            read RSP s = word_sub stackpointer (word 72) /\
            read RAX s = src /\
            read RBX s = ho /\ read RBP s = word pos /\
            read R12 s = word_zx cur /\ read R13 s = args_p /\ read R14 s = word_zx nargs /\ read R15 s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j) /\
            ho_mem st1 s` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x0797`
         `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
              read RSP s = word_sub stackpointer (word 80) /\
              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x0a01) /\
              read RDI s = ho /\ read ESI s = body /\ read EDX s = word 0 /\
              read ECX s = args_fn pos /\ read R8D s = word 0 /\
              read RBX s = ho /\ read RBP s = word pos /\
              read R12 s = word_zx cur /\ read R13 s = args_p /\ read R14 s = word_zx nargs /\ read R15 s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j) /\
              ho_mem st s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_BETA_REDUCE) THEN
          FIRST_ASSUM (fun th ->
            if is_forall (concl th) && can (find_term ((=) `naoff_of:A->int32->int32`)) (concl th) then
              STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF; ASSUME `(nk_of:A->int32->byte) st cur = word 8`]
                (MP (SPECL [`st:A`; `cur:int32`; `s0:x86state`] th) (ASSUME `(ho_mem:A->x86state->bool) st s0`)))
            else fail()) THEN
          ABBREV_TAC `nodes:int64 = read (memory :> bytes64 ho) s0` THEN
          ABBREV_TAC `argv:int64 = read (memory :> bytes64 (word_add ho (word 8))) s0` THEN
          SUBGOAL_THEN `read (memory :> bytes32 (word_add argv (word (4 * val (word_zx ((naoff_of:A->int32->int32) st cur):int64))))) s0 = (argv_of:A->num->int32) st (val (naoff_of st cur))` ASSUME_TAC THENL
          [ASM_REWRITE_TAC[VAL_WORD_ZX_32_64]; ALL_TAC] THEN
          SUBGOAL_THEN `read (memory :> bytes32 (word_add args_p (word (4 * pos)))) s0 = args_fn pos /\
                        read (memory :> bytes32 (word_add args_p (word (4 * val (word pos:int64))))) s0 = args_fn pos` STRIP_ASSUME_TAC THENL
          [ASM_SIMP_TAC[]; ALL_TAC] THEN
          ABBREV_TAC `pc_br = pc + 0x09b1` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_br + 0x01c)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_br" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_BETA_REDUCE_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[CMP32_CF_EQ; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; GSYM NOT_LT] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_BETA_REDUCE_EXEC (3--6) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_BETA_REDUCE_EXEC (7--8) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_BETA_REDUCE_EXEC (9--16) THEN
          ENSURES_FINAL_STATE_TAC THEN
          ASM_REWRITE_TAC[HO_READ_32_REGS_ZX; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_XOR_REFL; WORD_SUBWORD_0; WORD_ZX_0] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_HO_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_br" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (CONV_TAC WORD_REDUCE_CONV THEN NO_TAC) THEN
          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `80`)) THEN REWRITE_TAC (stack_frame_rews `80`) THEN
               PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (X_GEN_TAC `j:num` THEN DISCH_TAC THEN
               RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `80`)) THEN REWRITE_TAC (stack_frame_rews `80`) THEN
               PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (fun pth ->
                 if is_forall (concl pth) && can (find_term ((=) `word 80:int64`)) (concl pth) &&
                    can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                   MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                   ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
                 else fail()) THEN NO_TAC) THEN
          (SUBGOAL_THEN `word_sub (stackpointer:int64) (word 80) = word_add (word_sub stackpointer (word (80 + st_sz))) (word st_sz)`
             (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
           [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
           SAFE_MONOTONE_MAYCHANGE_TAC);
          (* Call subst_bvar_rec via ho_subst_bvar_contract *)
          FIRST_ASSUM (fun cth ->
            if can (find_term (fun t -> is_const t && fst (dest_const t) = "ho_subst_bvar_contract")) (concl cth) then
              let sc = SPECL [`st:A`; `body:int32`; `word 0:int32`; `(args_fn:num->int32) pos`; `word 0:int32`;
                              `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x0a01):int64`;
                              `ho:int64`; `word pos:int64`; `word_zx (cur:int32):int64`;
                              `args_p:int64`; `word_zx (nargs:int32):int64`; `r15_0:int64`]
                             (REWRITE_RULE[ho_subst_bvar_contract] cth) in
              MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE sc))
            else fail()) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
            REWRITE_TAC[SOME_FLAGS; WORD_SUB_SUB_NORM] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
            RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS; WORD_SUB_SUB_NORM]) THEN
            NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["src"; "st1"; "sr"] THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (FIRST_ASSUM (fun h ->
                   if is_forall (concl h) && not (can (find_term (fun t -> is_const t && fst (dest_const t) = "ensures")) (concl h)) &&
                      can (find_term ((=) `tcalc_x86_ho_mc`)) (concl h) then
                     MP_TAC (SPECL [`s0:x86state`; `s1:x86state`] h) THEN ASM_SIMP_TAC[SOME_FLAGS]
                   else fail()) THEN NO_TAC) THEN
            TRY (FIRST_ASSUM (fun h ->
                   if is_forall (concl h) && not (can (find_term (fun t -> is_const t && fst (dest_const t) = "ensures")) (concl h)) &&
                      can (find_term ((=) `word 48:int64`)) (concl h) then
                     W (fun (_, w) ->
                       let a_tm = rand (rand (lhand (lhs w))) in
                       MP_TAC (SPECL [`s0:x86state`; `s1:x86state`; a_tm] h) THEN ASM_SIMP_TAC[SOME_FLAGS])
                   else fail()) THEN NO_TAC) THEN
            TRY (X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                 FIRST_ASSUM (fun h ->
                   if is_forall (concl h) && not (can (find_term (fun t -> is_const t && fst (dest_const t) = "ensures")) (concl h)) &&
                      can (find_term ((=) `args_p:int64`)) (concl h) && can (find_term (fun t -> is_const t && fst (dest_const t) = "MAYCHANGE")) (concl h) then
                     MP_TAC (SPECL [`s0:x86state`; `s1:x86state`; `j:num`] h) THEN ASM_SIMP_TAC[SOME_FLAGS]
                   else fail()) THEN NO_TAC)
          ]
        ];
        (* Branch on ival src < 0 *)
        ASM_CASES_TAC `ival (src:int64) < &0` THENL [
          ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_BETA_REDUCE) THEN
          ABBREV_TAC `pc_br = pc + 0x09b1` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_br + 0x050)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_br" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_BETA_REDUCE_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; HO_BIT63_EQ_IVAL_LT_0] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (EXPAND_TAC "pc_br" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (fun pth ->
                 if is_forall (concl pth) && can (find_term ((=) `word 80:int64`)) (concl pth) &&
                    can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                   MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                   ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
                 else fail()) THEN NO_TAC) THEN
          SAFE_MONOTONE_MAYCHANGE_TAC;
          (* Continue loop with pos+1, word_zx src, st1 *)
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x09cd`
           `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                read RSP s = word_sub stackpointer (word 72) /\
                read RBX s = ho /\ read RBP s = word (SUC pos) /\
                read R12 s = word_zx (word_zx src:int32) /\ read R13 s = args_p /\ read R14 s = word_zx nargs /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j) /\
                ho_mem st1 s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_BETA_REDUCE) THEN
            ABBREV_TAC `pc_br = pc + 0x09b1` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_br + 0x050)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_br" THEN WORD_PC_TAC; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_BETA_REDUCE_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; HO_BIT63_EQ_IVAL_LT_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_BETA_REDUCE_EXEC (3--5) THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32] THEN
            REPEAT CONJ_TAC THEN
            TRY (EXPAND_TAC "pc_br" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (FIRST_ASSUM (fun pth ->
                   if is_forall (concl pth) && can (find_term ((=) `word 80:int64`)) (concl pth) &&
                      can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                     MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                     ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
                   else fail()) THEN NO_TAC) THEN
            TRY (REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_32_64; VAL_WORD_ADD; VAL_WORD; VAL_WORD_1; DIMINDEX_32; DIMINDEX_64] THEN
                 SUBGOAL_THEN `pos MOD 2 EXP 32 = pos /\ 1 MOD 2 EXP 32 = 1 /\ (pos + 1) MOD 2 EXP 32 = SUC pos /\ SUC pos MOD 2 EXP 64 = SUC pos`
                   (fun th -> REWRITE_TAC[th]) THEN
                 REPEAT CONJ_TAC THENL [MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ARITH_TAC;
                   REWRITE_TAC[ADD1] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
                   MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC] THEN NO_TAC) THEN
            SAFE_MONOTONE_MAYCHANGE_TAC;
            FIRST_X_ASSUM (MP_TAC o SPECL
              [`pc:num`; `ho:int64`; `st_sz:num`; `args_p:int64`; `args_fn:num->int32`;
               `nargs:int32`; `SUC pos`; `word_zx (src:int64):int32`;
               `stackpointer:int64`; `returnaddress:int64`; `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`;
               `nk_of:A->int32->byte`; `naoff_of:A->int32->int32`; `argv_of:A->num->int32`;
               `subst_f:A->int32->int32->int32->int32->int64#A`;
               `ho_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`; `st1:A`]) THEN
            ANTS_TAC THENL [ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN SAFE_ARITH_TAC; REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN IH_ENSURES_TAC]
          ]
        ]
      ];
      (* cur is NOT LAM: break out to +0x068 (pc + 0x0a19) *)
      SUBGOAL_THEN `~(ival (word 1:int64) < &0) /\ ~(val (nargs:int32) <= pos)` STRIP_ASSUME_TAC THENL
      [CONJ_TAC THENL [REWRITE_TAC[ival; VAL_WORD_1; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC; SAFE_ARITH_TAC]; ALL_TAC] THEN
      ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_BETA_REDUCE) THEN
      FIRST_ASSUM (fun th ->
        if is_forall (concl th) && can (find_term ((=) `naoff_of:A->int32->int32`)) (concl th) then
          STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
            (MP (SPECL [`st:A`; `cur:int32`; `s0:x86state`] th) (ASSUME `(ho_mem:A->x86state->bool) st s0`)))
        else fail()) THEN
      ABBREV_TAC `nodes:int64 = read (memory :> bytes64 ho) s0` THEN
      ABBREV_TAC `pc_br = pc + 0x09b1` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_br + 0x01c)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_br" THEN WORD_PC_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_BETA_REDUCE_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[CMP32_CF_EQ; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; GSYM NOT_LT] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_BETA_REDUCE_EXEC (3--6) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_BETA_REDUCE_EXEC (7--8) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (EXPAND_TAC "pc_br" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (fun pth ->
             if is_forall (concl pth) && can (find_term ((=) `word 80:int64`)) (concl pth) &&
                can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
               MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
               ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
             else fail()) THEN NO_TAC) THEN
      SAFE_MONOTONE_MAYCHANGE_TAC
    ]
  ]);;

let () = Printf.printf "[PROVED] ho_bvar (Slices 10..12 [0x059e..0x0bc1), 1,571B)\n%!";;
