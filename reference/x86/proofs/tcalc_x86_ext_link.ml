(* ========================================================================= *)
(* Whole-object ELF linking lemma and zero-relocation indirect-call          *)
(* trampoline verification for build/tcalc_x86_ext.o (3,389 bytes).          *)
(* ========================================================================= *)

let tcalc_x86_ext_text_bytes = read_tcalc_text tcalc_x86_core_object;;
let tcalc_x86_ext_mc =
  define_word_list "tcalc_x86_ext_mc" (term_of_bytes tcalc_x86_ext_text_bytes);;

let TCALC_X86_EXT_MC_LENGTH =
  let n = Bytes.length tcalc_x86_ext_text_bytes in
  prove
   (mk_eq (`LENGTH tcalc_x86_ext_mc`, mk_small_numeral n),
    REWRITE_TAC[tcalc_x86_ext_mc; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let PRESERVE_EXT_BYTES_TAC : tactic =
  fun (asl, w as gl) ->
    if not (can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes_loaded")) w)
    then failwith "PRESERVE_EXT_BYTES_TAC"
    else
      (REWRITE_TAC[bytes_loaded; TCALC_X86_EXT_MC_LENGTH] THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN
       FIRST_ASSUM (MP_TAC o check (fun th ->
         can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes_loaded")) (concl th) &&
         can (find_term (fun t -> is_const t && fst (dest_const t) = "tcalc_x86_ext_mc")) (concl th))) THEN
       SIMP_TAC[bytes_loaded; TCALC_X86_EXT_MC_LENGTH]) gl;;

let prove_ext_slice_loaded (off:int) (slice_def:thm) =
  let slice_const = lhs (concl slice_def) in
  let slice_len = List.length (dest_list (rhs (concl slice_def))) in
  let total_len = Bytes.length tcalc_x86_ext_text_bytes in
  let pre_tm = term_of_bytes (Bytes.sub tcalc_x86_ext_text_bytes 0 off) in
  let post_tm = term_of_bytes (Bytes.sub tcalc_x86_ext_text_bytes (off + slice_len)
                                         (total_len - off - slice_len)) in
  let split_eq = prove
   (mk_eq (lhs (concl tcalc_x86_ext_mc),
           mk_binop `APPEND:byte list->byte list->byte list` pre_tm
             (mk_binop `APPEND:byte list->byte list->byte list` slice_const post_tm)),
    REWRITE_TAC[tcalc_x86_ext_mc; slice_def; APPEND]) in
  let pre_len_th = prove
   (mk_eq (mk_comb (`LENGTH:byte list->num`, pre_tm), mk_small_numeral off),
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV) in
  prove
   (mk_forall (`s:x86state`, mk_forall (`pc:num`,
      mk_imp (`bytes_loaded s (word pc) tcalc_x86_ext_mc`,
              mk_comb (mk_comb (`bytes_loaded s`,
                mk_comb (`word:num->int64`,
                  mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off))),
                slice_const)))),
    REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [split_eq] THEN
    REWRITE_TAC[bytes_loaded_append; pre_len_th; GSYM WORD_ADD] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let prove_ext_slice_nonoverlap (off:int) (slice_def:thm) =
  let slice_len = List.length (dest_list (rhs (concl slice_def))) in
  let total_len = Bytes.length tcalc_x86_ext_text_bytes in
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

let prove_sp_subframe_nonoverlap (full_sz:int) (rsp_sz:int) =
  let full_tm = mk_small_numeral full_sz in
  let full8_tm = mk_small_numeral (full_sz + 8) in
  let rsp_tm = mk_small_numeral rsp_sz in
  let sp_base = mk_comb (mk_comb (`word_sub:int64->int64->int64`, `stackpointer:int64`), mk_comb (`word:num->int64`, full_tm)) in
  let sp_full = mk_pair (sp_base, full_tm) in
  let sp_full8 = mk_pair (sp_base, full8_tm) in
  let sp_rsp = mk_pair (mk_comb (mk_comb (`word_sub:int64->int64->int64`, `stackpointer:int64`), mk_comb (`word:num->int64`, rsp_tm)), rsp_tm) in
  let an = mk_pair (`a:int64`, `n:num`) in
  let mk_rule lhs_pair rhs_pair =
    prove
     (mk_forall (`stackpointer:int64`, mk_forall (`a:int64`, mk_forall (`n:num`,
        mk_imp (list_mk_comb (`nonoverlapping:int64#num->int64#num->bool`, lhs_pair),
                list_mk_comb (`nonoverlapping:int64#num->int64#num->bool`, rhs_pair))))),
      REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC) in
  [mk_rule [sp_full; an] [sp_rsp; an];
   mk_rule [an; sp_full] [an; sp_rsp];
   mk_rule [sp_full8; an] [sp_rsp; an];
   mk_rule [an; sp_full8] [an; sp_rsp]];;

let EXT_NODE40_NONOVERLAP = prove
 (`!(base:int64) (len:num) (u:int32) (a:int64) (n:num).
     val u < len /\ 40 * len <= 2 EXP 64 /\
     nonoverlapping (base, 40 * len) (a, n)
     ==> nonoverlapping (word_add base (word (40 * val u)), 40) (a, n)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let UNPACK_EXT_NONOVERLAP_TAC (pred_def:thm) (slice_no:thm)
                              (sp_subs:thm list) (pc_off_tm:term) : tactic =
  let pred_c = fst (strip_comb (lhs (snd (strip_forall (concl pred_def))))) in
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[pred_def; LET_DEF; LET_END_DEF] o
    check (fun th -> can (find_term ((=) pred_c)) (concl th))) THEN
  EVERY_ASSUM (fun th ->
    (if can (MATCH_MP slice_no) th then ASSUME_TAC (MATCH_MP slice_no th) else ALL_TAC) THEN
    EVERY (map (fun sub_th ->
      if can (MATCH_MP sub_th) th then ASSUME_TAC (MATCH_MP sub_th th) else ALL_TAC) sp_subs)) THEN
  TRY (FIRST_ASSUM (fun hp ->
    if is_eq (concl hp) && lhs (concl hp) = pc_off_tm
    then RULE_ASSUM_TAC (fun th -> if concl th = concl hp then th else REWRITE_RULE[hp] th)
    else fail()));;

(* ========================================================================= *)
(* Slice 1: .Lext_trampoline [0x0000 .. 0x0003) (3 bytes: push %r11; ret)    *)
(* ========================================================================= *)

let tcalc_x86_ext_trampoline_mc =
  assert_elf_slice "tcalc_x86_ext_trampoline_mc" tcalc_x86_core_object 0x0000
[
  0x41; 0x53;                               (*   0 (+0x000): push   %r11 *)
  0xc3                                      (*   2 (+0x002): ret         *)
];;

let TCALC_X86_EXT_TRAMPOLINE_EXEC = X86_MK_EXEC_RULE tcalc_x86_ext_trampoline_mc;;
let BYTES_LOADED_EXT_TRAMPOLINE =
  prove_ext_slice_loaded 0x0000 tcalc_x86_ext_trampoline_mc;;

(* Trampoline transfers control cleanly to R11 with RSP and return slot intact. *)
let TCALC_X86_EXT_TRAMPOLINE_CORRECT = prove
 (`!pc target stackpointer returnaddress.
     nonoverlapping (word pc, 3) (word_sub stackpointer (word 8), 8) /\
     nonoverlapping (stackpointer, 8) (word_sub stackpointer (word 8), 8)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_ext_trampoline_mc /\
                read RIP s = word pc /\
                read R11 s = target /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress)
           (\s. read RIP s = target /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress)
           (MAYCHANGE [RIP; RSP] ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 8), 8)] ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_NORM_TAC TCALC_X86_EXT_TRAMPOLINE_EXEC [1; 2] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC));;

(* Universal compositional dispatch rule through .Lext_trampoline (pc+0):
   given any callee `ensures` at `target`, lifts it cleanly to entry at `pc`
   with `read R11 s = target`. *)
let EXT_TRAMPOLINE_DISPATCH = prove
 (`!pc target stackpointer retaddr P Q M.
     nonoverlapping (word pc, 3) (word_sub stackpointer (word 8), 8) /\
     nonoverlapping (stackpointer, 8) (word_sub stackpointer (word 8), 8) /\
     (!s s'. (MAYCHANGE [RIP; RSP] ,,
              MAYCHANGE [memory :> bytes (word_sub stackpointer (word 8), 8)] ,,
              MAYCHANGE [events]) s s' ==> P s ==> P s') /\
     ensures x86
       (\s. read RIP s = target /\
            read RSP s = stackpointer /\
            read (memory :> bytes64 stackpointer) s = retaddr /\
            P s)
       Q M
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_ext_trampoline_mc /\
                read RIP s = word pc /\
                read R11 s = target /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = retaddr /\
                P s)
           Q
           ((MAYCHANGE [RIP; RSP] ,,
             MAYCHANGE [memory :> bytes (word_sub stackpointer (word 8), 8)] ,,
             MAYCHANGE [events]) ,, M)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_TRANS THEN
  EXISTS_TAC
    `\s. read RIP s = target /\
         read RSP s = stackpointer /\
         read (memory :> bytes64 stackpointer) s = retaddr /\
         P s` THEN
  CONJ_TAC THENL [
    MP_TAC (SPECL [`pc:num`; `target:int64`; `stackpointer:int64`; `retaddr:int64`]
                  TCALC_X86_EXT_TRAMPOLINE_CORRECT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_ACCEPT_TAC SUBSUMED_REFL;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]
    ];
    ASM_REWRITE_TAC[]
  ]);;

(* Shared array-slot nonoverlapping and pair/stack memory predicates for ext proofs. *)
let EXT_NONOVERLAPPING_ARRAY_SLOT = prove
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

let ext_pairs_mem = new_definition
 `ext_pairs_mem (pairs:int64) (mask:int64) (pkey_fn:int64->int64) (pgen_fn:int64->int32)
                (s:x86state) <=>
    !slot:int64. val slot <= val mask
      ==> let p = word_add pairs (word (16 * val slot)) in
          read (memory :> bytes64 p) s = pkey_fn slot /\
          read (memory :> bytes32 (word_add p (word 8))) s = pgen_fn slot`;;

let EXT_PAIRS_MEM_UPDATE = prove
 (`!pairs mask pkey_fn pgen_fn (slot:int64) (key:int64) (gen:int32) s s'.
     val slot <= val mask /\
     ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
     read (memory :> bytes64 (word_add pairs (word (16 * val slot)))) s' = key /\
     read (memory :> bytes32 (word_add (word_add pairs (word (16 * val slot))) (word 8))) s' = gen /\
     (!j:int64. val j <= val mask /\ ~(j = slot)
       ==> let p = word_add pairs (word (16 * val j)) in
           read (memory :> bytes64 p) s' = read (memory :> bytes64 p) s /\
           read (memory :> bytes32 (word_add p (word 8))) s' =
             read (memory :> bytes32 (word_add p (word 8))) s)
     ==> ext_pairs_mem pairs mask
           (\j. if j = slot then key else pkey_fn j)
           (\j. if j = slot then gen else pgen_fn j) s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ext_pairs_mem; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  X_GEN_TAC `j:int64` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_CASES_TAC `j:int64 = slot` THEN ASM_SIMP_TAC[]);;

let ext_pair_stack_mem = new_definition
 `ext_pair_stack_mem (work:int64) (ps:(int32#int32)list) (s:x86state) <=>
    !j. j < LENGTH ps
        ==> read (memory :> bytes32 (word_add work (word (4 * (2 * j))))) s = FST (EL j (REVERSE ps)) /\
            read (memory :> bytes32 (word_add work (word (4 * (2 * j + 1))))) s = SND (EL j (REVERSE ps))`;;

let EXT_PAIR_STACK_MEM_TOP = prove
 (`!work x y rest s.
     ext_pair_stack_mem work (CONS (x, y) rest) s
     ==> read (memory :> bytes32 (word_add work (word (4 * (2 * LENGTH rest))))) s = x /\
         read (memory :> bytes32 (word_add work (word (4 * (2 * LENGTH rest + 1))))) s = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ext_pair_stack_mem; LENGTH; REVERSE] THEN
  DISCH_THEN (MP_TAC o SPEC `LENGTH (rest:(int32#int32)list)`) THEN
  REWRITE_TAC[LT_SUC_LE; LE_REFL; EL_APPEND; LENGTH_REVERSE; LT_REFL; SUB_REFL; EL; HD; FST; SND]);;

let EXT_PAIR_STACK_MEM_POP = prove
 (`!work p rest s.
     ext_pair_stack_mem work (CONS p rest) s ==> ext_pair_stack_mem work rest s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ext_pair_stack_mem; LENGTH; REVERSE] THEN
  DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `j:num`) THEN
  ASM_SIMP_TAC[ARITH_RULE `j < n ==> j < SUC n`; EL_APPEND; LENGTH_REVERSE]);;

let EXT_PAIR_STACK_MEM_PUSH = prove
 (`!work x y ps s.
     ext_pair_stack_mem work ps s /\
     read (memory :> bytes32 (word_add work (word (4 * (2 * LENGTH ps))))) s = x /\
     read (memory :> bytes32 (word_add work (word (4 * (2 * LENGTH ps + 1))))) s = y
     ==> ext_pair_stack_mem work (CONS (x, y) ps) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ext_pair_stack_mem; LENGTH; REVERSE] THEN
  STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `j < LENGTH (ps:(int32#int32)list)` THENL [
    ASM_SIMP_TAC[EL_APPEND; LENGTH_REVERSE];
    SUBGOAL_THEN `j = LENGTH (ps:(int32#int32)list)` SUBST_ALL_TAC THENL
    [ASM_ARITH_TAC;
     ASM_REWRITE_TAC[EL_APPEND; LENGTH_REVERSE; LT_REFL; SUB_REFL; EL; HD; FST; SND]]
  ]);;

let ext_push_pair_children_rec = define
 `(ext_push_pair_children_rec (argv_fn:int32->int32) (args_x:int32) (args_y:int32) (k:num) 0 (ps:(int32#int32)list) = ps) /\
  (ext_push_pair_children_rec argv_fn args_x args_y k (SUC cnt) ps =
     ext_push_pair_children_rec argv_fn args_x args_y (SUC k) cnt
       (CONS (argv_fn (word_add args_x (word k)), argv_fn (word_add args_y (word k))) ps))`;;

let LENGTH_EXT_PUSH_PAIR_CHILDREN_REC = prove
 (`!cnt argv_fn args_x args_y k ps.
     LENGTH (ext_push_pair_children_rec argv_fn args_x args_y k cnt ps) = LENGTH ps + cnt`,
  INDUCT_TAC THEN REWRITE_TAC[ext_push_pair_children_rec; ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC);;

(* Core function pointer table stored at ext[0..64). *)
let ext_fn_table_mem = new_definition
 `ext_fn_table_mem (ext:int64)
                   (fn_deref:int64) (fn_same:int64) (fn_unify:int64) (fn_sep:int64)
                   (fn_possible:int64) (fn_hb:int64) (fn_arith:int64) (fn_undo:int64)
                   (s:x86state) <=>
    read (memory :> bytes64 ext) s = fn_deref /\
    read (memory :> bytes64 (word_add ext (word 8))) s = fn_same /\
    read (memory :> bytes64 (word_add ext (word 16))) s = fn_unify /\
    read (memory :> bytes64 (word_add ext (word 24))) s = fn_sep /\
    read (memory :> bytes64 (word_add ext (word 32))) s = fn_possible /\
    read (memory :> bytes64 (word_add ext (word 40))) s = fn_hb /\
    read (memory :> bytes64 (word_add ext (word 48))) s = fn_arith /\
    read (memory :> bytes64 (word_add ext (word 56))) s = fn_undo`;;

(* Fast assumption-filtered ASM_MESON_TAC for s2n-bignum symbolic-execution goals:
 * strips irrelevant x86state / nonoverlapping / ensures / maychange assumptions before
 * invoking MESON_TAC so propositional and scalar steps run in milliseconds. *)
let rec ext_type_has_x86state ty =
  if ty = `:x86state` then true
  else if is_type ty then exists ext_type_has_x86state (snd (dest_type ty))
  else false;;

let ext_term_has_x86state tm =
  can (find_term (fun t -> (is_var t || is_const t) && ext_type_has_x86state (type_of t))) tm;;

let ext_is_nonoverlap_const t =
  if not (is_const t) then false
  else
    let s = fst (dest_const t) in
    let n = String.length s in
    s = "nonoverlapping" ||
    (n >= 10 && String.sub s (n - 10) 10 = "nonoverlap");;

let ext_term_has_bad_const bad tm =
  can (find_term (fun t ->
    ext_is_nonoverlap_const t ||
    (is_const t && mem (fst (dest_const t)) bad))) tm;;

let FAST_ASM_MESON_TAC =
  let raw_asm_meson = ASM_MESON_TAC in
  let bad_consts = ["bytes_loaded"; "ensures"; "eventually"; "maychange"] in
  fun ths (asl, w as g) ->
    let goal_has_state = ext_term_has_x86state w in
    let goal_has_bad = ext_term_has_bad_const bad_consts w in
    if goal_has_bad then raw_asm_meson ths g
    else
      let keep =
        if goal_has_state then
          map snd (filter (fun (_, th) -> not (ext_term_has_bad_const bad_consts (concl th))) asl)
        else
          map snd (filter (fun (_, th) ->
            let c = concl th in
            not (ext_term_has_x86state c) && not (ext_term_has_bad_const bad_consts c)) asl) in
      try MESON_TAC (keep @ ths) g
      with Failure _ ->
        if length asl <= 30 then raw_asm_meson ths g
        else failwith "FAST_ASM_MESON_TAC: filtered MESON failed";;

let ASM_MESON_TAC = FAST_ASM_MESON_TAC;;

let IH_ENSURES_TAC : tactic =
  (REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN SIMP_TAC[] THEN NO_TAC) ORELSE
  (REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
   ((SIMP_TAC[] THEN NO_TAC) ORELSE
    (DISCH_THEN (fun th ->
       let cth = try MATCH_MP ENSURES_SUBLEMMA_CALL th
                 with Failure _ ->
                   failwith ("IH_ENSURES_TAC: undischarged IH: " ^
                     (if is_imp (concl th) then string_of_term (lhand (concl th))
                      else string_of_term (concl th))) in
       MATCH_MP_TAC cth) THEN
     REPEAT CONJ_TAC THENL [
       X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
       SAFE_SUBSUMED_MAYCHANGE_TAC;
       MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
       REWRITE_TAC[FST; SND; LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]
     ])));;

let EXT_NODE_OFFSET_40 = prove
 (`!(nodes:int64) (u:int32).
     word_add (word_shl (word_add (word_zx u:int64) (word (4 * val (word_zx u:int64)))) 3) nodes =
     word_add nodes (word (40 * val u)) /\
     word_add nodes (word_shl (word_add (word_zx u:int64) (word (4 * val (word_zx u:int64)))) 3) =
     word_add nodes (word (40 * val u)) /\
     word_add (word_shl (word_add (word_zx u:int64) (word_mul (word 4) (word_zx u:int64))) 3) nodes =
     word_add nodes (word (40 * val u)) /\
     word_add nodes (word_shl (word_add (word_zx u:int64) (word_mul (word 4) (word_zx u:int64))) 3) =
     word_add nodes (word (40 * val u))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_32_64; WORD_ZX_32_64_EQ_WORD] THEN
  REPEAT CONJ_TAC THEN
  (SUBGOAL_THEN `!x:int64. word_shl x 3 = word_mul (word 8) x`
     (fun th -> REWRITE_TAC[th]) THENL
   [CONV_TAC WORD_BLAST;
    REWRITE_TAC[GSYM WORD_ADD; GSYM WORD_MUL] THEN CONV_TAC WORD_RULE]));;

let EXT_BIT_63_EQ_IVAL_LT_0 = prove
 (`!x:int64. bit 63 x <=> ival x < &0`,
  REWRITE_TAC[GSYM MSB_IVAL; DIMINDEX_64; ARITH_RULE `64 - 1 = 63`]);;

let EXT_WORD_MOD256_EQ_ZX = prove
 (`!x:int64. word (val x MOD 256):byte = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_ZX_GEN; DIMINDEX_8;
                           ARITH_RULE `2 EXP 8 = 256`; MOD_MOD_REFL]);;

let EXT_WORD_SUBWORD_AL_SIMP = prove
 (`(!a:byte. word (val (word_zx (word_zx a:int32):int64) MOD 256):byte = a) /\
   (!a:byte. word (val (word_zx a:int64) MOD 256):byte = a) /\
   (!hi:(56)word lo:byte. word (val (word_join hi lo:int64) MOD 256):byte = lo)`,
  REWRITE_TAC[EXT_WORD_MOD256_EQ_ZX] THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let EXT_FR_FLAGS_OR_SIMP = prove
 (`!(hi:(56)word) (lo:byte).
     word_subword (word_join hi lo:int64) (0,8) = lo /\
     word (val (word_join hi lo:int64) MOD 256):byte = lo`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXT_WORD_SUBWORD_AL_SIMP] THEN CONV_TAC WORD_BLAST);;

let EXT_FR_OR_BYTE_64 = prove
 (`!(a:byte) (b:byte).
     word_or (word (val (word_zx (word_zx a:int32):int64) MOD 256):byte) b = word_or a b /\
     word_or (word_subword (word_zx (word_zx a:int32):int64) (0,8):byte) b = word_or a b /\
     word_or (word (val (word_zx a:int64) MOD 256):byte) b = word_or a b /\
     word_or (word_subword (word_zx a:int64) (0,8):byte) b = word_or a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXT_WORD_SUBWORD_AL_SIMP] THEN CONV_TAC WORD_BLAST);;

let EXT_DS_ADDR_NORM = prove
 (`!(ds:int64) (d:int32).
     word_add (word_shl (word_zx d:int64) 4) ds = word_add ds (word (16 * val d)) /\
     word_add ds (word_shl (word_zx d:int64) 4) = word_add ds (word (16 * val d))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!x:int64. word_shl x 4 = word_mul (word 16) x` (fun th -> REWRITE_TAC[th]) THENL
  [CONV_TAC WORD_BLAST;
   REWRITE_TAC[WORD_ZX_32_64_EQ_WORD; GSYM WORD_MUL] THEN CONV_TAC WORD_RULE]);;

let EXT_WORD_40_MUL_ZX32 = prove
 (`!u:int32.
     word_shl (word_add (word_zx u:int64) (word (4 * val (word_zx u:int64)))) 3 =
     word (40 * val u)`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SHL; VAL_WORD_ADD; VAL_WORD_ZX_GEN; VAL_WORD;
              DIMINDEX_64; ARITH_RULE `2 EXP 3 = 8`; ARITH_RULE `a * 8 = 8 * a`] THEN
  CONV_TAC MOD_DOWN_CONV THEN AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let EXT_GUARD_ADDR_40 = prove
 (`(!(guards:int64) i.
     word_add (word_shl (word_add (word i:int64) (word (4 * val (word i:int64)))) 3) guards =
     word_add guards (word (40 * i))) /\
   (!(guards:int64) i.
     word_add (word_shl (word_add (word i:int64) (word (4 * i))) 3) guards =
     word_add guards (word (40 * i)))`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; VAL_WORD_SHL; VAL_WORD; DIMINDEX_64;
              ARITH_RULE `2 EXP 3 = 8`; ARITH_RULE `a * 8 = 8 * a`] THEN
  CONV_TAC MOD_DOWN_CONV THEN AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let EXT_NODE_FLAG_BSID_ADDR = prove
 (`!(nodes:int64) (u:int32).
     word_add (word_add nodes (word (40 * val u))) (word 1) =
     word_add nodes (word (1 * val (word (40 * val u):int64) + 1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MULT_CLAUSES; WORD_ADD; WORD_VAL; WORD_ADD_ASSOC]);;

let EXT_NODE_FLAG_BSID_ADDR_FLAT = prove
 (`!(nodes:int64) (u:int32).
     word_add (word_add nodes (word (40 * val u))) (word 1) =
     word_add nodes (word (1 * (40 * val u) + 1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MULT_CLAUSES; WORD_ADD; WORD_ADD_ASSOC]);;

Printf.printf "[PROVED] TCALC_X86_EXT_TRAMPOLINE_CORRECT (off=0x0, 3B) + ext ELF link\n%!";;
