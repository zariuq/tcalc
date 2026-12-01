(* ========================================================================= *)
(* Whole-object ELF linking lemma and verified leaf helpers for              *)
(* build/tcalc_x86_queries.o (2,395 bytes, 0 relocations, 0 .data/.bss).     *)
(* Proves:                                                                   *)
(*   - Slice 1: .Lq_trampoline  [0x0000 .. 0x0003) (3 bytes)                 *)
(*   - Slice 2: .Lq_fuel_tick   [0x0003 .. 0x002b) (40 bytes)                *)
(*   - Slice 6: .Lq_bsearch_u64 [0x0349 .. 0x037e) (53 bytes)                *)
(* ========================================================================= *)

let tcalc_x86_queries_text_bytes = read_tcalc_text tcalc_x86_core_object;;
let tcalc_x86_queries_mc =
  define_word_list "tcalc_x86_queries_mc" (term_of_bytes tcalc_x86_queries_text_bytes);;

let TCALC_X86_QUERIES_MC_LENGTH =
  let n = Bytes.length tcalc_x86_queries_text_bytes in
  prove
   (mk_eq (`LENGTH tcalc_x86_queries_mc`, mk_small_numeral n),
    REWRITE_TAC[tcalc_x86_queries_mc; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let PRESERVE_QUERIES_BYTES_TAC : tactic =
  fun (asl, w as gl) ->
    if not (can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes_loaded")) w)
    then failwith "PRESERVE_QUERIES_BYTES_TAC"
    else
      (REWRITE_TAC[bytes_loaded; TCALC_X86_QUERIES_MC_LENGTH] THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN
       FIRST_ASSUM (MP_TAC o check (fun th ->
         can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes_loaded")) (concl th) &&
         can (find_term (fun t -> is_const t && fst (dest_const t) = "tcalc_x86_queries_mc")) (concl th))) THEN
       SIMP_TAC[bytes_loaded; TCALC_X86_QUERIES_MC_LENGTH]) gl;;

let prove_queries_slice_loaded (off:int) (slice_def:thm) =
  let slice_const = lhs (concl slice_def) in
  let slice_len = List.length (dest_list (rhs (concl slice_def))) in
  let total_len = Bytes.length tcalc_x86_queries_text_bytes in
  let pre_tm = term_of_bytes (Bytes.sub tcalc_x86_queries_text_bytes 0 off) in
  let post_tm = term_of_bytes (Bytes.sub tcalc_x86_queries_text_bytes (off + slice_len)
                                         (total_len - off - slice_len)) in
  let split_eq = prove
   (mk_eq (lhs (concl tcalc_x86_queries_mc),
           mk_binop `APPEND:byte list->byte list->byte list` pre_tm
             (mk_binop `APPEND:byte list->byte list->byte list` slice_const post_tm)),
    REWRITE_TAC[tcalc_x86_queries_mc; slice_def; APPEND]) in
  let pre_len_th = prove
   (mk_eq (mk_comb (`LENGTH:byte list->num`, pre_tm), mk_small_numeral off),
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV) in
  prove
   (mk_forall (`s:x86state`, mk_forall (`pc:num`,
      mk_imp (`bytes_loaded s (word pc) tcalc_x86_queries_mc`,
              mk_comb (mk_comb (`bytes_loaded s`,
                mk_comb (`word:num->int64`,
                  mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off))),
                slice_const)))),
    REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [split_eq] THEN
    REWRITE_TAC[bytes_loaded_append; pre_len_th; GSYM WORD_ADD] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let prove_queries_slice_nonoverlap (off:int) (slice_def:thm) =
  let slice_len = List.length (dest_list (rhs (concl slice_def))) in
  let total_len = Bytes.length tcalc_x86_queries_text_bytes in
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

let WORD_4_MUL_ZX32 = prove
 (`!(x:int32) (p:int64).
     word_add p (word (4 * val (word_zx x:int64))) = word_add p (word (4 * val x))`,
  REWRITE_TAC[VAL_WORD_ZX_32_64]);;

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

let rec q_type_has_x86state ty =
  if ty = `:x86state` then true
  else if is_type ty then exists q_type_has_x86state (snd (dest_type ty))
  else false;;

let q_term_has_x86state tm =
  can (find_term (fun t -> (is_var t || is_const t) && q_type_has_x86state (type_of t))) tm;;

let q_is_nonoverlap_const t =
  if not (is_const t) then false
  else
    let s = fst (dest_const t) in
    let n = String.length s in
    s = "nonoverlapping" ||
    (n >= 10 && String.sub s (n - 10) 10 = "nonoverlap");;

let q_term_has_bad_const bad tm =
  can (find_term (fun t ->
    q_is_nonoverlap_const t ||
    (is_const t && mem (fst (dest_const t)) bad))) tm;;

let FAST_ASM_MESON_TAC =
  let raw_asm_meson = ASM_MESON_TAC in
  let bad_consts = ["bytes_loaded"; "ensures"; "eventually"; "maychange"] in
  fun ths (asl, w as g) ->
    let goal_has_state = q_term_has_x86state w in
    let goal_has_bad = q_term_has_bad_const bad_consts w in
    if goal_has_bad then raw_asm_meson ths g
    else
      let keep =
        if goal_has_state then
          map snd (filter (fun (_, th) -> not (q_term_has_bad_const bad_consts (concl th))) asl)
        else
          map snd (filter (fun (_, th) ->
            let c = concl th in
            not (q_term_has_x86state c) && not (q_term_has_bad_const bad_consts c)) asl) in
      try MESON_TAC (keep @ ths) g
      with Failure _ ->
        if length asl <= 30 then raw_asm_meson ths g
        else failwith "FAST_ASM_MESON_TAC: filtered MESON failed";;

let ASM_MESON_TAC = FAST_ASM_MESON_TAC;;

(* ========================================================================= *)
(* Slice 1: .Lq_trampoline [0x0000 .. 0x0003) (3 bytes: push %r11; ret)      *)
(* ========================================================================= *)

let tcalc_x86_q_trampoline_mc =
  assert_elf_slice "tcalc_x86_q_trampoline_mc" tcalc_x86_core_object 0x0000
[
  0x41; 0x53;                               (*   0 (+0x000): push   %r11 *)
  0xc3                                      (*   2 (+0x002): ret         *)
];;

let TCALC_X86_Q_TRAMPOLINE_EXEC = X86_MK_EXEC_RULE tcalc_x86_q_trampoline_mc;;
let BYTES_LOADED_Q_TRAMPOLINE =
  prove_queries_slice_loaded 0x0000 tcalc_x86_q_trampoline_mc;;

let TCALC_X86_Q_TRAMPOLINE_CORRECT = prove
 (`!pc target stackpointer returnaddress.
     nonoverlapping (word pc, 3) (word_sub stackpointer (word 8), 8) /\
     nonoverlapping (stackpointer, 8) (word_sub stackpointer (word 8), 8)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_q_trampoline_mc /\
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
  X86_STEPS_NORM_TAC TCALC_X86_Q_TRAMPOLINE_EXEC [1; 2] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC));;

let Q_TRAMPOLINE_DISPATCH = prove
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
           (\s. bytes_loaded s (word pc) tcalc_x86_q_trampoline_mc /\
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
                  TCALC_X86_Q_TRAMPOLINE_CORRECT) THEN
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

(* ========================================================================= *)
(* Slice 2: .Lq_fuel_tick [0x0003 .. 0x002b) (40 bytes)                      *)
(* ========================================================================= *)

let tcalc_x86_q_fuel_tick_mc =
  assert_elf_slice "tcalc_x86_q_fuel_tick_mc" tcalc_x86_core_object 0x0003
[
  0x83; 0xbf; 0xb0; 0x00; 0x00; 0x00; 0x00;  (*   3 (+0x000): cmpl   $0x0,0xb0(%rdi) *)
  0x74; 0x16;                                (*   a (+0x007): je     22 (+0x01f) *)
  0x48; 0x8b; 0x87; 0x90; 0x00; 0x00; 0x00;  (*   c (+0x009): mov    0x90(%rdi),%rax *)
  0x48; 0x85; 0xc0;                          (*  13 (+0x010): test   %rax,%rax *)
  0x74; 0x10;                                (*  16 (+0x013): je     28 (+0x025) *)
  0x48; 0xff; 0xc8;                          (*  18 (+0x015): dec    %rax *)
  0x48; 0x89; 0x87; 0x90; 0x00; 0x00; 0x00;  (*  1b (+0x018): mov    %rax,0x90(%rdi) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;              (*  22 (+0x01f): mov    $0x1,%eax *)
  0xc3;                                      (*  27 (+0x024): ret *)
  0x31; 0xc0;                                (*  28 (+0x025): xor    %eax,%eax *)
  0xc3                                       (*  2a (+0x027): ret *)
];;

let TCALC_X86_Q_FUEL_TICK_EXEC = X86_MK_EXEC_RULE tcalc_x86_q_fuel_tick_mc;;
let BYTES_LOADED_Q_FUEL_TICK =
  prove_queries_slice_loaded 0x0003 tcalc_x86_q_fuel_tick_mc;;

let TCALC_X86_Q_FUEL_TICK_CORRECT = prove
 (`!pc vm fuel_en fuel stackpointer returnaddress.
     nonoverlapping (word (pc + 0x0003), 40) (word_add vm (word 144), 8) /\
     nonoverlapping (stackpointer, 8) (word_add vm (word 144), 8)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0003)) tcalc_x86_q_fuel_tick_mc /\
                read RIP s = word (pc + 0x0003) /\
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
    ABBREV_TAC `pc_ft = pc + 3` THEN
    X86_STEPS_NORM_TAC TCALC_X86_Q_FUEL_TICK_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
    X86_STEPS_NORM_TAC TCALC_X86_Q_FUEL_TICK_EXEC (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY SAFE_MONOTONE_MAYCHANGE_TAC;
    ASM_CASES_TAC `fuel:int64 = word 0` THENL [
      ASM_REWRITE_TAC[] THEN
      ENSURES_INIT_TAC "s0" THEN
      ABBREV_TAC `pc_ft = pc + 3` THEN
      X86_STEPS_NORM_TAC TCALC_X86_Q_FUEL_TICK_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_Q_FUEL_TICK_EXEC (3--5) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_Q_FUEL_TICK_EXEC (6--7) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY SAFE_MONOTONE_MAYCHANGE_TAC;
      ASM_REWRITE_TAC[] THEN
      ENSURES_INIT_TAC "s0" THEN
      ABBREV_TAC `pc_ft = pc + 3` THEN
      X86_STEPS_NORM_TAC TCALC_X86_Q_FUEL_TICK_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_Q_FUEL_TICK_EXEC (3--5) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_Q_FUEL_TICK_EXEC (6--9) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY SAFE_MONOTONE_MAYCHANGE_TAC
    ]
  ]);;

let TCALC_X86_Q_FUEL_TICK_NOCHANGE = prove
 (`!(pc:num) (vm:int64) (fuel_en:int32) (fuel:int64) (stackpointer:int64) (returnaddress:int64).
     (fuel_en = word 0 \/ fuel = word 0)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0003)) tcalc_x86_q_fuel_tick_mc /\
                read RIP s = word (pc + 0x0003) /\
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
    ABBREV_TAC `pc_ft = pc + 3` THEN
    X86_STEPS_NORM_TAC TCALC_X86_Q_FUEL_TICK_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
    X86_STEPS_NORM_TAC TCALC_X86_Q_FUEL_TICK_EXEC (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY SAFE_MONOTONE_MAYCHANGE_TAC;
    ASM_CASES_TAC `fuel_en:int32 = word 0` THENL [
      ASM_REWRITE_TAC[] THEN
      ENSURES_INIT_TAC "s0" THEN
      ABBREV_TAC `pc_ft = pc + 3` THEN
      X86_STEPS_NORM_TAC TCALC_X86_Q_FUEL_TICK_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_Q_FUEL_TICK_EXEC (3--4) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY SAFE_MONOTONE_MAYCHANGE_TAC;
      ASM_REWRITE_TAC[] THEN
      ENSURES_INIT_TAC "s0" THEN
      ABBREV_TAC `pc_ft = pc + 3` THEN
      X86_STEPS_NORM_TAC TCALC_X86_Q_FUEL_TICK_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_Q_FUEL_TICK_EXEC (3--5) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_Q_FUEL_TICK_EXEC (6--7) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY SAFE_MONOTONE_MAYCHANGE_TAC
    ]
  ]);;

(* ========================================================================= *)
(* Slice 6: .Lq_bsearch_u64 [0x0349 .. 0x037e) (53 bytes)                    *)
(* ========================================================================= *)

let tcalc_x86_q_bsearch_u64_mc =
  assert_elf_slice "tcalc_x86_q_bsearch_u64_mc" tcalc_x86_core_object 0x0349
[
  0x31; 0xc9;                                (* 349 (+0x000): xor    %ecx,%ecx *)
  0x49; 0x89; 0xf0;                          (* 34b (+0x002): mov    %rsi,%r8 *)
  0x4c; 0x39; 0xc1;                          (* 34e (+0x005): cmp    %r8,%rcx *)
  0x73; 0x28;                                (* 351 (+0x008): jae    37b (+0x032) *)
  0x4c; 0x89; 0xc0;                          (* 353 (+0x00a): mov    %r8,%rax *)
  0x48; 0x29; 0xc8;                          (* 356 (+0x00d): sub    %rcx,%rax *)
  0x48; 0xd1; 0xe8;                          (* 359 (+0x010): shr    $1,%rax *)
  0x48; 0x01; 0xc8;                          (* 35c (+0x013): add    %rcx,%rax *)
  0x4c; 0x8b; 0x0c; 0xc7;                    (* 35f (+0x016): mov    (%rdi,%rax,8),%r9 *)
  0x49; 0x39; 0xd1;                          (* 363 (+0x01a): cmp    %rdx,%r9 *)
  0x74; 0x0d;                                (* 366 (+0x01d): je     375 (+0x02c) *)
  0x72; 0x05;                                (* 368 (+0x01f): jb     36f (+0x026) *)
  0x49; 0x89; 0xc0;                          (* 36a (+0x021): mov    %rax,%r8 *)
  0xeb; 0xdf;                                (* 36d (+0x024): jmp    34e (+0x005) *)
  0x48; 0x8d; 0x48; 0x01;                    (* 36f (+0x026): lea    0x1(%rax),%rcx *)
  0xeb; 0xd9;                                (* 373 (+0x02a): jmp    34e (+0x005) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;              (* 375 (+0x02c): mov    $0x1,%eax *)
  0xc3;                                      (* 37a (+0x031): ret *)
  0x31; 0xc0;                                (* 37b (+0x032): xor    %eax,%eax *)
  0xc3                                       (* 37d (+0x034): ret *)
];;

let TCALC_X86_Q_BSEARCH_U64_EXEC = X86_MK_EXEC_RULE tcalc_x86_q_bsearch_u64_mc;;
let BYTES_LOADED_Q_BSEARCH_U64 =
  prove_queries_slice_loaded 0x0349 tcalc_x86_q_bsearch_u64_mc;;

let q_bsearch_aux = new_recursive_definition num_RECURSION
 `(q_bsearch_aux 0 (arr_fn:num->int64) (key:int64) (lo:num) (hi:num) = F) /\
  (q_bsearch_aux (SUC k) arr_fn key lo hi =
     if hi <= lo then F
     else
       let mid = lo + (hi - lo) DIV 2 in
       let v = arr_fn mid in
       if v = key then T
       else if val v < val key then q_bsearch_aux k arr_fn key (mid + 1) hi
       else q_bsearch_aux k arr_fn key lo mid)`;;

let Q_BSEARCH_SOUND_COMPLETE = prove
 (`!k arr_fn key lo hi.
     hi - lo <= k /\
     (!i j. lo <= i /\ i < j /\ j < hi ==> val (arr_fn i) < val (arr_fn j))
     ==> (q_bsearch_aux k arr_fn key lo hi <=> ?i. lo <= i /\ i < hi /\ arr_fn i = key)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[q_bsearch_aux; LET_DEF; LET_END_DEF] THENL [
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

let Q_WORD_USHR1_DIV2 = prove
 (`!x:int64. val (word_ushr x 1) = val x DIV 2`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_USHR; ARITH_RULE `2 EXP 1 = 2`]);;

let TCALC_X86_Q_BSEARCH_LOOP = prove
 (`!k pc arr n arr_fn key lo hi stackpointer returnaddress.
     hi - lo <= k /\ lo <= hi /\ hi <= n /\ 8 * n <= 2 EXP 64
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0349)) tcalc_x86_q_bsearch_u64_mc /\
                read RIP s = word (pc + 0x034e) /\
                read RDI s = arr /\ read RDX s = key /\
                read RCX s = word lo /\ read R8 s = word hi /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (!i. i < n ==> read (memory :> bytes64 (word_add arr (word (8 * i)))) s = arr_fn i))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = (if q_bsearch_aux k arr_fn key lo hi then word 1 else word 0))
           (MAYCHANGE [RIP; RSP; RAX; RCX; R8; R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[q_bsearch_aux; SOME_FLAGS; LET_DEF; LET_END_DEF] THENL [
    STRIP_TAC THEN SUBGOAL_THEN `hi:num = lo` SUBST_ALL_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_bs = pc + 0x0349` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_bs + 5)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_bs" THEN REWRITE_TAC[ARITH_RULE `(pc + 841) + 5 = pc + 846`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_Q_BSEARCH_U64_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
    X86_STEPS_NORM_TAC TCALC_X86_Q_BSEARCH_U64_EXEC (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_CASES_TAC `hi <= lo` THENL [
      ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `hi:num = lo` SUBST_ALL_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
      ENSURES_INIT_TAC "s0" THEN
      ABBREV_TAC `pc_bs = pc + 0x0349` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_bs + 5)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_bs" THEN REWRITE_TAC[ARITH_RULE `(pc + 841) + 5 = pc + 846`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_Q_BSEARCH_U64_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
      X86_STEPS_NORM_TAC TCALC_X86_Q_BSEARCH_U64_EXEC (3--4) THEN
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
       REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; Q_WORD_USHR1_DIV2; VAL_WORD_SUB; VAL_WORD; DIMINDEX_64] THEN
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
        ABBREV_TAC `pc_bs = pc + 0x0349` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_bs + 5)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_bs" THEN REWRITE_TAC[ARITH_RULE `(pc + 841) + 5 = pc + 846`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_Q_BSEARCH_U64_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
        X86_STEPS_NORM_TAC TCALC_X86_Q_BSEARCH_U64_EXEC (3--9) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_Q_BSEARCH_U64_EXEC (10--11) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `val ((arr_fn:num->int64) mid) < val (key:int64)` THENL [
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x034e`
           `\s. bytes_loaded s (word (pc + 0x0349)) tcalc_x86_q_bsearch_u64_mc /\
                read RDI s = arr /\ read RDX s = key /\
                read RCX s = word (mid + 1) /\ read R8 s = word hi /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (!i. i < n ==> read (memory :> bytes64 (word_add arr (word (8 * i)))) s = arr_fn i)` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            SUBGOAL_THEN `read (memory :> bytes64 (word_add arr (word (8 * mid)))) s0 = arr_fn mid` ASSUME_TAC THENL
            [ASM_SIMP_TAC[]; ALL_TAC] THEN
            ABBREV_TAC `pc_bs = pc + 0x0349` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_bs + 5)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_bs" THEN REWRITE_TAC[ARITH_RULE `(pc + 841) + 5 = pc + 846`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_BSEARCH_U64_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_BSEARCH_U64_EXEC (3--9) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_BSEARCH_U64_EXEC [10] THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ; ARITH_RULE `~(val (key:int64) <= val ((arr_fn:num->int64) mid)) <=> val (arr_fn mid) < val key`] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_BSEARCH_U64_EXEC (11--12) THEN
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
          ENSURES_SEQUENCE_TAC `pc + 0x034e`
           `\s. bytes_loaded s (word (pc + 0x0349)) tcalc_x86_q_bsearch_u64_mc /\
                read RDI s = arr /\ read RDX s = key /\
                read RCX s = word lo /\ read R8 s = word mid /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (!i. i < n ==> read (memory :> bytes64 (word_add arr (word (8 * i)))) s = arr_fn i)` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            SUBGOAL_THEN `read (memory :> bytes64 (word_add arr (word (8 * mid)))) s0 = arr_fn mid` ASSUME_TAC THENL
            [ASM_SIMP_TAC[]; ALL_TAC] THEN
            ABBREV_TAC `pc_bs = pc + 0x0349` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_bs + 5)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_bs" THEN REWRITE_TAC[ARITH_RULE `(pc + 841) + 5 = pc + 846`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_BSEARCH_U64_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_BSEARCH_U64_EXEC (3--9) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_BSEARCH_U64_EXEC [10] THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ; ARITH_RULE `~(val (key:int64) <= val ((arr_fn:num->int64) mid)) <=> val (arr_fn mid) < val key`] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_BSEARCH_U64_EXEC (11--12) THEN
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

let TCALC_X86_Q_BSEARCH_U64_CORRECT = prove
 (`!pc arr n arr_fn key stackpointer returnaddress.
     8 * n <= 2 EXP 64
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0349)) tcalc_x86_q_bsearch_u64_mc /\
                read RIP s = word (pc + 0x0349) /\
                read RDI s = arr /\ read RSI s = word n /\ read RDX s = key /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (!i. i < n ==> read (memory :> bytes64 (word_add arr (word (8 * i)))) s = arr_fn i))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = (if q_bsearch_aux n arr_fn key 0 n then word 1 else word 0))
           (MAYCHANGE [RIP; RSP; RAX; RCX; R8; R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x034e`
   `\s. bytes_loaded s (word (pc + 0x0349)) tcalc_x86_q_bsearch_u64_mc /\
        read RDI s = arr /\ read RDX s = key /\
        read RCX s = word 0 /\ read R8 s = word n /\
        read RSP s = stackpointer /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        (!i. i < n ==> read (memory :> bytes64 (word_add arr (word (8 * i)))) s = arr_fn i)` THEN
  CONJ_TAC THENL [
    ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_bs = pc + 0x0349` THEN
    X86_STEPS_NORM_TAC TCALC_X86_Q_BSEARCH_U64_EXEC (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `read memory s2 = read memory s0`
      (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded]) THENL
    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_bs" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC);
    MP_TAC (SPECL [`n:num`; `pc:num`; `arr:int64`; `n:num`; `arr_fn:num->int64`;
                   `key:int64`; `0`; `n:num`; `stackpointer:int64`; `returnaddress:int64`]
                  TCALC_X86_Q_BSEARCH_LOOP) THEN
    ASM_REWRITE_TAC[SUB_0; LE_REFL; LE_0; SOME_FLAGS] THEN IH_ENSURES_TAC
  ]);;

let () = Printf.printf "[PROVED] queries_link (trampoline 3B + fuel_tick 40B + bsearch_u64 53B)\n%!";;

let IVAL_WORD_0 = prove
 (`ival (word 0:int64) = &0`,
  REWRITE_TAC[ival; VAL_WORD_0; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let IVAL_WORD_NEG1 = prove
 (`ival (word 0xffffffffffffffff:int64) = --(&1)`,
  REWRITE_TAC[ival; VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let Q_SIGNED_LT_CMP64 = SIGNED_CMP64_FLAGS;;

let WORD_4_MUL_WORD = prove
 (`!(j:num). word_mul (word 4) (word j:int64) = word (4 * j) /\
             word_mul (word j:int64) (word 4) = word (4 * j)`,
  GEN_TAC THEN REWRITE_TAC[WORD_MUL] THEN CONV_TAC WORD_RULE);;

(* ========================================================================= *)
(* Abstract workspace-frame algebra for host callback composition            *)
(* ========================================================================= *)

let q_ws_frame_ok = new_definition
 `q_ws_frame_ok (ws_frame:x86state->x86state->bool) <=>
    ((=) subsumed ws_frame) /\
    (ws_frame ,, ws_frame = ws_frame) /\
    (!a:int64 n:num. ws_frame ,, ASSIGNS (memory :> bytes (a, n)) =
                     ASSIGNS (memory :> bytes (a, n)) ,, ws_frame) /\
    (!c:(x86state,int64)component. orthogonal_components memory c ==>
      ws_frame ,, ASSIGNS c = ASSIGNS c ,, ws_frame) /\
    (!c:(x86state,bool)component. orthogonal_components memory c ==>
      ws_frame ,, ASSIGNS c = ASSIGNS c ,, ws_frame) /\
    (!c:(x86state,(uarch_event)list)component. orthogonal_components memory c ==>
      ws_frame ,, ASSIGNS c = ASSIGNS c ,, ws_frame) /\
    (!c:(x86state,int64)component. orthogonal_components memory c ==>
      !s s'. ws_frame s s' ==> read c s' = read c s)`;;

let Q_WS_FRAME_OK_ID = prove
 (`q_ws_frame_ok (=)`,
  REWRITE_TAC[q_ws_frame_ok; SUBSUMED_REFL; SEQ_ID] THEN MESON_TAC[]);;

let Q_WS_FRAME_OK_BYTES = prove
 (`!(a:int64) (n:num). q_ws_frame_ok (MAYCHANGE [memory :> bytes (a, n)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[q_ws_frame_ok; MAYCHANGE; SEQ_ID] THEN
  REPEAT CONJ_TAC THENL [
    MATCH_MP_TAC SUBSUMED_ID_EXTENSIONALLY_VALID_COMPONENT THEN
    CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV;
    MATCH_ACCEPT_TAC ASSIGNS_MEM_BYTES_IDEMPOT;
    REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC ASSIGNS_MEM_BYTES_SWAP;
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM (fun h -> ACCEPT_TAC (CONJUNCT1 (MATCH_MP (ISPECL [`c:(x86state,int64)component`; `bytes (a:int64, n:num)`] ASSIGNS_MEM_SUB_SWAP_ORTH) h)));
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM (fun h -> ACCEPT_TAC (CONJUNCT1 (MATCH_MP (ISPECL [`c:(x86state,bool)component`; `bytes (a:int64, n:num)`] ASSIGNS_MEM_SUB_SWAP_ORTH) h)));
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM (fun h -> ACCEPT_TAC (CONJUNCT1 (MATCH_MP (ISPECL [`c:(x86state,(uarch_event)list)component`; `bytes (a:int64, n:num)`] ASSIGNS_MEM_SUB_SWAP_ORTH) h)));
    REPEAT GEN_TAC THEN REWRITE_TAC[orthogonal_components] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`s:x86state`; `s':x86state`] THEN
    REWRITE_TAC[ASSIGNS; assign; WRITE_COMPONENT_COMPOSE; READ_COMPONENT_COMPOSE] THEN
    DISCH_THEN (CHOOSE_THEN (SUBST1_TAC o SYM)) THEN ASM_REWRITE_TAC[]
  ]);;

let Q_WS_FRAME_OK_SEQ = prove
 (`!(f:x86state->x86state->bool) (g:x86state->x86state->bool).
     q_ws_frame_ok f /\ q_ws_frame_ok g /\ f ,, g = g ,, f ==> q_ws_frame_ok (f ,, g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[q_ws_frame_ok] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
                (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) (fun hfg ->
  REPEAT CONJ_TAC THENL [
    MATCH_MP_TAC SUBSUMED_ID_SEQ THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    SUBGOAL_THEN `((f:x86state->x86state->bool) ,, (g:x86state->x86state->bool)) ,, (f ,, g) = (f ,, f) ,, (g ,, g)`
      (fun th -> REWRITE_TAC[th] THEN ASM_REWRITE_TAC[]) THEN
    REWRITE_TAC[GSYM SEQ_ASSOC] THEN AP_TERM_TAC THEN
    REWRITE_TAC[SEQ_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ACCEPT_TAC (SYM hfg);
    REPEAT GEN_TAC THEN
    TRANS_TAC EQ_TRANS `(f:x86state->x86state->bool) ,, (ASSIGNS (memory :> bytes (a:int64, n:num)) ,, (g:x86state->x86state->bool))` THEN CONJ_TAC THENL
    [REWRITE_TAC[GSYM SEQ_ASSOC] THEN AP_TERM_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
     REWRITE_TAC[SEQ_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC];
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `(f:x86state->x86state->bool) ,, (ASSIGNS (c:(x86state,int64)component) ,, (g:x86state->x86state->bool))` THEN CONJ_TAC THENL
    [REWRITE_TAC[GSYM SEQ_ASSOC] THEN AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[SEQ_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `(f:x86state->x86state->bool) ,, (ASSIGNS (c:(x86state,bool)component) ,, (g:x86state->x86state->bool))` THEN CONJ_TAC THENL
    [REWRITE_TAC[GSYM SEQ_ASSOC] THEN AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[SEQ_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `(f:x86state->x86state->bool) ,, (ASSIGNS (c:(x86state,(uarch_event)list)component) ,, (g:x86state->x86state->bool))` THEN CONJ_TAC THENL
    [REWRITE_TAC[GSYM SEQ_ASSOC] THEN AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[SEQ_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SEQ_PRESERVES_READ THEN
    CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC
  ]))));;

let Q_WS_FRAME_OK_CONS_BYTES = prove
 (`!(a:int64) (n:num) (g:x86state->x86state->bool).
     q_ws_frame_ok g ==> q_ws_frame_ok (MAYCHANGE [memory :> bytes (a, n)] ,, g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC Q_WS_FRAME_OK_SEQ THEN
  ASM_REWRITE_TAC[Q_WS_FRAME_OK_BYTES] THEN
  REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
  FIRST_ASSUM (fun th -> ACCEPT_TAC (SYM (SPECL [`a:int64`; `n:num`] (el 2 (CONJUNCTS (REWRITE_RULE[q_ws_frame_ok] th)))))));;

let Q_WS_FRAME_OK_NEG = prove
 (`~q_ws_frame_ok (\s s':x86state. F)`,
  REWRITE_TAC[q_ws_frame_ok; subsumed] THEN MESON_TAC[]);;

let Q_FAST_MAYCHANGE_IDEMPOT_TAC : tactic =
  let mem_tm = `memory` in
  let get_mem_orth c = ORTHOGONAL_COMPONENTS_RULE2 mem_tm c in
  let dest_mem_sub t =
    match t with
    | Comb(Comb(Const(":>", _), m), e) when m = mem_tm -> Some e
    | _ -> None in
  let dest_bytes_pair e =
    match e with
    | Comb(Const("bytes", _), Comb(Comb(Const(",", _), a), m)) -> Some (a, m)
    | _ -> None in
  let bytes_norm_conv =
    GEN_REWRITE_CONV TOP_DEPTH_CONV
      [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
       ASSIGNS_BYTES128; ASSIGNS_BYTES256] in
  let the_truth = `true` in
  let i64_ty = `:(x86state,int64)component` in
  let bool_ty = `:(x86state,bool)component` in
  let ev_ty = `:(x86state,(uarch_event)list)component` in
  fun (asl, w as gl) ->
    let ws_rules =
      mapfilter (fun (_, th) ->
        let c = concl th in
        if is_comb c && is_const (rator c) && fst (dest_const (rator c)) = "q_ws_frame_ok" then
          let wf = rand c in
          let cjs = CONJUNCTS (REWRITE_RULE[q_ws_frame_ok] th) in
          match cjs with
          | [_; c_idem; c_bytes; c_i64; c_bool; c_ev; _] -> (wf, c_idem, c_bytes, c_i64, c_bool, c_ev)
          | _ -> fail()
        else fail()) asl in
    if ws_rules = [] then FAST_MAYCHANGE_IDEMPOT_TAC gl else
    let swap_wf wf c_bytes c_i64 c_bool c_ev y =
      match dest_mem_sub y with
      | Some ey ->
          (match dest_bytes_pair ey with
           | Some (a, m) -> SPECL [a; m] c_bytes
           | None -> failwith "swap_wf_mem")
      | None when is_const y ->
          let ty = type_of y in
          let orth_th = get_mem_orth y in
          if ty = i64_ty then MP (SPEC y c_i64) orth_th
          else if ty = bool_ty then MP (SPEC y c_bool) orth_th
          else if ty = ev_ty then MP (SPEC y c_ev) orth_th
          else failwith "swap_wf_const_ty"
      | _ -> failwith "swap_wf" in
    let fast_swap_conv tm =
      match tm with
      | Comb(Comb(Const(",,", _), x), y) when x = y -> REFL tm
      | Comb(Comb(Const(",,", _), Comb(Const("ASSIGNS", _), x)), Comb(Const("ASSIGNS", _), y)) ->
          (match dest_mem_sub x, dest_mem_sub y with
           | Some ex, Some ey ->
               (match dest_bytes_pair ex, dest_bytes_pair ey with
                | Some (a, m), Some (b, n) -> SPECL [a; m; b; n] ASSIGNS_MEM_BYTES_SWAP
                | _ -> ASSIGNS_SWAP_CONV tm)
           | Some ex, None when is_const y ->
               (try ISPEC ex (CONJUNCT1 (MATCH_MP (ISPEC y ASSIGNS_MEM_SUB_SWAP_ORTH) (get_mem_orth y)))
                with _ -> ASSIGNS_SWAP_CONV tm)
           | None, Some ey when is_const x ->
               (try ISPEC ey (CONJUNCT2 (MATCH_MP (ISPEC x ASSIGNS_MEM_SUB_SWAP_ORTH) (get_mem_orth x)))
                with _ -> ASSIGNS_SWAP_CONV tm)
           | _ -> ASSIGNS_SWAP_CONV tm)
      | Comb(Comb(Const(",,", _), wf), Comb(Const("ASSIGNS", _), y)) ->
          let (_, _, c_bytes, c_i64, c_bool, c_ev) =
            tryfind (fun (w', _, _, _, _, _ as r) -> if w' = wf then r else fail()) ws_rules in
          swap_wf wf c_bytes c_i64 c_bool c_ev y
      | Comb(Comb(Const(",,", _), Comb(Const("ASSIGNS", _), x)), wf) ->
          let (_, _, c_bytes, c_i64, c_bool, c_ev) =
            tryfind (fun (w', _, _, _, _, _ as r) -> if w' = wf then r else fail()) ws_rules in
          SYM (swap_wf wf c_bytes c_i64 c_bool c_ev x)
      | _ -> failwith "q_fast_swap_conv" in
    let fast_idempot_conv tm =
      match tm with
      | Comb(Comb(Const(",,", _), Comb(Const("ASSIGNS", _), x)), Comb(Const("ASSIGNS", _), y)) when x = y ->
          (match dest_mem_sub x with
           | Some ex ->
               (match dest_bytes_pair ex with
                | Some (a, m) -> SPECL [a; m] ASSIGNS_MEM_BYTES_IDEMPOT
                | None -> ASSIGNS_IDEMPOT_CONV tm)
           | None -> ASSIGNS_IDEMPOT_CONV tm)
      | Comb(Comb(Const(",,", _), wf), wf') when wf = wf' ->
          let (_, c_idem, _, _, _, _) =
            tryfind (fun (w', _, _, _, _, _ as r) -> if w' = wf then r else fail()) ws_rules in
          c_idem
      | _ -> ASSIGNS_IDEMPOT_CONV tm in
    let rec move_back tm =
      try
        let th0 = GEN_REWRITE_CONV I [GSYM SEQ_ASSOC] tm in
        let ltm, rtm = dest_comb (rand (concl th0)) in
        let (p, th1) = move_back rtm in
        let th2 = TRANS th0 (AP_TERM ltm th1) in
        if p <> 0 then (p, th2) else
        let th3 = GEN_REWRITE_RULE RAND_CONV [SEQ_ASSOC] th2 in
        (try 1, CONV_RULE (RAND_CONV (LAND_CONV fast_idempot_conv)) th3
         with Failure _ ->
           try
             let th4 = CONV_RULE (RAND_CONV (LAND_CONV fast_swap_conv)) th3 in
             0, GEN_REWRITE_RULE RAND_CONV [GSYM SEQ_ASSOC] th4
           with Failure _ -> -1, th2)
      with Failure _ ->
        try 1, fast_idempot_conv tm
        with Failure _ ->
          try 0, fast_swap_conv tm
          with Failure _ -> -1, REFL tm in
    let rec seq_absorb tm =
      match tm with
      | Comb(Comb(Const(",,", _), _), Comb(Comb(Const(",,", _), _), _)) ->
          let th0 = GEN_REWRITE_CONV I [SEQ_ASSOC] tm in
          let lop, rtm = dest_comb (rand (concl th0)) in
          let op, ltm = dest_comb lop in
          let n, th1 = move_back ltm in
          if n <> 1 then failwith "q_fast_seq_absorb" else
          let th2 = TRANS th0 (AP_THM (AP_TERM op th1) rtm) in
          TRANS th2 (seq_absorb (rand (concl th2)))
      | _ ->
          let n, th = move_back tm in
          if n <> 1 then failwith "q_fast_seq_absorb" else th in
    match w with
    | Comb(Comb(Const("=", _) as etm, Comb(Comb(Const(",,", _) as ctm, ltm), rtm)), stm)
        when ltm = stm && rtm = stm ->
        if is_gabs ltm && snd (strip_gabs ltm) = the_truth then
          MATCH_ACCEPT_TAC SEQ_TRIVIAL gl
        else
          let th1 = (GEN_REWRITE_CONV TOP_DEPTH_CONV [SOME_FLAGS] THENC
                     MAYCHANGE_CANON_CONV THENC bytes_norm_conv) stm in
          let th2 = MK_BINOP ctm (th1, th1) in
          let th3 = MK_BINOP etm (th2, th1) in
          let th4 =
            if is_const (rand (concl th1)) then ISPEC (rand (concl th1)) (CONJUNCT1 SEQ_ID)
            else seq_absorb (lhand (rand (concl th3))) in
          ACCEPT_TAC (EQ_MP (SYM th3) th4) gl
    | _ -> failwith "Q_FAST_MAYCHANGE_IDEMPOT_TAC";;

let Q_SUBSUMED_ID_MAYCHANGE_TAC : tactic =
  CONV_TAC (RAND_CONV MAYCHANGE_CANON_CONV) THEN
  REPEAT (MATCH_MP_TAC SUBSUMED_ID_SEQ THEN CONJ_TAC) THEN
  TRY (MATCH_ACCEPT_TAC (ISPEC `(=)` SUBSUMED_REFL)) THEN
  TRY (FIRST_ASSUM (fun th ->
    let c = concl th in
    if is_comb c && is_const (rator c) && fst (dest_const (rator c)) = "q_ws_frame_ok" then
      MATCH_ACCEPT_TAC (CONJUNCT1 (REWRITE_RULE[q_ws_frame_ok] th))
    else fail()) THEN NO_TAC) THEN
  MATCH_MP_TAC SUBSUMED_ID_EXTENSIONALLY_VALID_COMPONENT THEN
  CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV THEN NO_TAC;;

let SAFE_SUBSUMED_MAYCHANGE_TAC : tactic =
  let lemma_step = prove
   (`(D ,, D = D ==> C1 subsumed D) /\
     (D ,, D = D ==> C2 subsumed D)
     ==> (D ,, D = D ==> (C1 ,, C2) subsumed D)`,
    MESON_TAC[SUBSUMED_FOR_SEQ])
  and lemma_start = prove
   (`D ,, D = D /\
     (D ,, D = D ==> C1 subsumed D) /\
     (D ,, D = D ==> C2 subsumed D)
    ==> (C1 ,, C2) subsumed D`,
    MESON_TAC[SUBSUMED_FOR_SEQ]) in
  let is_seq_tm t =
    is_comb t && is_comb (rator t) &&
    let op = rator (rator t) in
    is_const op && fst (dest_const op) = ",," in
  let has_mem t =
    can (find_term (fun x -> is_const x && fst (dest_const x) = "memory")) t in
  let rec tac (asl, w as gl) =
    let lhs_t = lhand w and rhs_t = rand w in
    if is_seq_tm lhs_t then failwith ("SAFE_SUBSUMED_MAYCHANGE_TAC: unsplit lhs: " ^ string_of_term w) else
    if is_seq_tm rhs_t then
      let d1 = lhand rhs_t and d2 = rand rhs_t in
      if not (has_mem lhs_t) then
        if d1 = lhs_t then
          (MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
            [MATCH_ACCEPT_TAC SUBSUMED_REFL; Q_SUBSUMED_ID_MAYCHANGE_TAC]) gl
        else if is_seq_tm d1 && can (find_term ((=) lhs_t)) d1 then
          (MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
            [tac; Q_SUBSUMED_ID_MAYCHANGE_TAC]) gl
        else
          (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
            [Q_SUBSUMED_ID_MAYCHANGE_TAC; tac]) gl
      else
        let left_first = has_mem d1 in
        if left_first then
          ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
              [tac; Q_SUBSUMED_ID_MAYCHANGE_TAC]) ORELSE
           (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
              [Q_SUBSUMED_ID_MAYCHANGE_TAC; tac])) gl
        else
          ((MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
              [Q_SUBSUMED_ID_MAYCHANGE_TAC; tac]) ORELSE
           (MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
              [tac; Q_SUBSUMED_ID_MAYCHANGE_TAC])) gl
    else
      if lhs_t = rhs_t then MATCH_ACCEPT_TAC SUBSUMED_REFL gl
      else SAFE_SUBSUMED_ASSIGNS_TAC gl in
  let keep_subsumed_assum th =
    let c = concl th in
    (is_comb c && is_const (rator c) && fst (dest_const (rator c)) = "q_ws_frame_ok") ||
    (not (q_term_has_x86state c) &&
     not (can (find_term (fun t -> is_const t &&
       mem (fst (dest_const t)) ["ensures"; "eventually"; "maychange"; "bytes_loaded"; "MAYCHANGE"; "ASSIGNS"])) c)) in
  fun (asl, w as gl) ->
    (REWRITE_TAC[SOME_FLAGS] THEN
     (MATCH_ACCEPT_TAC SUBSUMED_TRIVIAL ORELSE (
     TRY (W (fun (_, w) ->
       if can (find_term (fun t -> is_const t && fst (dest_const t) = "COND")) w
       then COND_CASES_TAC else failwith "no COND")) THEN
     CONV_TAC (BINOP_CONV MAYCHANGE_CANON_CONV) THEN
     TRY (MATCH_MP_TAC lemma_start THEN CONJ_TAC THENL
           [(Q_FAST_MAYCHANGE_IDEMPOT_TAC ORELSE FAST_MAYCHANGE_IDEMPOT_TAC ORELSE MAYCHANGE_IDEMPOT_TAC) THEN NO_TAC; CONJ_TAC] THEN
          REPEAT (MATCH_MP_TAC lemma_step THEN CONJ_TAC) THEN
          DISCH_THEN (K ALL_TAC)) THEN
     ((POP_ASSUM_LIST (fun ths -> MAP_EVERY ASSUME_TAC (List.rev (filter keep_subsumed_assum ths))) THEN tac)
      ORELSE tac)))) gl;;

let SAFE_MONOTONE_MAYCHANGE_TAC : tactic =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  fun (asl, w as gl) ->
    if not (can (find_term (fun t -> is_const t && mem (fst (dest_const t)) ["MAYCHANGE"; "ASSIGNS"])) w)
    then
      let interesting = mapfilter (fun (_, th) ->
        let s = string_of_term (concl th) in
        if String.length s < 140 then s else fail()) asl in
      failwith ("SAFE_MONOTONE_MAYCHANGE_TAC on non-maychange goal: " ^ string_of_term w ^
                "\n  short assums:\n  " ^ String.concat "\n  " interesting)
    else
      (FIRST_ASSUM
        (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
       REWRITE_TAC[ETA_AX] THEN SAFE_SUBSUMED_MAYCHANGE_TAC) gl;;

let STACK_MAYCHANGE_TAC frame_sz_tm =
  NORM_STACK_ASSUMS_TAC THEN
  RULE_ASSUM_STACK_FRAME_TAC frame_sz_tm THEN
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

let ENSURES_SEQUENCE_TAC =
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
  let raw_seq = ENSURES_SEQUENCE_TAC in
  fun n q (asl, w as gl) ->
    let q' = inst_goal_tyvars gl q in
    let has_ws = exists (fun (_, th) ->
      let c = concl th in
      is_comb c && is_const (rator c) && fst (dest_const (rator c)) = "q_ws_frame_ok") asl in
    let fast_seq () =
      (MATCH_MP_TAC pth THEN MAP_EVERY EXISTS_TAC [n; q'] THEN BETA_TAC THEN
       CONJ_TAC THENL [(Q_FAST_MAYCHANGE_IDEMPOT_TAC ORELSE FAST_MAYCHANGE_IDEMPOT_TAC) THEN NO_TAC; ALL_TAC]) gl in
    if has_ws then
      (try fast_seq () with Failure _ -> raw_seq n q' gl)
    else
      (try raw_seq n q' gl with Failure _ -> fast_seq ());;

let MATCH_MP_TAC =
  let raw_mmt = MATCH_MP_TAC in
  fun th gl ->
    try raw_mmt th gl
    with Failure _ ->
      raw_mmt (REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP; CONJ_ASSOC] th) gl;;

let SEQ_PRESERVES_PRED = prove
 (`!(R1:A->A->bool) (R2:A->A->bool) (P:A->bool).
     (!s s'. R1 s s' ==> P s ==> P s') /\ (!s s'. R2 s s' ==> P s ==> P s')
     ==> (!s s'. (R1 ,, R2) s s' ==> P s ==> P s')`,
  REWRITE_TAC[seq] THEN MESON_TAC[]);;

let READ_BYTES_FROM_CONTAINED = prove
 (`!(base:int64) (len:num) (a:int64) (m:num) (s:x86state) (s':x86state).
     contained_modulo (2 EXP 64) (val a, m) (val base, len) /\
     read (memory :> bytes (base, len)) s' = read (memory :> bytes (base, len)) s
     ==> read (memory :> bytes (a, m)) s' = read (memory :> bytes (a, m)) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM DIMINDEX_64; CONTAINED_MODULO_WORDWISE; READ_COMPONENT_COMPOSE; READ_BYTES_EQ] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
  STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?j:num. word_add a (word i:int64) = word_add base (word j) /\ j < len`
    (CHOOSE_THEN (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THENL
  [FIRST_X_ASSUM (MP_TAC o SPEC `word_add a (word i:int64)`) THEN
   ANTS_TAC THENL [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]; MESON_TAC[]];
   ASM_SIMP_TAC[]]);;

let READ_BYTES64_FROM_CONTAINED = prove
 (`!(base:int64) (len:num) (a:int64) (s:x86state) (s':x86state).
     contained_modulo (2 EXP 64) (val a, 8) (val base, len) /\
     read (memory :> bytes (base, len)) s' = read (memory :> bytes (base, len)) s
     ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  MATCH_MP_TAC READ_BYTES_FROM_CONTAINED THEN
  MAP_EVERY EXISTS_TAC [`base:int64`; `len:num`] THEN ASM_REWRITE_TAC[]);;

let READ_BYTES32_FROM_CONTAINED = prove
 (`!(base:int64) (len:num) (a:int64) (s:x86state) (s':x86state).
     contained_modulo (2 EXP 64) (val a, 4) (val base, len) /\
     read (memory :> bytes (base, len)) s' = read (memory :> bytes (base, len)) s
     ==> read (memory :> bytes32 a) s' = read (memory :> bytes32 a) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[bytes32; READ_COMPONENT_COMPOSE] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  MATCH_MP_TAC READ_BYTES_FROM_CONTAINED THEN
  MAP_EVERY EXISTS_TAC [`base:int64`; `len:num`] THEN ASM_REWRITE_TAC[]);;

let READ_BYTES8_FROM_CONTAINED = prove
 (`!(base:int64) (len:num) (a:int64) (s:x86state) (s':x86state).
     contained_modulo (2 EXP 64) (val a, 1) (val base, len) /\
     read (memory :> bytes (base, len)) s' = read (memory :> bytes (base, len)) s
     ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[bytes8; READ_COMPONENT_COMPOSE] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  MATCH_MP_TAC READ_BYTES_FROM_CONTAINED THEN
  MAP_EVERY EXISTS_TAC [`base:int64`; `len:num`] THEN ASM_REWRITE_TAC[]);;

let READ_BYTELIST_FROM_CONTAINED = prove
 (`!(base:int64) (len:num) (a:int64) (m:num) (s:x86state) (s':x86state).
     contained_modulo (2 EXP 64) (val a, m) (val base, len) /\
     read (memory :> bytes (base, len)) s' = read (memory :> bytes (base, len)) s
     ==> read (memory :> bytelist (a, m)) s' = read (memory :> bytelist (a, m)) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[bytelist; READ_COMPONENT_COMPOSE] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  MATCH_MP_TAC READ_BYTES_FROM_CONTAINED THEN
  MAP_EVERY EXISTS_TAC [`base:int64`; `len:num`] THEN ASM_REWRITE_TAC[]);;

let CONTAINED_STACK_SUB_64 = prove
 (`!(stk:int64) (a:num) (b:num) (len_a:num) (len_b:num).
     a <= b /\ (b - a) + len_a <= len_b /\ b < 2 EXP 64
     ==> contained_modulo (2 EXP 64) (val (word_sub stk (word a)), len_a)
                                     (val (word_sub stk (word b)), len_b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_sub (stk:int64) (word a) = word_add (word_sub stk (word b)) (word (b - a))` SUBST1_TAC THENL
  [SUBGOAL_THEN `word (b:num):int64 = word_add (word (b - a)) (word a)`
     (fun h -> REWRITE_TAC[h] THEN CONV_TAC WORD_RULE) THEN
   REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
   SAFE_CONTAINED_TAC]);;

let CONTAINED_STACK_TOP_64 = prove
 (`!(stk:int64) (b:num) (len_a:num) (len_b:num).
     b + len_a <= len_b /\ b < 2 EXP 64
     ==> contained_modulo (2 EXP 64) (val stk, len_a)
                                     (val (word_sub stk (word b)), len_b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`stk:int64`; `0`; `b:num`; `len_a:num`; `len_b:num`] CONTAINED_STACK_SUB_64) THEN
  REWRITE_TAC[WORD_SUB_0; SUB_0; LE_0] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let q_ro_mem_defs = ro_mem_defs;;

(* Fast preservation of registered read-only memory predicates `P ... sN`:
   if `mc_th` has no memory writes, prove `read memory sN = read memory s0` once
   and transport `P ... s0` directly; otherwise unpack `P ... s0` once and prove
   each conjunct via `PRESERVE_READ_BY_MAYCHANGE_TAC`. *)
let rec q_find_ant asl ant =
  try snd (find (fun (_, a) -> concl a = ant) asl)
  with Failure _ ->
    if is_conj ant then
      let a1, a2 = dest_conj ant in
      CONJ (q_find_ant asl a1) (q_find_ant asl a2)
    else fail();;

let Q_UNLOCK_COND_NONOVERLAP_ONCE_TAC : tactic =
  fun (asl, _ as gl) ->
    let ths = mapfilter (fun (_, h) ->
      let c = concl h in
      if is_imp c && can (find_term (fun t -> is_const t && fst (dest_const t) = "nonoverlapping")) (rand c) then
        MP h (q_find_ant asl (lhand c))
      else fail()) asl in
    MAP_EVERY STRIP_ASSUME_TAC ths gl;;

let Q_UNLOCK_COND_NONOVERLAP_TAC : tactic =
  Q_UNLOCK_COND_NONOVERLAP_ONCE_TAC THEN Q_UNLOCK_COND_NONOVERLAP_ONCE_TAC;;

let Q_CONTR_VAL0_TAC : tactic =
  FIRST_ASSUM (fun th ->
    let c = concl th in
    if is_comb c && is_comb (rator c) && rator (rator c) = `(<):num->num->bool` then
      match rand c with
      | Comb(Const("val", _), Comb(Const("word", _), n)) when n = `0` ->
          CONTR_TAC (REWRITE_RULE[VAL_WORD_0; LT] th)
      | _ -> fail()
    else fail());;

let Q_CONTR_WORD_TAC : tactic =
  Q_CONTR_VAL0_TAC ORELSE
  FIRST_ASSUM (fun th ->
    let c = concl th in
    if is_eq c && is_comb (lhs c) && is_comb (rhs c) &&
       is_const (rator (lhs c)) && fst (dest_const (rator (lhs c))) = "word" &&
       is_const (rator (rhs c)) && fst (dest_const (rator (rhs c))) = "word" &&
       is_numeral (rand (lhs c)) && is_numeral (rand (rhs c)) &&
       rand (lhs c) <> rand (rhs c) then
      CONTR_TAC (CONV_RULE (ONCE_REWRITE_CONV[GSYM VAL_EQ] THENC
                            REWRITE_CONV[VAL_WORD; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THENC
                            NUM_REDUCE_CONV) th)
    else fail()) ORELSE
  FIRST_ASSUM (fun h ->
    if is_neg (concl h) then
      let pos = rand (concl h) in
      FIRST_ASSUM (fun h2 ->
        if concl h2 = pos then
          CONTR_TAC (MP (NOT_ELIM h) h2)
        else fail())
    else fail());;

let Q_RO_PRES_CORE_TAC (pre_mem_tac:tactic) : tactic =
  fun (asl, w as gl) ->
    let p_fn, sN = dest_comb w in
    if type_of sN <> `:x86state` then failwith "Q_RO_PRES_TAC: not state pred" else
    let def_heads = mapfilter (fun d ->
      fst (dest_const (fst (strip_comb (lhs (snd (strip_forall (concl d)))))))) !q_ro_mem_defs in
    let h_tm = fst (strip_comb p_fn) in
    if not (is_const h_tm && mem (fst (dest_const h_tm)) def_heads) then
      failwith "Q_RO_PRES_TAC: not ro_mem pred"
    else
    let mc_th = tryfind (fun (_, th) ->
      let c = concl th in
      if is_comb c && rand c = sN &&
         can (find_term (fun t -> is_const t &&
           mem (fst (dest_const t)) ["MAYCHANGE"; "ASSIGNS"])) c
      then th else fail()) asl in
    let s0 = rand (rator (concl mc_th)) in
    let s0_pred = mk_comb (p_fn, s0) in
    let no_mem_write =
      not (can (find_term (fun t -> is_const t && fst (dest_const t) = "memory")) (concl mc_th)) in
    if no_mem_write then
      (SUBGOAL_THEN (mk_eq (mk_comb (`read memory`, sN), mk_comb (`read memory`, s0)))
         (fun eq_th ->
            FIRST_ASSUM (fun h ->
              if concl h = s0_pred then
                MP_TAC h THEN
                PURE_REWRITE_TAC (!q_ro_mem_defs @ [LET_DEF; LET_END_DEF; READ_COMPONENT_COMPOSE]) THEN
                PURE_REWRITE_TAC [eq_th] THEN
                DISCH_THEN ACCEPT_TAC
              else fail())
            ORELSE
            FIRST_X_ASSUM (fun h ->
              let ch = concl h in
              if is_comb ch && rand ch = s0 && fst (strip_comb ch) = h_tm then
                let eq_rews = mapfilter (fun (_, a) ->
                  let ca = concl a in
                  if is_eq ca && is_var (lhs ca) && not (mem (lhs ca) (frees (rhs ca))) then a else fail()) asl in
                MP_TAC (REWRITE_RULE eq_rews h) THEN
                PURE_REWRITE_TAC (!q_ro_mem_defs @ [LET_DEF; LET_END_DEF; READ_COMPONENT_COMPOSE]) THEN
                PURE_REWRITE_TAC [eq_th] THEN
                (DISCH_THEN ACCEPT_TAC ORELSE (ASM_REWRITE_TAC[] THEN (DISCH_THEN ACCEPT_TAC ORELSE ASM_SIMP_TAC[])))
              else fail())) THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC) gl
    else
      (let stack_collapse_tac : tactic =
         fun (asl', _ as gl') ->
           let sp_tm = `stackpointer:int64` in
           let rec find_sp_sz tm =
             match tm with
             | Comb(Comb(Const("word_sub", _), v), Comb(Const("word", _), sz)) when v = sp_tm -> sz
             | Comb(f, x) -> (try find_sp_sz f with Failure _ -> find_sp_sz x)
             | Abs(_, b) -> find_sp_sz b
             | _ -> failwith "no_sp_sz" in
           let fsz_tm =
             tryfind (fun (_, th) ->
               let c = concl th in
               if can (find_term (fun t -> is_const t && fst (dest_const t) = "nonoverlapping")) c
               then find_sp_sz c else fail()) asl' in
           let base_tm = mk_comb (mk_comb (`word_sub:int64->int64->int64`, sp_tm),
                                  mk_comb (`word:num->int64`, fsz_tm)) in
           let collapsed =
             subst [base_tm, `a:int64`; fsz_tm, `n:num`]
               `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
                 MAYCHANGE SOME_FLAGS ,,
                 MAYCHANGE [memory :> bytes (a:int64, n:num)] ,,
                 MAYCHANGE [events])` in
           let goal_tm = mk_comb (mk_comb (collapsed, s0), sN) in
           (SUBGOAL_THEN goal_tm ASSUME_TAC THENL
            [NORM_STACK_ASSUMS_TAC THEN pre_mem_tac THEN SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC; ALL_TAC]) gl' in
       TRY stack_collapse_tac THEN
       (FIRST_ASSUM (fun h ->
          if concl h = s0_pred then
            STRIP_ASSUME_TAC
              (REWRITE_RULE[IMP_AND_DISTRIB; FORALL_AND_THM]
                (CONV_RULE (DEPTH_CONV BETA_CONV)
                  (REWRITE_RULE (!q_ro_mem_defs @ [LET_DEF; LET_END_DEF]) h)))
          else fail())
        ORELSE
        FIRST_ASSUM (fun h ->
          let ch = concl h in
          if is_comb ch && rand ch = s0 && fst (strip_comb ch) = h_tm then
            STRIP_ASSUME_TAC
              (REWRITE_RULE[IMP_AND_DISTRIB; FORALL_AND_THM]
                (CONV_RULE (DEPTH_CONV BETA_CONV)
                  (REWRITE_RULE (!q_ro_mem_defs @ [LET_DEF; LET_END_DEF]) h)))
          else fail())) THEN
       REWRITE_TAC (!q_ro_mem_defs @ [LET_DEF; LET_END_DEF]) THEN
       CONV_TAC (DEPTH_CONV BETA_CONV) THEN
       REWRITE_TAC[IMP_AND_DISTRIB; FORALL_AND_THM] THEN
       pre_mem_tac THEN
       REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
       TRY (Q_CONTR_WORD_TAC THEN NO_TAC) THEN
       Q_UNLOCK_COND_NONOVERLAP_TAC THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]) gl;;

let Q_RO_PRES_TAC : tactic = Q_RO_PRES_CORE_TAC ALL_TAC;;

let Q_RO_PRES_STACK_TAC (frame_sz_tm:term) : tactic =
  Q_RO_PRES_CORE_TAC (RULE_ASSUM_STACK_FRAME_TAC frame_sz_tm THEN STACK_FRAME_TAC frame_sz_tm);;

let is_ws_pres_term (wf:term) (ct:term) : bool =
  let vs, body = strip_forall ct in
  length vs = 2 &&
  type_of (hd vs) = `:x86state` &&
  type_of (hd (tl vs)) = `:x86state` &&
  is_imp body &&
  let ant = lhand body in
  is_comb ant && is_comb (rator ant) && rator (rator ant) = wf;;

let Q_WS_READ_PRES_TAC : tactic =
  let mem_tm = `memory` in
  let i64_ty = `:(x86state,int64)component` in
  let contained_disch =
    ((MATCH_MP_TAC CONTAINED_STACK_SUB_64 THEN SAFE_ARITH_TAC) ORELSE
     (MATCH_MP_TAC CONTAINED_STACK_TOP_64 THEN SAFE_ARITH_TAC) ORELSE
     SAFE_CONTAINED_TAC ORELSE CONTAINED_TAC) THEN NO_TAC in
  fun (asl, w as gl) ->
    let s_v, b1 = dest_forall w in
    let s'_v, b2 = dest_forall b1 in
    let wf_app, eq_tm = dest_imp b2 in
    let wf = rator (rator wf_app) in
    let c = rand (rator (lhs eq_tm)) in
    if is_const c && type_of c = i64_ty then
      let ok_th = tryfind (fun (_, th) ->
        let ct = concl th in
        if is_comb ct && is_const (rator ct) && fst (dest_const (rator ct)) = "q_ws_frame_ok" && rand ct = wf
        then th else fail()) asl in
      let reg_th = el 6 (CONJUNCTS (REWRITE_RULE[q_ws_frame_ok] ok_th)) in
      let orth_th = ORTHOGONAL_COMPONENTS_RULE2 mem_tm c in
      ACCEPT_TAC (MP (SPEC c reg_th) orth_th) gl
    else
      let av = freesl (w :: map (concl o snd) asl) in
      let sv1 = variant av s_v in
      let sv2 = variant (sv1 :: av) s'_v in
      let wf_app' = mk_comb (mk_comb (wf, sv1), sv2) in
      (MAP_EVERY X_GEN_TAC [sv1; sv2] THEN DISCH_TAC THEN
       fun (asl', w' as gl') ->
         let h_ws = tryfind (fun (_, th) ->
           if is_ws_pres_term wf (concl th) then th else fail()) asl' in
         let ws_hyp = tryfind (fun (_, th) -> if concl th = wf_app' then th else fail()) asl' in
         let raw_ws_cjs = CONJUNCTS (MP (SPECL [sv1; sv2] h_ws) ws_hyp) in
         let ws_cjs = itlist (fun th acc ->
           if is_imp (concl th) then
             let ant = fst (dest_imp (concl th)) in
             try CONJUNCTS (MP th (q_find_ant asl' ant)) @ acc
             with Failure _ -> th :: acc
           else th :: acc) raw_ws_cjs [] in
         try ACCEPT_TAC (tryfind (fun th -> if concl th = w' then th else fail()) ws_cjs) gl'
         with Failure _ ->
         let mem_eqs = mapfilter (fun th ->
           match concl th with
           | Comb(Comb(Const("=", _),
                       Comb(Comb(Const("read", _),
                                 Comb(Comb(Const(":>", _), m),
                                      Comb(Const("bytes", _), Comb(Comb(Const(",", _), base), len)))), _)), _)
               when m = mem_tm -> (base, len, th)
           | _ -> fail()) ws_cjs in
         let lemma =
           match c with
           | Comb(Comb(Const(":>", _), m), Comb(Const("bytes64", _), _)) when m = mem_tm -> READ_BYTES64_FROM_CONTAINED
           | Comb(Comb(Const(":>", _), m), Comb(Const("bytes32", _), _)) when m = mem_tm -> READ_BYTES32_FROM_CONTAINED
           | Comb(Comb(Const(":>", _), m), Comb(Const("bytes8", _), _)) when m = mem_tm -> READ_BYTES8_FROM_CONTAINED
           | Comb(Comb(Const(":>", _), m), Comb(Const("bytes", _), _)) when m = mem_tm -> READ_BYTES_FROM_CONTAINED
           | Comb(Comb(Const(":>", _), m), Comb(Const("bytelist", _), _)) when m = mem_tm -> READ_BYTELIST_FROM_CONTAINED
           | _ -> failwith "Q_WS_READ_PRES_TAC: unsupported component" in
         let try_one (base, len, eq_th) =
           (MATCH_MP_TAC lemma THEN MAP_EVERY EXISTS_TAC [base; len] THEN
            CONJ_TAC THENL [contained_disch; ACCEPT_TAC eq_th]) THEN NO_TAC in
         FIRST (map try_one mem_eqs) gl') gl;;

let Q_TRAMPOLINE_PRES_TAC : tactic =
  let find_rel_th asl sN =
    tryfind (fun (_, th) ->
      let c = concl th in
      if is_comb c && is_comb (rator c) && rand c = sN &&
         (can (find_term (fun t -> is_const t && mem (fst (dest_const t)) ["MAYCHANGE"; "ASSIGNS"])) c ||
          can (find_term (fun t -> is_var t && type_of t = `:x86state->x86state->bool`)) c)
      then th else fail()) asl in
  let pres_read_tac : tactic =
    fun (asl, w as gl) ->
      let w0_tac =
        if can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes_loaded")) w
        then REWRITE_TAC[bytes_loaded; TCALC_X86_QUERIES_MC_LENGTH]
        else ALL_TAC in
      (w0_tac THEN
       fun (asl', w' as gl') ->
         let l, _ = dest_eq w' in
         let r_c, sN = dest_comb l in
         let mc_th = find_rel_th asl' sN in
         let s0 = rand (rator (concl mc_th)) in
         (TRANS_TAC EQ_TRANS (mk_comb (r_c, s0)) THEN
          CONJ_TAC THENL [
            MP_TAC mc_th THEN
            SPEC_TAC (sN, `s':x86state`) THEN SPEC_TAC (s0, `s:x86state`) THEN
            REPEAT (MATCH_MP_TAC SEQ_PRESERVES_READ THEN CONJ_TAC) THEN
            ((REWRITE_TAC[GSYM MAYCHANGE_SING] THEN
              MATCH_MP_TAC MAYCHANGE_LIST_PRESERVES_READ THEN
              REWRITE_TAC[ALL; SOME_FLAGS] THEN REPEAT CONJ_TAC THEN
              FAST_ORTHOGONAL_COMPONENTS_TAC THEN NO_TAC)
             ORELSE (Q_WS_READ_PRES_TAC THEN NO_TAC));
            ASM_SIMP_TAC[bytes_loaded; TCALC_X86_QUERIES_MC_LENGTH] THEN
            TRY (FIRST_ASSUM (MP_TAC o REWRITE_RULE[bytes_loaded; TCALC_X86_QUERIES_MC_LENGTH] o
              check (fun th -> can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes_loaded")) (concl th))) THEN
              ASM_SIMP_TAC[])
          ]) gl') gl in
  let last_pred_err = ref "" in
  let pres_pred_tac : tactic =
    fun (asl, w as gl) ->
      last_pred_err := "";
      try
      let p_fn, sN = dest_comb w in
      if type_of sN <> `:x86state` then failwith "not state pred" else
      let mc_th = find_rel_th asl sN in
      let r_tm = rator (rator (concl mc_th)) in
      let s0 = rand (rator (concl mc_th)) in
      let sv = `s:x86state` and sv' = `s':x86state` in
      let goal_inv = mk_forall (sv, mk_forall (sv',
        mk_imp (mk_comb (mk_comb (r_tm, sv), sv'),
                mk_imp (mk_comb (p_fn, sv), mk_comb (p_fn, sv'))))) in
      (SUBGOAL_THEN goal_inv
         (fun inv_th -> MATCH_MP_TAC inv_th THEN EXISTS_TAC s0 THEN
                        CONJ_TAC THENL [ACCEPT_TAC mc_th;
                          ASM_REWRITE_TAC[] THEN
                          TRY (FIRST_X_ASSUM (fun h ->
                            let ch = concl h in
                            if is_comb ch && rand ch = s0 && fst (strip_comb ch) = fst (strip_comb p_fn) then
                              MP_TAC h THEN ASM_REWRITE_TAC[] THEN TRY (DISCH_THEN ACCEPT_TAC)
                            else fail()))] THEN NO_TAC) THEN
       REPEAT (MATCH_MP_TAC SEQ_PRESERVES_PRED THEN CONJ_TAC) THEN
       (fun (asl', w' as gl') ->
         let s1v, b1 = dest_forall w' in
         let s2v, b2 = dest_forall b1 in
         let rel_app, _ = dest_imp b2 in
         let rel_op = rator (rator rel_app) in
         let step_tac =
           if is_var rel_op then
             MAP_EVERY X_GEN_TAC [s1v; s2v] THEN DISCH_TAC THEN
             ((FIRST_ASSUM (fun hw ->
                 if is_ws_pres_term rel_op (concl hw) then
                   FIRST_ASSUM (fun hr ->
                     if concl hr = mk_comb (mk_comb (rel_op, s1v), s2v) then
                       let eq_rews = mapfilter (fun (_, a) ->
                         let ca = concl a in
                         if is_eq ca && is_var (lhs ca) && not (mem (lhs ca) (frees (rhs ca))) then a else fail()) asl' in
                       STRIP_ASSUME_TAC (REWRITE_RULE eq_rews (MP (SPECL [s1v; s2v] hw) hr)) THEN ASM_SIMP_TAC[]
                     else fail())
                 else fail()) THEN NO_TAC)
              ORELSE
              (DISCH_THEN (fun h0 ->
                 STRIP_ASSUME_TAC
                   (REWRITE_RULE[IMP_AND_DISTRIB; FORALL_AND_THM]
                     (CONV_RULE (DEPTH_CONV BETA_CONV)
                       (REWRITE_RULE (!q_ro_mem_defs @ [LET_DEF; LET_END_DEF]) h0)))) THEN
               REWRITE_TAC (!q_ro_mem_defs @ [LET_DEF; LET_END_DEF]) THEN
               CONV_TAC (DEPTH_CONV BETA_CONV) THEN
               REWRITE_TAC[IMP_AND_DISTRIB; FORALL_AND_THM] THEN
               REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
               TRY (Q_CONTR_WORD_TAC THEN NO_TAC) THEN
               (fun (asl_w, w_w as gl_w) ->
                 let l, _ = dest_eq w_w in
                 let r_c, _ = dest_comb l in
                 let hr = snd (find (fun (_, h) -> concl h = mk_comb (mk_comb (rel_op, s1v), s2v)) asl_w) in
                 (TRANS_TAC EQ_TRANS (mk_comb (r_c, s1v)) THEN
                  CONJ_TAC THENL [
                    MP_TAC hr THEN SPEC_TAC (s2v, `s':x86state`) THEN SPEC_TAC (s1v, `s:x86state`) THEN
                    Q_WS_READ_PRES_TAC;
                    ASM_SIMP_TAC[]
                  ]) gl_w)))
           else if not (can (find_term (fun t -> is_const t && fst (dest_const t) = "memory")) rel_app) then
             MAP_EVERY X_GEN_TAC [s1v; s2v] THEN REPEAT DISCH_TAC THEN
             SUBGOAL_THEN (mk_eq (mk_comb (`read memory`, s2v), mk_comb (`read memory`, s1v)))
               (fun h -> FIRST_X_ASSUM MP_TAC THEN
                         PURE_REWRITE_TAC (!q_ro_mem_defs @ [LET_DEF; LET_END_DEF; READ_COMPONENT_COMPOSE]) THEN
                         PURE_REWRITE_TAC [h] THEN
                         DISCH_THEN ACCEPT_TAC) THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
           else
             MAP_EVERY X_GEN_TAC [s1v; s2v] THEN DISCH_TAC THEN
             DISCH_THEN (fun h0 ->
               STRIP_ASSUME_TAC
                 (REWRITE_RULE[IMP_AND_DISTRIB; FORALL_AND_THM]
                   (CONV_RULE (DEPTH_CONV BETA_CONV)
                     (REWRITE_RULE (!q_ro_mem_defs @ [LET_DEF; LET_END_DEF]) h0)))) THEN
             REWRITE_TAC (!q_ro_mem_defs @ [LET_DEF; LET_END_DEF]) THEN
             CONV_TAC (DEPTH_CONV BETA_CONV) THEN
             REWRITE_TAC[IMP_AND_DISTRIB; FORALL_AND_THM] THEN
             REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
             TRY (Q_CONTR_WORD_TAC THEN NO_TAC) THEN
             Q_UNLOCK_COND_NONOVERLAP_TAC THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] in
         try (step_tac THEN NO_TAC) gl'
         with Failure msg ->
           last_pred_err := ("inner(" ^ msg ^ ") on: " ^ string_of_term w');
           failwith !last_pred_err)) gl
      with Failure msg ->
        (if !last_pred_err = "" then last_pred_err := ("outer(" ^ msg ^ ")");
         failwith msg) in
  fun gl ->
    (REPEAT CONJ_TAC THEN
     TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
     TRY (pres_read_tac THEN NO_TAC) THEN
     TRY (pres_pred_tac THEN NO_TAC) THEN
     TRY (REPEAT STRIP_TAC THEN pres_read_tac THEN NO_TAC) THEN
     (fun (_, w) -> failwith ("Q_TRAMPOLINE_PRES_TAC failed on: " ^ string_of_term w ^
                              (if !last_pred_err <> "" then "\n  last_pred_err: " ^ !last_pred_err else "")))) gl;;
