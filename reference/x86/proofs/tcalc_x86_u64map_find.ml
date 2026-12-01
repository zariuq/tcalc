(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_u64map_find              *)
(* Target: build/tcalc_x86_core.o, section .text slice [0xe49 .. 0xe49 + 74) *)
(* Exact open-addressed 64-bit hash-table probe matching C11 u64map_find.    *)
(* ========================================================================= *)

let tcalc_x86_u64map_find_mc =
  assert_elf_slice "tcalc_x86_u64map_find_mc" tcalc_x86_core_object 0xe49
[
  0x48; 0x85; 0xd2;                                     (* test   %rdx,%rdx             *)
  0x74; 0x3f;                                           (* je     +0x44 (.Lmf_notfound) *)
  0x48; 0xb8; 0x55; 0x7c; 0x4a; 0x7f; 0xb9; 0x79; 0x37; 0x9e;
                                                        (* movabs $0x9e3779b97f4a7c55,%rax *)
  0x48; 0x01; 0xc8;                                     (* add    %rcx,%rax             *)
  0x48; 0x83; 0xf0; 0x01;                               (* xor    $0x1,%rax             *)
  0x49; 0xb8; 0xcd; 0x8c; 0x55; 0xed; 0xd7; 0xaf; 0x51; 0xff;
                                                        (* movabs $0xff51afd7ed558ccd,%r8 *)
  0x49; 0x0f; 0xaf; 0xc0;                               (* imul   %r8,%rax              *)
  0x48; 0xff; 0xca;                                     (* dec    %rdx                  *)
  0x48; 0x21; 0xd0;                                     (* and    %rdx,%rax             *)
  0x4c; 0x8b; 0x0c; 0xc7;                               (* mov    (%rdi,%rax,8),%r9     *)
  0x49; 0x39; 0xc9;                                     (* cmp    %rcx,%r9              *)
  0x74; 0x0d;                                           (* je     +0x40 (.Lmf_found)    *)
  0x4d; 0x85; 0xc9;                                     (* test   %r9,%r9               *)
  0x74; 0x0c;                                           (* je     +0x44 (.Lmf_notfound) *)
  0x48; 0xff; 0xc0;                                     (* inc    %rax                  *)
  0x48; 0x21; 0xd0;                                     (* and    %rdx,%rax             *)
  0xeb; 0xea;                                           (* jmp    +0x2a (.Lmf_loop)     *)
  0x8b; 0x04; 0x86;                                     (* mov    (%rsi,%rax,4),%eax    *)
  0xc3;                                                 (* ret                          *)
  0xb8; 0xff; 0xff; 0xff; 0xff;                         (* mov    $0xffffffff,%eax      *)
  0xc3                                                  (* ret                          *)
];;

let TCALC_X86_U64MAP_FIND_EXEC = X86_MK_EXEC_RULE tcalc_x86_u64map_find_mc;;

(* Exact 64-bit hash function matching C11 mix(1, key). *)
let tcalc_u64map_hash = new_definition
 `tcalc_u64map_hash (key:int64) : int64 =
    word_mul (word_xor (word_add (word 0x9e3779b97f4a7c55) key) (word 1))
             (word 0xff51afd7ed558ccd)`;;

(* Open-addressed linear probe step j -> (j + 1) & mask. *)
let u64map_probe_at = define
 `u64map_probe_at (mask:int64) (j:int64) 0 = j /\
  u64map_probe_at (mask:int64) (j:int64) (SUC n) =
    u64map_probe_at mask (word_and (word_add j (word 1)) mask) n`;;

let TCALC_X86_U64MAP_FIND_LOOP_CORRECT = prove
 (`!d pc keys vals mask key j keys_fn vals_fn stackpointer returnaddress.
     (!i. i < d
          ==> let slot = u64map_probe_at mask j i in
              ~(keys_fn slot = key) /\ ~(keys_fn slot = word 0)) /\
     (let last = u64map_probe_at mask j d in
      keys_fn last = key \/ keys_fn last = word 0)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_u64map_find_mc /\
                read RIP s = word (pc + 0x2a) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = keys /\
                read RSI s = vals /\
                read RDX s = mask /\
                read RCX s = key /\
                read RAX s = j /\
                (!i. i <= d
                     ==> let slot = u64map_probe_at mask j i in
                         read (memory :> bytes64 (word_add keys (word (8 * val slot)))) s =
                           keys_fn slot /\
                         read (memory :> bytes32 (word_add vals (word (4 * val slot)))) s =
                           vals_fn slot))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                let last = u64map_probe_at mask j d in
                read RAX s =
                  if keys_fn last = key then word_zx (vals_fn last)
                  else word 0xffffffff)
           (MAYCHANGE [RSP; RIP; RAX; R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THENL [
    (* Base case d = 0: slot j is either key (found) or 0 (not found) *)
    REWRITE_TAC[u64map_probe_at; LET_DEF; LET_END_DEF] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC) THEN
    ASM_CASES_TAC `keys_fn (j:int64) = (key:int64)` THENL [
      (* Found: keys_fn j = key *)
      ASM_REWRITE_TAC[] THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (MP_TAC o SPEC `0`) THEN
      REWRITE_TAC[LE_REFL; u64map_probe_at; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
      X86_STEPS_TAC TCALC_X86_U64MAP_FIND_EXEC (1--3) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0] THEN
      X86_STEPS_TAC TCALC_X86_U64MAP_FIND_EXEC (4--5) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
      (* Not equal to key -> must be 0 *)
      SUBGOAL_THEN `keys_fn (j:int64) = (word 0:int64) /\ ~((word 0:int64) = key)`
        STRIP_ASSUME_TAC THENL
      [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (MP_TAC o SPEC `0`) THEN
      REWRITE_TAC[LE_REFL; u64map_probe_at; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
      X86_STEPS_TAC TCALC_X86_U64MAP_FIND_EXEC (1--3) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_TAC TCALC_X86_U64MAP_FIND_EXEC (4--5) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
      X86_STEPS_TAC TCALC_X86_U64MAP_FIND_EXEC (6--7) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
    ];
    (* Inductive step d = SUC d: slot j is neither key nor 0 -> step j' = (j+1) & mask *)
    STRIP_TAC THEN
    ABBREV_TAC `j':int64 = word_and (word_add j (word 1)) mask` THEN
    ENSURES_SEQUENCE_TAC `pc + 0x2a`
     `\s. read RSP s = stackpointer /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RDI s = keys /\
          read RSI s = vals /\
          read RDX s = mask /\
          read RCX s = key /\
          read RAX s = j' /\
          (!i. i <= d
               ==> let slot = u64map_probe_at mask j' i in
                   read (memory :> bytes64 (word_add keys (word (8 * val slot)))) s =
                     keys_fn slot /\
                   read (memory :> bytes32 (word_add vals (word (4 * val slot)))) s =
                     vals_fn slot)` THEN
    CONJ_TAC THENL [
      (* 1 loop iteration: read keys[j], neither key nor 0, advance j -> j' *)
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (MP_TAC o SPEC `0` o check (fun th ->
        is_forall (concl th) && can (find_term ((=) `(<=):num->num->bool`)) (concl th))) THEN
      REWRITE_TAC[LE_0; u64map_probe_at; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
      FIRST_ASSUM (MP_TAC o SPEC `0` o check (fun th ->
        is_forall (concl th) && can (find_term ((=) `(<):num->num->bool`)) (concl th))) THEN
      REWRITE_TAC[LT_0; u64map_probe_at; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
      X86_STEPS_TAC TCALC_X86_U64MAP_FIND_EXEC (1--3) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_TAC TCALC_X86_U64MAP_FIND_EXEC (4--5) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
      X86_STEPS_TAC TCALC_X86_U64MAP_FIND_EXEC (6--8) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC `SUC i`) THEN
      ASM_REWRITE_TAC[LE_SUC; u64map_probe_at; LET_DEF; LET_END_DEF];
      (* Induction hypothesis at d from j' *)
      REWRITE_TAC[u64map_probe_at] THEN
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`pc:num`; `keys:int64`; `vals:int64`; `mask:int64`; `key:int64`;
         `j':int64`; `keys_fn:int64->int64`; `vals_fn:int64->int32`;
         `stackpointer:int64`; `returnaddress:int64`]) THEN
      REWRITE_TAC[SOME_FLAGS] THEN
      ANTS_TAC THENL [
        CONJ_TAC THENL [
          X_GEN_TAC `i:num` THEN DISCH_TAC THEN
          FIRST_X_ASSUM (MP_TAC o SPEC `SUC i`) THEN
          ASM_REWRITE_TAC[LT_SUC; u64map_probe_at; LET_DEF; LET_END_DEF];
          RULE_ASSUM_TAC (REWRITE_RULE[u64map_probe_at; LET_DEF; LET_END_DEF]) THEN
          EXPAND_TAC "j'" THEN ASM_REWRITE_TAC[u64map_probe_at; LET_DEF; LET_END_DEF]
        ];
        ASM_SIMP_TAC[]
      ]
    ]
  ]);;

let TCALC_X86_U64MAP_FIND_CORRECT = prove
 (`!pc keys vals cap key d keys_fn vals_fn stackpointer returnaddress.
     (~(cap = word 0)
      ==> let mask = word_sub cap (word 1) in
          let j0 = word_and (tcalc_u64map_hash key) mask in
          (!i. i < d
               ==> let slot = u64map_probe_at mask j0 i in
                   ~(keys_fn slot = key) /\ ~(keys_fn slot = word 0)) /\
          (let last = u64map_probe_at mask j0 d in
           keys_fn last = key \/ keys_fn last = word 0))
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_u64map_find_mc /\
                read RIP s = word pc /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = keys /\
                read RSI s = vals /\
                read RDX s = cap /\
                read RCX s = key /\
                (~(cap = word 0)
                 ==> let mask = word_sub cap (word 1) in
                     let j0 = word_and (tcalc_u64map_hash key) mask in
                     !i. i <= d
                         ==> let slot = u64map_probe_at mask j0 i in
                             read (memory :> bytes64 (word_add keys (word (8 * val slot)))) s =
                               keys_fn slot /\
                             read (memory :> bytes32 (word_add vals (word (4 * val slot)))) s =
                               vals_fn slot))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s =
                  if cap = word 0 then word 0xffffffff
                  else
                    let mask = word_sub cap (word 1) in
                    let j0 = word_and (tcalc_u64map_hash key) mask in
                    let last = u64map_probe_at mask j0 d in
                    if keys_fn last = key then word_zx (vals_fn last)
                    else word 0xffffffff)
           (MAYCHANGE [RSP; RIP; RAX; RDX; R8; R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ASM_CASES_TAC `cap:int64 = word 0` THENL [
    (* Case cap = 0 -> immediate TR_NIL (0xffffffff) *)
    ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_TAC TCALC_X86_U64MAP_FIND_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
    X86_STEPS_TAC TCALC_X86_U64MAP_FIND_EXEC (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    (* Case cap <> 0 -> compute hash & mask, then invoke loop theorem *)
    ABBREV_TAC `mask:int64 = word_sub cap (word 1)` THEN
    ABBREV_TAC `j0:int64 = word_and (tcalc_u64map_hash key) mask` THEN
    FIRST_X_ASSUM (MP_TAC o C MATCH_MP (ASSUME `~(cap:int64 = word 0)`)) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x2a`
     `\s. read RSP s = stackpointer /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RDI s = keys /\
          read RSI s = vals /\
          read RDX s = mask /\
          read RCX s = key /\
          read RAX s = j0 /\
          (!i. i <= d
               ==> let slot = u64map_probe_at mask j0 i in
                   read (memory :> bytes64 (word_add keys (word (8 * val slot)))) s =
                     keys_fn slot /\
                   read (memory :> bytes32 (word_add vals (word (4 * val slot)))) s =
                     vals_fn slot)` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      X86_STEPS_TAC TCALC_X86_U64MAP_FIND_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
      X86_STEPS_TAC TCALC_X86_U64MAP_FIND_EXEC (3--9) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
      REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      EXPAND_TAC "j0" THEN EXPAND_TAC "mask" THEN
      REWRITE_TAC[tcalc_u64map_hash] THEN CONV_TAC WORD_BLAST;
      MP_TAC (SPECL [`d:num`; `pc:num`; `keys:int64`; `vals:int64`; `mask:int64`;
                     `key:int64`; `j0:int64`; `keys_fn:int64->int64`; `vals_fn:int64->int32`;
                     `stackpointer:int64`; `returnaddress:int64`]
                    TCALC_X86_U64MAP_FIND_LOOP_CORRECT) THEN
      ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; CONJ_ASSOC] THEN
      DISCH_THEN WEAKEN_FRAME_TAC
    ]
  ]);;

let BYTES_LOADED_CORE_U64MAP_FIND =
  prove_core_slice_loaded 0xe49 tcalc_x86_u64map_find_mc;;

Printf.printf "[PROVED] TCALC_X86_U64MAP_FIND_CORRECT (off=0xe49, 74B) + core ELF link\n";;
