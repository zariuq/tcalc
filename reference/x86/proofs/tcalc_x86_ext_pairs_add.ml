(* ========================================================================= *)
(* HOL Light machine-code verification of internal helper .Lext_pairs_add    *)
(* Target: build/tcalc_x86_ext.o, section .text slice [0x0003 .. 0x0087)     *)
(* ========================================================================= *)

let tcalc_x86_ext_pairs_add_mc =
  assert_elf_slice "tcalc_x86_ext_pairs_add_mc" tcalc_x86_core_object 0x0003
[
  0x4c; 0x8b; 0x87; 0x98; 0x00; 0x00; 0x00; (* 03 (+0x00): mov    0x98(%rdi),%r8          *)
  0x4d; 0x85; 0xc0;                         (* 0a (+0x07): test   %r8,%r8                 *)
  0x74; 0x70;                               (* 0d (+0x0a): je     7f (+0x7c)              *)
  0x39; 0xd6;                               (* 0f (+0x0c): cmp    %edx,%esi               *)
  0x76; 0x02;                               (* 11 (+0x0e): jbe    15 (+0x12)              *)
  0x87; 0xf2;                               (* 13 (+0x10): xchg   %esi,%edx               *)
  0x89; 0xf0;                               (* 15 (+0x12): mov    %esi,%eax               *)
  0x48; 0xc1; 0xe0; 0x20;                   (* 17 (+0x14): shl    $0x20,%rax              *)
  0x89; 0xd2;                               (* 1b (+0x18): mov    %edx,%edx               *)
  0x48; 0x09; 0xd0;                         (* 1d (+0x1a): or     %rdx,%rax               *)
  0x49; 0x89; 0xc2;                         (* 20 (+0x1d): mov    %rax,%r10               *)
  0x48; 0x89; 0xc1;                         (* 23 (+0x20): mov    %rax,%rcx               *)
  0x48; 0xc1; 0xe9; 0x1e;                   (* 26 (+0x23): shr    $0x1e,%rcx              *)
  0x48; 0x31; 0xc8;                         (* 2a (+0x27): xor    %rcx,%rax               *)
  0x48; 0xb9; 0xb9; 0xe5; 0xe4; 0x1c; 0x6d; (* 2d (+0x2a): movabs $0xbf58476d1ce4e5b9,%rcx*)
  0x47; 0x58; 0xbf;
  0x48; 0x0f; 0xaf; 0xc1;                   (* 37 (+0x34): imul   %rcx,%rax               *)
  0x4c; 0x21; 0xc0;                         (* 3b (+0x38): and    %r8,%rax                *)
  0x4c; 0x8b; 0x4f; 0x68;                   (* 3e (+0x3b): mov    0x68(%rdi),%r9          *)
  0x44; 0x8b; 0x9f; 0xac; 0x00; 0x00; 0x00; (* 42 (+0x3f): mov    0xac(%rdi),%r11d        *)
  0x31; 0xc9;                               (* 49 (+0x46): xor    %ecx,%ecx               *)
  0x83; 0xf9; 0x20;                         (* 4b (+0x48): cmp    $0x20,%ecx              *)
  0x73; 0x2f;                               (* 4e (+0x4b): jae    7f (+0x7c)              *)
  0x48; 0x89; 0xc2;                         (* 50 (+0x4d): mov    %rax,%rdx               *)
  0x48; 0xc1; 0xe2; 0x04;                   (* 53 (+0x50): shl    $0x4,%rdx               *)
  0x4c; 0x01; 0xca;                         (* 57 (+0x54): add    %r9,%rdx                *)
  0x44; 0x3b; 0x5a; 0x08;                   (* 5a (+0x57): cmp    0x8(%rdx),%r11d         *)
  0x75; 0x0f;                               (* 5e (+0x5b): jne    6f (+0x6c)              *)
  0x4c; 0x3b; 0x12;                         (* 60 (+0x5d): cmp    (%rdx),%r10             *)
  0x74; 0x17;                               (* 63 (+0x60): je     7c (+0x79)              *)
  0x48; 0xff; 0xc0;                         (* 65 (+0x62): inc    %rax                    *)
  0x4c; 0x21; 0xc0;                         (* 68 (+0x65): and    %r8,%rax                *)
  0xff; 0xc1;                               (* 6b (+0x68): inc    %ecx                    *)
  0xeb; 0xdc;                               (* 6d (+0x6a): jmp    4b (+0x48)              *)
  0x4c; 0x89; 0x12;                         (* 6f (+0x6c): mov    %r10,(%rdx)             *)
  0x44; 0x89; 0x5a; 0x08;                   (* 72 (+0x6f): mov    %r11d,0x8(%rdx)         *)
  0xb8; 0x01; 0x00; 0x00; 0x00;             (* 76 (+0x73): mov    $0x1,%eax               *)
  0xc3;                                     (* 7b (+0x78): ret                            *)
  0x31; 0xc0;                               (* 7c (+0x79): xor    %eax,%eax               *)
  0xc3;                                     (* 7e (+0x7b): ret                            *)
  0x48; 0xc7; 0xc0; 0xfb; 0xff; 0xff; 0xff; (* 7f (+0x7c): mov    $-5,%rax                *)
  0xc3                                      (* 86 (+0x83): ret                            *)
];;

let TCALC_X86_EXT_PAIRS_ADD_EXEC = X86_MK_EXEC_RULE tcalc_x86_ext_pairs_add_mc;;
let BYTES_LOADED_EXT_PAIRS_ADD =
  prove_ext_slice_loaded 0x0003 tcalc_x86_ext_pairs_add_mc;;

let EXT_WORD_SHL_4_EQ_16 = prove
 (`!x:int64. word_shl x 4 = word (16 * val x)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SHL; VAL_WORD; DIMINDEX_64] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let ext_pair_canon_key = new_definition
 `ext_pair_canon_key (x:int32) (y:int32) : int64 =
    let a = if val x <= val y then x else y in
    let b = if val x <= val y then y else x in
    word_or (word_shl (word_zx a:int64) 32) (word_zx b:int64)`;;

let ext_pair_hash = new_definition
 `ext_pair_hash (key:int64) : int64 =
    word_mul (word_xor key (word_ushr key 30)) (word 0xbf58476d1ce4e5b9)`;;

let ext_pairs_probe_spec = define
 `(ext_pairs_probe_spec (mask:int64) (pkey_fn:int64->int64) (pgen_fn:int64->int32)
                        (gen:int32) (key:int64) 0 (slot:int64) =
     (word 0xfffffffffffffffb:int64, pkey_fn, pgen_fn)) /\
  (ext_pairs_probe_spec mask pkey_fn pgen_fn gen key (SUC cnt) slot =
     if ~(pgen_fn slot = gen) then
       (word 1:int64,
        (\j. if j = slot then key else pkey_fn j),
        (\j. if j = slot then gen else pgen_fn j))
     else if pkey_fn slot = key then
       (word 0:int64, pkey_fn, pgen_fn)
     else
       ext_pairs_probe_spec mask pkey_fn pgen_fn gen key cnt
                            (word_and (word_add slot (word 1)) mask))`;;

let ext_pairs_add_spec = new_definition
 `ext_pairs_add_spec (mask:int64) (pkey_fn:int64->int64) (pgen_fn:int64->int32)
                     (gen:int32) (x:int32) (y:int32) =
    if mask = word 0 then
      (word 0xfffffffffffffffb:int64, pkey_fn, pgen_fn)
    else
      let key = ext_pair_canon_key x y in
      ext_pairs_probe_spec mask pkey_fn pgen_fn gen key 32 (word_and (ext_pair_hash key) mask)`;;

let TCALC_X86_EXT_PAIRS_ADD_PROBE = prove
 (`!cnt pc pairs mask pkey_fn pgen_fn gen key slot stackpointer returnaddress.
     cnt <= 32 /\
     val slot <= val mask /\
     16 * (val mask + 1) <= 2 EXP 64 /\
     nonoverlapping (word pc, 132) (pairs, 16 * (val mask + 1)) /\
     nonoverlapping (stackpointer, 8) (pairs, 16 * (val mask + 1))
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_ext_pairs_add_mc /\
                read RIP s = word (pc + 0x48) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RAX s = slot /\
                read RCX s = word (32 - cnt) /\
                read R8 s = mask /\
                read R9 s = pairs /\
                read R10 s = key /\
                read R11 s = word_zx gen /\
                ext_pairs_mem pairs mask pkey_fn pgen_fn s)
           (\s. let res = ext_pairs_probe_spec mask pkey_fn pgen_fn gen key cnt slot in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                ext_pairs_mem pairs mask (FST (SND res)) (SND (SND res)) s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (pairs, 16 * (val mask + 1))] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THENL [
    STRIP_TAC THEN
    REWRITE_TAC[ext_pairs_probe_spec; FST; SND; SUB_0] THEN
    ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[VAL_WORD; DIMINDEX_32; ARITH_RULE `32 MOD 2 EXP 32 = 32`; ARITH_RULE `~(32 < 32)`] THEN
    X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `read memory s4 = read memory s0` ASSUME_TAC THENL
    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
     REWRITE_TAC[ext_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
     FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] o
       check (fun th -> can (find_term ((=) `ext_pairs_mem`)) (concl th))) THEN
     ASM_SIMP_TAC[]];
    STRIP_TAC THEN
    REWRITE_TAC[ext_pairs_probe_spec] THEN
    ASM_CASES_TAC `pgen_fn (slot:int64) = (gen:int32)` THENL [
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `pkey_fn (slot:int64) = (key:int64)` THENL [
        ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `ext_pairs_mem`)) (concl th)
          then STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
                 (MP (SPEC `slot:int64` (REWRITE_RULE[ext_pairs_mem] th))
                     (ASSUME `val (slot:int64) <= val (mask:int64)`)))
          else fail()) THEN
        ABBREV_TAC `entry:int64 = word_add pairs (word (16 * val (slot:int64)))` THEN
        X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (1--2) THEN
        SUBGOAL_THEN `~(32 <= val (word (32 - SUC cnt):int32))` ASSUME_TAC THENL
        [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
         SUBGOAL_THEN `(32 - SUC cnt) MOD 2 EXP 32 = 32 - SUC cnt` SUBST1_TAC THENL
         [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `SUC cnt <= 32` THEN ARITH_TAC;
          UNDISCH_TAC `SUC cnt <= 32` THEN ARITH_TAC]; ALL_TAC] THEN
        RESOLVE_RIP_TAC[WORD_ZX_WORD_32; WORD_SUBWORD_WORD_32; CMP32_IMM_CF_EQ;
                        ARITH_RULE `32 < 2 EXP 32`] THEN
        X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (3--5) THEN
        SUBGOAL_THEN `read RDX s5 = entry`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s5` then h else th)) THENL
        [ASM_REWRITE_TAC[EXT_WORD_SHL_4_EQ_16] THEN EXPAND_TAC "entry" THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (6--7) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (8--9) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (10--11) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `read memory s11 = read memory s0` ASSUME_TAC THENL
        [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
         REWRITE_TAC[ext_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
         FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] o
           check (fun th -> can (find_term ((=) `ext_pairs_mem`)) (concl th))) THEN
         ASM_SIMP_TAC[]];
        ASM_REWRITE_TAC[] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x48`
         `\s. read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read RAX s = word_and (word_add slot (word 1)) mask /\
              read RCX s = word (32 - cnt) /\
              read R8 s = mask /\
              read R9 s = pairs /\
              read R10 s = key /\
              read R11 s = word_zx (gen:int32) /\
              ext_pairs_mem pairs mask pkey_fn pgen_fn s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `ext_pairs_mem`)) (concl th)
            then STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
                   (MP (SPEC `slot:int64` (REWRITE_RULE[ext_pairs_mem] th))
                       (ASSUME `val (slot:int64) <= val (mask:int64)`)))
            else fail()) THEN
          ABBREV_TAC `entry:int64 = word_add pairs (word (16 * val (slot:int64)))` THEN
          X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (1--2) THEN
          SUBGOAL_THEN `~(32 <= val (word (32 - SUC cnt):int32))` ASSUME_TAC THENL
          [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
           SUBGOAL_THEN `(32 - SUC cnt) MOD 2 EXP 32 = 32 - SUC cnt` SUBST1_TAC THENL
           [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `SUC cnt <= 32` THEN ARITH_TAC;
            UNDISCH_TAC `SUC cnt <= 32` THEN ARITH_TAC]; ALL_TAC] THEN
          RESOLVE_RIP_TAC[WORD_ZX_WORD_32; WORD_SUBWORD_WORD_32; CMP32_IMM_CF_EQ;
                          ARITH_RULE `32 < 2 EXP 32`] THEN
          X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (3--5) THEN
          SUBGOAL_THEN `read RDX s5 = entry`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s5` then h else th)) THENL
          [ASM_REWRITE_TAC[EXT_WORD_SHL_4_EQ_16] THEN EXPAND_TAC "entry" THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (6--7) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (8--9) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (10--13) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          CONJ_TAC THENL [
            REWRITE_TAC[WORD_ZX_WORD_32; WORD_SUBWORD_WORD_32; GSYM VAL_EQ; VAL_WORD_ZX_GEN;
                        VAL_WORD_ADD; VAL_WORD; DIMINDEX_32; DIMINDEX_64;
                        MOD_MOD_EXP_MIN; ARITH_RULE `MIN 64 32 = 32 /\ MIN 32 64 = 32`] THEN
            SUBGOAL_THEN `(32 - SUC cnt) MOD 2 EXP 32 = 32 - SUC cnt /\
                          1 MOD 2 EXP 32 = 1 /\
                          (32 - cnt) MOD 2 EXP 64 = 32 - cnt`
              (fun th -> REWRITE_TAC[th]) THENL
            [REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `SUC cnt <= 32` THEN ARITH_TAC;
             SUBGOAL_THEN `32 - SUC cnt + 1 = 32 - cnt` SUBST1_TAC THENL
             [UNDISCH_TAC `SUC cnt <= 32` THEN ARITH_TAC;
              MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `SUC cnt <= 32` THEN ARITH_TAC]];
            SUBGOAL_THEN `read memory s13 = read memory s0` ASSUME_TAC THENL
            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
             REWRITE_TAC[ext_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] o
               check (fun th -> can (find_term ((=) `ext_pairs_mem`)) (concl th))) THEN
             ASM_SIMP_TAC[]]
          ];
          FIRST_X_ASSUM (MP_TAC o SPECL
            [`pc:num`; `pairs:int64`; `mask:int64`; `pkey_fn:int64->int64`;
             `pgen_fn:int64->int32`; `gen:int32`; `key:int64`;
             `word_and (word_add (slot:int64) (word 1)) mask`;
             `stackpointer:int64`; `returnaddress:int64`]) THEN
          ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; VAL_WORD_AND_LE] THEN
          ANTS_TAC THENL [UNDISCH_TAC `SUC cnt <= 32` THEN ARITH_TAC;
            REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; CONJ_ASSOC] THEN
            DISCH_THEN (fun th -> ACCEPT_TAC (REWRITE_RULE[CONJ_ASSOC] th))]
        ]
      ];
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (fun th ->
        if can (find_term ((=) `ext_pairs_mem`)) (concl th)
        then STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
               (MP (SPEC `slot:int64` (REWRITE_RULE[ext_pairs_mem] th))
                   (ASSUME `val (slot:int64) <= val (mask:int64)`)))
        else fail()) THEN
      ABBREV_TAC `entry:int64 = word_add pairs (word (16 * val (slot:int64)))` THEN
      SUBGOAL_THEN `16 * val (slot:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
      [UNDISCH_TAC `val (slot:int64) <= val (mask:int64)` THEN ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
        `nonoverlapping (word pc:int64, 132) (entry:int64, 8) /\
         nonoverlapping (word pc:int64, 132) (word_add entry (word 8), 4) /\
         nonoverlapping (stackpointer:int64, 8) (entry:int64, 8) /\
         nonoverlapping (stackpointer:int64, 8) (word_add entry (word 8), 4) /\
         nonoverlapping (entry:int64, 8) (word_add entry (word 8), 4)`
        STRIP_ASSUME_TAC THENL
      [EXPAND_TAC "entry" THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (1--2) THEN
      SUBGOAL_THEN `~(32 <= val (word (32 - SUC cnt):int32))` ASSUME_TAC THENL
      [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
       SUBGOAL_THEN `(32 - SUC cnt) MOD 2 EXP 32 = 32 - SUC cnt` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `SUC cnt <= 32` THEN ARITH_TAC;
        UNDISCH_TAC `SUC cnt <= 32` THEN ARITH_TAC]; ALL_TAC] THEN
      RESOLVE_RIP_TAC[WORD_ZX_WORD_32; WORD_SUBWORD_WORD_32; CMP32_IMM_CF_EQ;
                      ARITH_RULE `32 < 2 EXP 32`] THEN
      X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (3--5) THEN
      SUBGOAL_THEN `read RDX s5 = entry`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s5` then h else th)) THENL
      [ASM_REWRITE_TAC[EXT_WORD_SHL_4_EQ_16] THEN EXPAND_TAC "entry" THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (6--7) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (8--11) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
      CONJ_TAC THENL [
        MATCH_MP_TAC EXT_PAIRS_MEM_UPDATE THEN
        EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
        X_GEN_TAC `j:int64` THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
        SUBGOAL_THEN
          `nonoverlapping (word_add pairs (word (16 * val (j:int64))), 16)
                          (entry:int64, 16)` ASSUME_TAC THENL
        [REWRITE_TAC[GSYM (ASSUME `word_add pairs (word (16 * val (slot:int64))) = (entry:int64)`)] THEN
         MATCH_MP_TAC EXT_NONOVERLAPPING_ARRAY_SLOT THEN
         EXISTS_TAC `val (mask:int64) + 1` THEN
         ASM_REWRITE_TAC[VAL_EQ] THEN
         UNDISCH_TAC `val (j:int64) <= val (mask:int64)` THEN
         UNDISCH_TAC `val (slot:int64) <= val (mask:int64)` THEN ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
          `nonoverlapping (word_add pairs (word (16 * val (j:int64))), 8) (entry:int64, 8) /\
           nonoverlapping (word_add pairs (word (16 * val (j:int64))), 8) (word_add entry (word 8), 4) /\
           nonoverlapping (word_add (word_add pairs (word (16 * val (j:int64)))) (word 8), 4) (entry:int64, 8) /\
           nonoverlapping (word_add (word_add pairs (word (16 * val (j:int64)))) (word 8), 4) (word_add entry (word 8), 4)`
          STRIP_ASSUME_TAC THENL
        [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
        CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
        RULE_ASSUM_TAC (REWRITE_RULE[GSYM (ASSUME `word_add pairs (word (16 * val (slot:int64))) = (entry:int64)`)]) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[WORD_ADD_0; WORD_RULE `!p:int64 k. word_add (word_add p (word k)) (word 8) = word_add p (word (k + 8))`]) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC
      ]
    ]
  ]);;

let TCALC_X86_EXT_PAIRS_ADD_CORRECT = prove
 (`!pc vm pairs mask pkey_fn pgen_fn gen x y stackpointer returnaddress.
     16 * (val mask + 1) <= 2 EXP 64 /\
     nonoverlapping (word pc, 132) (pairs, 16 * (val mask + 1)) /\
     nonoverlapping (stackpointer, 8) (pairs, 16 * (val mask + 1))
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_ext_pairs_add_mc /\
                read RIP s = word pc /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\
                read ESI s = x /\
                read EDX s = y /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                ext_pairs_mem pairs mask pkey_fn pgen_fn s)
           (\s. let res = ext_pairs_add_spec mask pkey_fn pgen_fn gen x y in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                ext_pairs_mem pairs mask (FST (SND res)) (SND (SND res)) s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (pairs, 16 * (val mask + 1))] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; ext_pairs_add_spec] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `mask:int64 = word 0` THENL [
    ASM_REWRITE_TAC[FST; SND] THEN
    ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (1--3) THEN
    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
    X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (4--5) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `read memory s5 = read memory s0` ASSUME_TAC THENL
    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
     REWRITE_TAC[ext_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
     FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] o
       check (fun th -> can (find_term ((=) `ext_pairs_mem`)) (concl th))) THEN
     ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `key:int64 = ext_pair_canon_key x y` THEN
    ENSURES_SEQUENCE_TAC `pc + 0x48`
     `\s. read RSP s = stackpointer /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RAX s = word_and (ext_pair_hash key) mask /\
          read RCX s = word 0 /\
          read R8 s = mask /\
          read R9 s = pairs /\
          read R10 s = key /\
          read R11 s = word_zx (gen:int32) /\
          ext_pairs_mem pairs mask pkey_fn pgen_fn s` THEN
    CONJ_TAC THENL [
      ASM_CASES_TAC `val (x:int32) <= val (y:int32)` THENL [
        GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
        GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
        ENSURES_INIT_TAC "s0" THEN
        EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
        EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
        X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (1--3) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
        X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (4--5) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0;
                        CMP32_CF_EQ; JBE_SIMP] THEN
        X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (6--19) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
        REPEAT CONJ_TAC THEN TRY (
          SUBGOAL_THEN `read memory s19 = read memory s0` ASSUME_TAC THENL
          [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
           REWRITE_TAC[ext_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] o
             check (fun th -> can (find_term ((=) `ext_pairs_mem`)) (concl th))) THEN
           ASM_SIMP_TAC[]] THEN NO_TAC) THEN
        EXPAND_TAC "key" THEN
        REWRITE_TAC[ext_pair_canon_key; ext_pair_hash; LET_DEF; LET_END_DEF] THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
        GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
        GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
        ENSURES_INIT_TAC "s0" THEN
        EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
        EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
        X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (1--3) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
        X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (4--5) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0;
                        CMP32_CF_EQ; JBE_SIMP] THEN
        X86_STEPS_TAC TCALC_X86_EXT_PAIRS_ADD_EXEC (6--20) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
        REPEAT CONJ_TAC THEN TRY (
          SUBGOAL_THEN `read memory s20 = read memory s0` ASSUME_TAC THENL
          [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
           REWRITE_TAC[ext_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] o
             check (fun th -> can (find_term ((=) `ext_pairs_mem`)) (concl th))) THEN
           ASM_SIMP_TAC[]] THEN NO_TAC) THEN
        EXPAND_TAC "key" THEN
        REWRITE_TAC[ext_pair_canon_key; ext_pair_hash; LET_DEF; LET_END_DEF] THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE
      ];
      MP_TAC (SPECL [`32`; `pc:num`; `pairs:int64`; `mask:int64`;
                     `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
                     `gen:int32`; `key:int64`; `word_and (ext_pair_hash key) mask`;
                     `stackpointer:int64`; `returnaddress:int64`]
                    TCALC_X86_EXT_PAIRS_ADD_PROBE) THEN
      ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; VAL_WORD_AND_LE; SUB_REFL; LE_REFL] THEN
      DISCH_THEN WEAKEN_FRAME_TAC
    ]
  ]);;

Printf.printf "[PROVED] TCALC_X86_EXT_PAIRS_ADD_CORRECT (off=0x3, 132B)\n%!";;
