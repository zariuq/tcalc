(* ========================================================================= *)
(* HOL Light machine-code verification of core helpers in                    *)
(* build/tcalc_x86_eq.o (zero relocations, zero trampolines):                *)
(*   - Slice 2: .Leq_deref       [0x0028 .. 0x009b) (115 bytes)              *)
(*   - Slice 3: .Leq_undo        [0x009b .. 0x00dd) (66 bytes)               *)
(*   - Slice 6: .Leq_pairs_begin [0x0187 .. 0x01c5) (62 bytes)               *)
(*   - Slice 7: .Leq_pairs_add   [0x01c5 .. 0x0249) (132 bytes)              *)
(*   - Slice 8: .Leq_bind_first  [0x0249 .. 0x028b) (66 bytes)               *)
(*   - Slice 9: .Leq_bind_node   [0x028b .. 0x030b) (128 bytes)              *)
(* ========================================================================= *)

(* Shared read-only DAG, binding/trail, and pairs-table memory predicates. *)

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

let EQ_WORD_ADD_4_MUL_8 = prove
 (`!(p:int64) (i:num).
     word_add (word_add p (word (8 * i))) (word 4) = word_add p (word (8 * i + 4))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let EQ_WORD_8_MUL_2 = prove
 (`!(p:int64) (k:num).
     word_add (word_add p (word (8 * (2 * k)))) (word 8) =
     word_add (word_add p (word (16 * k))) (word 8) /\
     word_add p (word (8 * 2 * k + 8)) =
     word_add (word_add p (word (16 * k))) (word 8)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD; ARITH_RULE `8 * (2 * k) = 16 * k /\ 8 * 2 * k = 16 * k`] THEN CONV_TAC WORD_RULE);;

let EQ_WORD_SUB_ZX_BYTE_3 = prove
 (`!b:byte. (val (word_sub (word_zx b:int32) (word 3)) = 0) <=> b = word 3`,
  GEN_TAC THEN MP_TAC (SPECL [`b:byte`; `3`] WORD_SUB_ZX_BYTE) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let EQ_WORD_SUB_ZX_BYTE_4 = prove
 (`!b:byte. (val (word_sub (word_zx b:int32) (word 4)) = 0) <=> b = word 4`,
  GEN_TAC THEN MP_TAC (SPECL [`b:byte`; `4`] WORD_SUB_ZX_BYTE) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let EQ_TESTL_BIT31 = prove
 (`!e:int32. (val (word_and e (word 0x80000000)) = 0) <=> ~bit 31 e`,
  GEN_TAC THEN MP_TAC (SPECL [`e:int32`; `31`] TESTL_BIT) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let EQ_BYTES32_OF_BYTES64 = prove
 (`!(p:int64) (v:int64) (s:x86state).
     read (memory :> bytes64 p) s = v
     ==> read (memory :> bytes32 p) s = (word_zx v:int32)`,
  REPEAT STRIP_TAC THEN
  POP_ASSUM (SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  CONV_TAC WORD_BLAST);;

let eq_dag_ro_mem = new_definition
 `eq_dag_ro_mem (vm:int64) (nodes:int64) (argv:int64) (nnodes:int32) (nargv:num)
                (kind_fn:int32->byte) (flags_fn:int32->byte)
                (nargs_fn:int32->int32) (args_fn:int32->int32)
                (val_fn:int32->int64) (argv_fn:int32->int32) (s:x86state) <=>
    read (memory :> bytes64 vm) s = nodes /\
    read (memory :> bytes64 (word_add vm (word 8))) s = argv /\
    read (memory :> bytes32 (word_add vm (word 216))) s = nnodes /\
    (!u:int32. val u < val nnodes
       ==> let p = word_add nodes (word (40 * val u)) in
           read (memory :> bytes8 p) s = kind_fn u /\
           read (memory :> bytes8 (word_add p (word 1))) s = flags_fn u /\
           read (memory :> bytes32 (word_add p (word 4))) s = nargs_fn u /\
           read (memory :> bytes32 (word_add p (word 8))) s = args_fn u /\
           read (memory :> bytes64 (word_add p (word 24))) s = val_fn u /\
           read (memory :> bytes32 (word_add p (word 24))) s = word_zx (val_fn u)) /\
    (!j:int32. val j < nargv
       ==> read (memory :> bytes32 (word_add argv (word (4 * val j)))) s = argv_fn j)`;;

let eq_bind_env_mem = new_definition
 `eq_bind_env_mem (vm:int64) (bind_p:int64) (env_p:int64)
                  (capbind:int32) (capenv:int32)
                  (bind_fn:num->int32) (env_fn:num->int32) (s:x86state) <=>
    read (memory :> bytes64 (word_add vm (word 16))) s = bind_p /\
    read (memory :> bytes64 (word_add vm (word 24))) s = env_p /\
    read (memory :> bytes32 (word_add vm (word 160))) s = capbind /\
    read (memory :> bytes32 (word_add vm (word 164))) s = capenv /\
    (~(bind_p = word 0)
      ==> !i:num. i < val capbind
            ==> read (memory :> bytes32 (word_add bind_p (word (4 * i)))) s = bind_fn i) /\
    (~(env_p = word 0)
      ==> !i:num. i < val capenv
            ==> read (memory :> bytes32 (word_add env_p (word (4 * i)))) s = env_fn i)`;;

let eq_pairs_mem = new_definition
 `eq_pairs_mem (pairs:int64) (mask:int64) (pkey_fn:int64->int64) (pgen_fn:int64->int32)
               (s:x86state) <=>
    !slot:int64. val slot <= val mask
      ==> let p = word_add pairs (word (16 * val slot)) in
          read (memory :> bytes64 p) s = pkey_fn slot /\
          read (memory :> bytes32 (word_add p (word 8))) s = pgen_fn slot`;;
let () = ro_mem_defs := eq_dag_ro_mem :: eq_bind_env_mem :: eq_pairs_mem :: !ro_mem_defs;;

let EQ_PAIRS_MEM_UPDATE = prove
 (`!pairs mask pkey_fn pgen_fn (slot:int64) (key:int64) (gen:int32) s s'.
     val slot <= val mask /\
     eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
     read (memory :> bytes64 (word_add pairs (word (16 * val slot)))) s' = key /\
     read (memory :> bytes32 (word_add (word_add pairs (word (16 * val slot))) (word 8))) s' = gen /\
     (!j:int64. val j <= val mask /\ ~(j = slot)
       ==> let p = word_add pairs (word (16 * val j)) in
           read (memory :> bytes64 p) s' = read (memory :> bytes64 p) s /\
           read (memory :> bytes32 (word_add p (word 8))) s' =
             read (memory :> bytes32 (word_add p (word 8))) s)
     ==> eq_pairs_mem pairs mask
           (\j. if j = slot then key else pkey_fn j)
           (\j. if j = slot then gen else pgen_fn j) s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  X_GEN_TAC `j:int64` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_CASES_TAC `j:int64 = slot` THEN ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Slice 2: .Leq_deref [0x0028 .. 0x009b) (115 bytes)                        *)
(* Cycle-bounded dereference (terminates in <= nnodes steps even on cycles). *)
(* ========================================================================= *)

let tcalc_x86_eq_deref_mc =
  assert_elf_slice "tcalc_x86_eq_deref_mc" tcalc_x86_core_object 0x0028
[
  0x4c; 0x8b; 0x07;                         (* 0x0028 (+0x000): mov    (%rdi),%r8 *)
  0x4c; 0x8b; 0x4f; 0x10;                   (* 0x002b (+0x003): mov    0x10(%rdi),%r9 *)
  0x4c; 0x8b; 0x57; 0x18;                   (* 0x002f (+0x007): mov    0x18(%rdi),%r10 *)
  0x8b; 0x8f; 0xd8; 0x00; 0x00; 0x00;       (* 0x0033 (+0x00b): mov    0xd8(%rdi),%ecx *)
  0x89; 0xf0;                               (* 0x0039 (+0x011): mov    %esi,%eax *)
  0x85; 0xc9;                               (* 0x003b (+0x013): test   %ecx,%ecx *)
  0x74; 0x5b;                               (* 0x003d (+0x015): je     0x9a (+0x072) *)
  0x89; 0xc2;                               (* 0x003f (+0x017): mov    %eax,%edx *)
  0x48; 0x8d; 0x14; 0x92;                   (* 0x0041 (+0x019): lea    (%rdx,%rdx,4),%rdx *)
  0x48; 0xc1; 0xe2; 0x03;                   (* 0x0045 (+0x01d): shl    $0x3,%rdx *)
  0x45; 0x0f; 0xb6; 0x1c; 0x10;             (* 0x0049 (+0x021): movzbl (%r8,%rdx,1),%r11d *)
  0x41; 0x83; 0xfb; 0x03;                   (* 0x004e (+0x026): cmp    $0x3,%r11d *)
  0x74; 0x26;                               (* 0x0052 (+0x02a): je     0x7a (+0x052) *)
  0x41; 0x83; 0xfb; 0x04;                   (* 0x0054 (+0x02c): cmp    $0x4,%r11d *)
  0x75; 0x40;                               (* 0x0058 (+0x030): jne    0x9a (+0x072) *)
  0x41; 0x8b; 0x54; 0x10; 0x18;             (* 0x005a (+0x032): mov    0x18(%r8,%rdx,1),%edx *)
  0x3b; 0x97; 0xa4; 0x00; 0x00; 0x00;       (* 0x005f (+0x037): cmp    0xa4(%rdi),%edx *)
  0x73; 0x33;                               (* 0x0065 (+0x03d): jae    0x9a (+0x072) *)
  0x4d; 0x85; 0xd2;                         (* 0x0067 (+0x03f): test   %r10,%r10 *)
  0x74; 0x2e;                               (* 0x006a (+0x042): je     0x9a (+0x072) *)
  0x41; 0x8b; 0x14; 0x92;                   (* 0x006c (+0x044): mov    (%r10,%rdx,4),%edx *)
  0x85; 0xd2;                               (* 0x0070 (+0x048): test   %edx,%edx *)
  0x74; 0x26;                               (* 0x0072 (+0x04a): je     0x9a (+0x072) *)
  0x89; 0xd0;                               (* 0x0074 (+0x04c): mov    %edx,%eax *)
  0xff; 0xc9;                               (* 0x0076 (+0x04e): dec    %ecx *)
  0xeb; 0xc1;                               (* 0x0078 (+0x050): jmp    0x3b (+0x013) *)
  0x41; 0x8b; 0x54; 0x10; 0x18;             (* 0x007a (+0x052): mov    0x18(%r8,%rdx,1),%edx *)
  0x3b; 0x97; 0xa0; 0x00; 0x00; 0x00;       (* 0x007f (+0x057): cmp    0xa0(%rdi),%edx *)
  0x73; 0x13;                               (* 0x0085 (+0x05d): jae    0x9a (+0x072) *)
  0x4d; 0x85; 0xc9;                         (* 0x0087 (+0x05f): test   %r9,%r9 *)
  0x74; 0x0e;                               (* 0x008a (+0x062): je     0x9a (+0x072) *)
  0x41; 0x8b; 0x14; 0x91;                   (* 0x008c (+0x064): mov    (%r9,%rdx,4),%edx *)
  0x85; 0xd2;                               (* 0x0090 (+0x068): test   %edx,%edx *)
  0x74; 0x06;                               (* 0x0092 (+0x06a): je     0x9a (+0x072) *)
  0x89; 0xd0;                               (* 0x0094 (+0x06c): mov    %edx,%eax *)
  0xff; 0xc9;                               (* 0x0096 (+0x06e): dec    %ecx *)
  0xeb; 0xa1;                               (* 0x0098 (+0x070): jmp    0x3b (+0x013) *)
  0xc3                                      (* 0x009a (+0x072): ret *)
];;

let TCALC_X86_EQ_DEREF_EXEC = X86_MK_EXEC_RULE tcalc_x86_eq_deref_mc;;
let BYTES_LOADED_EQ_DEREF =
  prove_eq_slice_loaded 0x0028 tcalc_x86_eq_deref_mc;;

let eq_deref_step_spec = new_definition
 `eq_deref_step_spec (kind_fn:int32->byte) (val_fn:int32->int64)
                     (bind_p:int64) (env_p:int64)
                     (capbind:int32) (capenv:int32)
                     (bind_fn:num->int32) (env_fn:num->int32) (t:int32) : int32 =
    let idx = word_zx (val_fn t):int32 in
    if kind_fn t = word 3 then
      if val idx < val capbind /\ ~(bind_p = word 0) then bind_fn (val idx) else word 0
    else if kind_fn t = word 4 then
      if val idx < val capenv /\ ~(env_p = word 0) then env_fn (val idx) else word 0
    else word 0`;;

let eq_deref_loop_spec = new_recursive_definition num_RECURSION
 `(eq_deref_loop_spec 0 kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn (cur:int32) : int32 =
     cur) /\
  (eq_deref_loop_spec (SUC rem_n) kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn cur =
     let nxt = eq_deref_step_spec kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn cur in
     if nxt = word 0 then cur
     else eq_deref_loop_spec rem_n kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn nxt)`;;

let eq_deref_spec = new_definition
 `eq_deref_spec (nnodes:int32) kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn (t:int32) : int32 =
    eq_deref_loop_spec (val nnodes) kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn t`;;

let EQ_DEREF_LOOP_IN_BOUNDS = prove
 (`!rem_n nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn cur.
     (!i. i < val capbind /\ ~(bind_fn i = word 0) ==> val (bind_fn i) < val nnodes) /\
     (!i. i < val capenv /\ ~(env_fn i = word 0) ==> val (env_fn i) < val nnodes) /\
     val cur < val nnodes
     ==> val (eq_deref_loop_spec rem_n kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn cur) < val nnodes`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_deref_loop_spec; LET_DEF; LET_END_DEF] THENL [
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN COND_CASES_TAC THENL [
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM (MP_TAC) THEN REWRITE_TAC[eq_deref_step_spec; LET_DEF; LET_END_DEF] THEN
      REPEAT COND_CASES_TAC THEN ASM_MESON_TAC[]
    ]
  ]);;

let EQ_DEREF_IN_BOUNDS = prove
 (`!nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn t.
     (!i. i < val capbind /\ ~(bind_fn i = word 0) ==> val (bind_fn i) < val nnodes) /\
     (!i. i < val capenv /\ ~(env_fn i = word 0) ==> val (env_fn i) < val nnodes) /\
     val t < val nnodes
     ==> val (eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn t) < val nnodes`,
  REWRITE_TAC[eq_deref_spec; EQ_DEREF_LOOP_IN_BOUNDS]);;

let EQ_NODE_ADDR_SIB = prove
 (`!(nodes:int64) (u:int32).
     word_add nodes (word (1 * val (word_shl (word_add (word_zx u:int64) (word (4 * val (word_zx u:int64)))) 3))) =
     word_add nodes (word (40 * val u)) /\
     word_add (word_add nodes (word (1 * val (word_shl (word_add (word_zx u:int64) (word (4 * val (word_zx u:int64)))) 3)))) (word 24) =
     word_add (word_add nodes (word (40 * val u))) (word 24)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MULT_CLAUSES; WORD_40_MUL; WORD_VAL]);;

let TCALC_X86_EQ_DEREF_LOOP = prove
 (`!(rem_n:num) (pc:num) (vm:int64) (nodes:int64) (argv:int64) (bind_p:int64) (env_p:int64)
   (nnodes:int32) (nargv:num) (capbind:int32) (capenv:int32)
   (kind_fn:int32->byte) (flags_fn:int32->byte) (nargs_fn:int32->int32)
   (args_fn:int32->int32) (val_fn:int32->int64) (argv_fn:int32->int32)
   (bind_fn:num->int32) (env_fn:num->int32) (cur:int32)
   (stackpointer:int64) (returnaddress:int64).
     rem_n <= val nnodes /\ val cur < val nnodes /\
     (!i. i < val capbind /\ ~(bind_fn i = word 0) ==> val (bind_fn i) < val nnodes) /\
     (!i. i < val capenv /\ ~(env_fn i = word 0) ==> val (env_fn i) < val nnodes)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0028)) tcalc_x86_eq_deref_mc /\
                read RIP s = word (pc + 0x003b) /\
                read RDI s = vm /\ read R8 s = nodes /\
                read R9 s = bind_p /\ read R10 s = env_p /\
                read RAX s = word_zx cur /\
                read RCX s = word rem_n /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = word_zx (eq_deref_loop_spec rem_n kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn cur))
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_deref_loop_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THENL [
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_dr = pc + 0x0028` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_dr + 0x013)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dr" THEN REWRITE_TAC[ARITH_RULE `(pc + 40) + 19 = pc + 59`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC [3] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    SUBGOAL_THEN `~(word (SUC rem_n):int32 = word 0) /\
                  (word_zx (word_sub (word (SUC rem_n):int32) (word 1)):int64) = word rem_n`
      STRIP_ASSUME_TAC THENL
    [MP_TAC (ISPEC `nnodes:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
     CONJ_TAC THENL [
       REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD; DIMINDEX_32] THEN
       SUBGOAL_THEN `SUC rem_n MOD 2 EXP 32 = SUC rem_n` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ARITH_TAC];
       REWRITE_TAC[ADD1; WORD_ADD] THEN
       SUBGOAL_THEN `word_sub (word_add (word rem_n:int32) (word 1)) (word 1) = (word rem_n:int32)` SUBST1_TAC THENL
       [CONV_TAC WORD_RULE;
        REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_32_64; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
        SUBGOAL_THEN `rem_n MOD 2 EXP 32 = rem_n /\ rem_n MOD 2 EXP 64 = rem_n` (fun th -> REWRITE_TAC[th]) THEN
        CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]
     ]; ALL_TAC] THEN
    ABBREV_TAC `idx:int32 = word_zx (val_fn (cur:int32):int64)` THEN
    ABBREV_TAC `nxt:int32 = eq_deref_step_spec kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn cur` THEN
    let UNPACK_DEREF_S0 =
      FIRST_ASSUM (fun th ->
        if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
          let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
          STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `(word_zx ((val_fn:int32->int64) cur):int32) = idx`]
            (MP (SPEC `cur:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (cur:int32) < val (nnodes:int32)`)))
        else fail()) THEN
      FIRST_ASSUM (fun th ->
        if can (find_term ((=) `eq_bind_env_mem`)) (concl th) then
          STRIP_ASSUME_TAC (REWRITE_RULE[eq_bind_env_mem] th)
        else fail()) in
    ASM_CASES_TAC `kind_fn (cur:int32) = (word 3:byte)` THENL [
      (* KIND_VAR *)
      ASM_CASES_TAC `val (idx:int32) < val (capbind:int32) /\ ~(bind_p:int64 = word 0)` THENL [
        POP_ASSUM STRIP_ASSUME_TAC THEN
        SUBGOAL_THEN `bind_fn (val (idx:int32)) = (nxt:int32)` ASSUME_TAC THENL
        [EXPAND_TAC "nxt" THEN REWRITE_TAC[eq_deref_step_spec; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_CASES_TAC `nxt:int32 = word 0` THENL [
          ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN UNPACK_DEREF_S0 THEN
          SUBGOAL_THEN `read (memory :> bytes32 (word_add bind_p (word (4 * val (idx:int32))))) s0 = word 0` ASSUME_TAC THENL
          [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
          ABBREV_TAC `pc_dr = pc + 0x0028` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_dr + 0x013)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dr" THEN REWRITE_TAC[ARITH_RULE `(pc + 40) + 19 = pc + 59`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (3--8) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE_ADDR_SIB; EQ_WORD_SUB_ZX_BYTE_3] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (9--11) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE_ADDR_SIB; CMP32_CF_EQ; GSYM NOT_LT;
                          ASSUME `(word_zx ((val_fn:int32->int64) cur):int32) = idx`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (12--13) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (14--16) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; WORD_AND_IDEM32; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC [17] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
          (* Hop to nxt via bind_p *)
          ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `val (nxt:int32) < val (nnodes:int32) /\ ~(bind_fn (val (idx:int32)) = word 0)` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x003b`
           `\s. bytes_loaded s (word (pc + 0x0028)) tcalc_x86_eq_deref_mc /\
                read RDI s = vm /\ read R8 s = nodes /\
                read R9 s = bind_p /\ read R10 s = env_p /\
                read RAX s = word_zx nxt /\ read RCX s = word rem_n /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN UNPACK_DEREF_S0 THEN
            SUBGOAL_THEN `read (memory :> bytes32 (word_add bind_p (word (4 * val (idx:int32))))) s0 = nxt` ASSUME_TAC THENL
            [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
            ABBREV_TAC `pc_dr = pc + 0x0028` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_dr + 0x013)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dr" THEN REWRITE_TAC[ARITH_RULE `(pc + 40) + 19 = pc + 59`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (3--8) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE_ADDR_SIB; EQ_WORD_SUB_ZX_BYTE_3] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (9--11) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE_ADDR_SIB; CMP32_CF_EQ; GSYM NOT_LT;
                            ASSUME `(word_zx ((val_fn:int32->int64) cur):int32) = idx`] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (12--13) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (14--16) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; WORD_AND_IDEM32; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (17--19) THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32] THEN
            SUBGOAL_THEN `read memory s19 = read memory s0`
              (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_bind_env_mem; READ_COMPONENT_COMPOSE] THEN
                         PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_bind_env_mem]) THENL
            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_dr" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC);
            FIRST_X_ASSUM (MP_TAC o SPECL
              [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
               `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
               `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
               `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
               `bind_fn:num->int32`; `env_fn:num->int32`; `nxt:int32`;
               `stackpointer:int64`; `returnaddress:int64`]) THEN
            ASM_REWRITE_TAC[SOME_FLAGS] THEN
            ANTS_TAC THENL [SAFE_ARITH_TAC; REWRITE_TAC[SOME_FLAGS] THEN IH_ENSURES_TAC]
          ]
        ];
        (* KIND_VAR out of bounds or bind_p = 0 -> nxt = 0 -> ret *)
        SUBGOAL_THEN `nxt:int32 = word 0` ASSUME_TAC THENL
        [EXPAND_TAC "nxt" THEN REWRITE_TAC[eq_deref_step_spec; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN UNPACK_DEREF_S0 THEN
        ABBREV_TAC `pc_dr = pc + 0x0028` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_dr + 0x013)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dr" THEN REWRITE_TAC[ARITH_RULE `(pc + 40) + 19 = pc + 59`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (3--8) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE_ADDR_SIB; EQ_WORD_SUB_ZX_BYTE_3] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (9--11) THEN
        ASM_CASES_TAC `val (idx:int32) < val (capbind:int32)` THENL [
          SUBGOAL_THEN `bind_p:int64 = word 0` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE_ADDR_SIB; CMP32_CF_EQ; GSYM NOT_LT;
                          ASSUME `(word_zx ((val_fn:int32->int64) cur):int32) = idx`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (12--13) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC [14] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE_ADDR_SIB; CMP32_CF_EQ; GSYM NOT_LT;
                          ASSUME `(word_zx ((val_fn:int32->int64) cur):int32) = idx`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC [12] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
        ]
      ];
      ASM_CASES_TAC `kind_fn (cur:int32) = (word 4:byte)` THENL [
        (* KIND_LOCAL *)
        ASM_CASES_TAC `val (idx:int32) < val (capenv:int32) /\ ~(env_p:int64 = word 0)` THENL [
          POP_ASSUM STRIP_ASSUME_TAC THEN
          SUBGOAL_THEN `env_fn (val (idx:int32)) = (nxt:int32)` ASSUME_TAC THENL
          [EXPAND_TAC "nxt" THEN REWRITE_TAC[eq_deref_step_spec; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          ASM_CASES_TAC `nxt:int32 = word 0` THENL [
            ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN UNPACK_DEREF_S0 THEN
            SUBGOAL_THEN `read (memory :> bytes32 (word_add env_p (word (4 * val (idx:int32))))) s0 = word 0` ASSUME_TAC THENL
            [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
            ABBREV_TAC `pc_dr = pc + 0x0028` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_dr + 0x013)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dr" THEN REWRITE_TAC[ARITH_RULE `(pc + 40) + 19 = pc + 59`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (3--8) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE_ADDR_SIB; EQ_WORD_SUB_ZX_BYTE_3] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (9--10) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_WORD_SUB_ZX_BYTE_4] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (11--13) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE_ADDR_SIB; CMP32_CF_EQ; GSYM NOT_LT;
                            ASSUME `(word_zx ((val_fn:int32->int64) cur):int32) = idx`] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (14--15) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (16--18) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; WORD_AND_IDEM32; VAL_WORD_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC [19] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
            (* Hop to nxt via env_p *)
            ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `val (nxt:int32) < val (nnodes:int32) /\ ~(env_fn (val (idx:int32)) = word 0)` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x003b`
             `\s. bytes_loaded s (word (pc + 0x0028)) tcalc_x86_eq_deref_mc /\
                  read RDI s = vm /\ read R8 s = nodes /\
                  read R9 s = bind_p /\ read R10 s = env_p /\
                  read RAX s = word_zx nxt /\ read RCX s = word rem_n /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                  eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN UNPACK_DEREF_S0 THEN
              SUBGOAL_THEN `read (memory :> bytes32 (word_add env_p (word (4 * val (idx:int32))))) s0 = nxt` ASSUME_TAC THENL
              [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
              ABBREV_TAC `pc_dr = pc + 0x0028` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_dr + 0x013)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dr" THEN REWRITE_TAC[ARITH_RULE `(pc + 40) + 19 = pc + 59`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (3--8) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE_ADDR_SIB; EQ_WORD_SUB_ZX_BYTE_3] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (9--10) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_WORD_SUB_ZX_BYTE_4] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (11--13) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE_ADDR_SIB; CMP32_CF_EQ; GSYM NOT_LT;
                              ASSUME `(word_zx ((val_fn:int32->int64) cur):int32) = idx`] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (14--15) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (16--18) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; WORD_AND_IDEM32; VAL_EQ_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (19--21) THEN
              ENSURES_FINAL_STATE_TAC THEN
              ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32] THEN
              SUBGOAL_THEN `read memory s21 = read memory s0`
                (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_bind_env_mem; READ_COMPONENT_COMPOSE] THEN
                           PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_bind_env_mem]) THENL
              [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
              REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_dr" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC);
              FIRST_X_ASSUM (MP_TAC o SPECL
                [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                 `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                 `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                 `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                 `bind_fn:num->int32`; `env_fn:num->int32`; `nxt:int32`;
                 `stackpointer:int64`; `returnaddress:int64`]) THEN
              ASM_REWRITE_TAC[SOME_FLAGS] THEN
              ANTS_TAC THENL [SAFE_ARITH_TAC; REWRITE_TAC[SOME_FLAGS] THEN IH_ENSURES_TAC]
            ]
          ];
          (* KIND_LOCAL out of bounds or env_p = 0 -> nxt = 0 -> ret *)
          SUBGOAL_THEN `nxt:int32 = word 0` ASSUME_TAC THENL
          [EXPAND_TAC "nxt" THEN REWRITE_TAC[eq_deref_step_spec; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN UNPACK_DEREF_S0 THEN
          ABBREV_TAC `pc_dr = pc + 0x0028` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_dr + 0x013)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dr" THEN REWRITE_TAC[ARITH_RULE `(pc + 40) + 19 = pc + 59`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (3--8) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE_ADDR_SIB; EQ_WORD_SUB_ZX_BYTE_3] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (9--10) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_WORD_SUB_ZX_BYTE_4] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (11--13) THEN
          ASM_CASES_TAC `val (idx:int32) < val (capenv:int32)` THENL [
            SUBGOAL_THEN `env_p:int64 = word 0` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE_ADDR_SIB; CMP32_CF_EQ; GSYM NOT_LT;
                            ASSUME `(word_zx ((val_fn:int32->int64) cur):int32) = idx`] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (14--15) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC [16] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE_ADDR_SIB; CMP32_CF_EQ; GSYM NOT_LT;
                            ASSUME `(word_zx ((val_fn:int32->int64) cur):int32) = idx`] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC [14] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
          ]
        ];
        (* Non-variable, non-local: immediate ret *)
        SUBGOAL_THEN `nxt:int32 = word 0` ASSUME_TAC THENL
        [EXPAND_TAC "nxt" THEN REWRITE_TAC[eq_deref_step_spec; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN UNPACK_DEREF_S0 THEN
        ABBREV_TAC `pc_dr = pc + 0x0028` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_dr + 0x013)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dr" THEN REWRITE_TAC[ARITH_RULE `(pc + 40) + 19 = pc + 59`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (3--8) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE_ADDR_SIB; EQ_WORD_SUB_ZX_BYTE_3] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (9--10) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_WORD_SUB_ZX_BYTE_4] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC [11] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
      ]
    ]
  ]);;

let TCALC_X86_EQ_DEREF_CORRECT = prove
 (`!(pc:num) (vm:int64) (nodes:int64) (argv:int64) (bind_p:int64) (env_p:int64)
   (nnodes:int32) (nargv:num) (capbind:int32) (capenv:int32)
   (kind_fn:int32->byte) (flags_fn:int32->byte) (nargs_fn:int32->int32)
   (args_fn:int32->int32) (val_fn:int32->int64) (argv_fn:int32->int32)
   (bind_fn:num->int32) (env_fn:num->int32) (t:int32)
   (stackpointer:int64) (returnaddress:int64).
     val t < val nnodes /\
     (!i. i < val capbind /\ ~(bind_fn i = word 0) ==> val (bind_fn i) < val nnodes) /\
     (!i. i < val capenv /\ ~(env_fn i = word 0) ==> val (env_fn i) < val nnodes)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0028)) tcalc_x86_eq_deref_mc /\
                read RIP s = word (pc + 0x0028) /\
                read RDI s = vm /\ read ESI s = t /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = word_zx (eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn t))
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; R8; R9; R10; R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eq_deref_spec; SOME_FLAGS] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x003b`
   `\s. bytes_loaded s (word (pc + 0x0028)) tcalc_x86_eq_deref_mc /\
        read RDI s = vm /\ read R8 s = nodes /\
        read R9 s = bind_p /\ read R10 s = env_p /\
        read RAX s = word_zx t /\ read RCX s = word (val nnodes) /\
        read RSP s = stackpointer /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
        eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s` THEN
  CONJ_TAC THENL [
    GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
    ENSURES_INIT_TAC "s0" THEN
    EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
    FIRST_ASSUM (fun th ->
      if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
        STRIP_ASSUME_TAC (REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th)
      else fail()) THEN
    FIRST_ASSUM (fun th ->
      if can (find_term ((=) `eq_bind_env_mem`)) (concl th) then
        STRIP_ASSUME_TAC (REWRITE_RULE[eq_bind_env_mem] th)
      else fail()) THEN
    ABBREV_TAC `pc_dr = pc + 0x0028` THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_DEREF_EXEC (1--5) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[WORD_ZX_32_64_EQ_WORD; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
    SUBGOAL_THEN `read memory s5 = read memory s0`
      (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_bind_env_mem; READ_COMPONENT_COMPOSE] THEN
                 PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_bind_env_mem]) THENL
    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_dr" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC);
    MP_TAC (SPECL [`val (nnodes:int32)`; `pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`;
                   `bind_p:int64`; `env_p:int64`; `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                   `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                   `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                   `bind_fn:num->int32`; `env_fn:num->int32`; `t:int32`;
                   `stackpointer:int64`; `returnaddress:int64`] TCALC_X86_EQ_DEREF_LOOP) THEN
    ASM_REWRITE_TAC[LE_REFL; SOME_FLAGS] THEN
    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
    ]
  ]);;

(* ========================================================================= *)
(* Slice 3: .Leq_undo [0x009b .. 0x00dd) (66 bytes)                          *)
(* Value-trail rollback restoring bind[]/env[] and vm->ntrail = mark.        *)
(* ========================================================================= *)

let tcalc_x86_eq_undo_mc =
  assert_elf_slice "tcalc_x86_eq_undo_mc" tcalc_x86_core_object 0x009b
[
  0x48; 0x8b; 0x47; 0x70;                   (* 0x009b (+0x000): mov    0x70(%rdi),%rax *)
  0x48; 0x39; 0xf0;                         (* 0x009f (+0x004): cmp    %rsi,%rax *)
  0x76; 0x38;                               (* 0x00a2 (+0x007): jbe    0xdc (+0x041) *)
  0x48; 0x8b; 0x4f; 0x20;                   (* 0x00a4 (+0x009): mov    0x20(%rdi),%rcx *)
  0x4c; 0x8b; 0x47; 0x10;                   (* 0x00a8 (+0x00d): mov    0x10(%rdi),%r8 *)
  0x4c; 0x8b; 0x4f; 0x18;                   (* 0x00ac (+0x011): mov    0x18(%rdi),%r9 *)
  0x48; 0xff; 0xc8;                         (* 0x00b0 (+0x015): dec    %rax *)
  0x8b; 0x14; 0xc1;                         (* 0x00b3 (+0x018): mov    (%rcx,%rax,8),%edx *)
  0x44; 0x8b; 0x54; 0xc1; 0x04;             (* 0x00b6 (+0x01b): mov    0x4(%rcx,%rax,8),%r10d *)
  0xf7; 0xc2; 0x00; 0x00; 0x00; 0x80;       (* 0x00bb (+0x020): test   $0x80000000,%edx *)
  0x75; 0x06;                               (* 0x00c1 (+0x026): jne    0xc9 (+0x02e) *)
  0x45; 0x89; 0x14; 0x90;                   (* 0x00c3 (+0x028): mov    %r10d,(%r8,%rdx,4) *)
  0xeb; 0x0a;                               (* 0x00c7 (+0x02c): jmp    0xd3 (+0x038) *)
  0x81; 0xe2; 0xff; 0xff; 0xff; 0x7f;       (* 0x00c9 (+0x02e): and    $0x7fffffff,%edx *)
  0x45; 0x89; 0x14; 0x91;                   (* 0x00cf (+0x034): mov    %r10d,(%r9,%rdx,4) *)
  0x48; 0x39; 0xf0;                         (* 0x00d3 (+0x038): cmp    %rsi,%rax *)
  0x77; 0xd8;                               (* 0x00d6 (+0x03b): ja     0xb0 (+0x015) *)
  0x48; 0x89; 0x77; 0x70;                   (* 0x00d8 (+0x03d): mov    %rsi,0x70(%rdi) *)
  0xc3                                      (* 0x00dc (+0x041): ret *)
];;

let TCALC_X86_EQ_UNDO_EXEC = X86_MK_EXEC_RULE tcalc_x86_eq_undo_mc;;
let BYTES_LOADED_EQ_UNDO =
  prove_eq_slice_loaded 0x009b tcalc_x86_eq_undo_mc;;

let eq_undo_bind_rec = new_recursive_definition num_RECURSION
 `(eq_undo_bind_rec (trail_slot:num->int32) (trail_old:num->int32) (mark:num) 0 (bind_fn:num->int32) v =
     bind_fn v) /\
  (eq_undo_bind_rec trail_slot trail_old mark (SUC k) bind_fn v =
     let e = trail_slot (mark + k) in
     let bind_fn' =
       if ~bit 31 e then (\u. if u = val e then trail_old (mark + k) else bind_fn u)
       else bind_fn in
     eq_undo_bind_rec trail_slot trail_old mark k bind_fn' v)`;;

let eq_undo_env_rec = new_recursive_definition num_RECURSION
 `(eq_undo_env_rec (trail_slot:num->int32) (trail_old:num->int32) (mark:num) 0 (env_fn:num->int32) v =
     env_fn v) /\
  (eq_undo_env_rec trail_slot trail_old mark (SUC k) env_fn v =
     let e = trail_slot (mark + k) in
     let env_fn' =
       if bit 31 e then
         (\u. if u = val (word_and e (word 0x7fffffff)) then trail_old (mark + k) else env_fn u)
       else env_fn in
     eq_undo_env_rec trail_slot trail_old mark k env_fn' v)`;;

let eq_undo_bind_spec = new_definition
 `eq_undo_bind_spec trail_slot trail_old mark ntrail bind_fn v =
    eq_undo_bind_rec trail_slot trail_old mark (ntrail - mark) bind_fn v`;;

let eq_undo_env_spec = new_definition
 `eq_undo_env_spec trail_slot trail_old mark ntrail env_fn v =
    eq_undo_env_rec trail_slot trail_old mark (ntrail - mark) env_fn v`;;

let EQ_UNDO_BIND_EMPTY = prove
 (`!ts to mark ntrail bind_fn v.
     ntrail <= mark ==> eq_undo_bind_spec ts to mark ntrail bind_fn v = bind_fn v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eq_undo_bind_spec] THEN
  SUBGOAL_THEN `ntrail - mark = 0` SUBST1_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[eq_undo_bind_rec]]);;

let EQ_UNDO_ENV_EMPTY = prove
 (`!ts to mark ntrail env_fn v.
     ntrail <= mark ==> eq_undo_env_spec ts to mark ntrail env_fn v = env_fn v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eq_undo_env_spec] THEN
  SUBGOAL_THEN `ntrail - mark = 0` SUBST1_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[eq_undo_env_rec]]);;

let EQ_UNDO_BIND_REC_EXT = prove
 (`!k ts1 to1 ts2 to2 mark b1 b2 v.
     (!i. mark <= i /\ i < mark + k ==> ts1 i = ts2 i /\ to1 i = to2 i) /\ b1 v = b2 v
     ==> eq_undo_bind_rec ts1 to1 mark k b1 v = eq_undo_bind_rec ts2 to2 mark k b2 v`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_undo_bind_rec; LET_DEF; LET_END_DEF] THENL
  [STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ts1 (mark + k) = (ts2:num->int32) (mark + k) /\
                to1 (mark + k) = (to2:num->int32) (mark + k)` STRIP_ASSUME_TAC THENL
  [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
  [X_GEN_TAC `i:num` THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
   BOOL_CASES_TAC `bit 31 ((ts2:num->int32) (mark + k))` THEN
   REWRITE_TAC[COND_RATOR] THEN BETA_TAC THEN TRY COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

let EQ_UNDO_ENV_REC_EXT = prove
 (`!k ts1 to1 ts2 to2 mark e1 e2 v.
     (!i. mark <= i /\ i < mark + k ==> ts1 i = ts2 i /\ to1 i = to2 i) /\ e1 v = e2 v
     ==> eq_undo_env_rec ts1 to1 mark k e1 v = eq_undo_env_rec ts2 to2 mark k e2 v`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_undo_env_rec; LET_DEF; LET_END_DEF] THENL
  [STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ts1 (mark + k) = (ts2:num->int32) (mark + k) /\
                to1 (mark + k) = (to2:num->int32) (mark + k)` STRIP_ASSUME_TAC THENL
  [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
  [X_GEN_TAC `i:num` THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
   BOOL_CASES_TAC `bit 31 ((ts2:num->int32) (mark + k))` THEN
   REWRITE_TAC[COND_RATOR] THEN BETA_TAC THEN TRY COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

let EQ_UNDO_CANCEL_FRAME = prove
 (`!ts to mark k bind_fn env_fn (idx:num) new_v.
     idx < 2 EXP 31
     ==> let ts' = (\i. if i = mark + k then (word idx:int32) else ts i) in
         let to' = (\i. if i = mark + k then bind_fn idx else to i) in
         let b'  = (\u. if u = idx then new_v else bind_fn u) in
         (!v. eq_undo_bind_spec ts' to' mark (mark + SUC k) b' v =
              eq_undo_bind_spec ts to mark (mark + k) bind_fn v) /\
         (!v. eq_undo_env_spec ts' to' mark (mark + SUC k) env_fn v =
              eq_undo_env_spec ts to mark (mark + k) env_fn v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; eq_undo_bind_spec; eq_undo_env_spec; ADD_SUB2;
                                    eq_undo_bind_rec; eq_undo_env_rec] THEN
  SUBGOAL_THEN `~bit 31 (word idx:int32) /\ val (word idx:int32) = idx` STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [REWRITE_TAC[BIT_VAL; VAL_WORD; DIMINDEX_32] THEN
    SUBGOAL_THEN `idx MOD 2 EXP 32 = idx` SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `idx DIV 2 EXP 31 = 0` SUBST1_TAC THENL [MATCH_MP_TAC DIV_LT THEN ASM_ARITH_TAC; REWRITE_TAC[ODD]];
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]; ALL_TAC] THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `v:num` THENL [
    MATCH_MP_TAC EQ_UNDO_BIND_REC_EXT THEN CONJ_TAC THENL
    [X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
     SUBGOAL_THEN `~(i = mark + k)` (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC;
     REWRITE_TAC[COND_RATOR] THEN BETA_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC EQ_UNDO_ENV_REC_EXT THEN CONJ_TAC THENL
    [X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
     SUBGOAL_THEN `~(i = mark + k)` (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC;
     REFL_TAC]
  ]);;

let EQ_UNDO_CANCEL_LOCAL = prove
 (`!ts to mark k bind_fn env_fn (idx:num) new_v.
     idx < 2 EXP 31
     ==> let loc_w = word_or (word idx:int32) (word 0x80000000) in
         let ts' = (\i. if i = mark + k then loc_w else ts i) in
         let to' = (\i. if i = mark + k then env_fn idx else to i) in
         let e'  = (\u. if u = idx then new_v else env_fn u) in
         (!v. eq_undo_bind_spec ts' to' mark (mark + SUC k) bind_fn v =
              eq_undo_bind_spec ts to mark (mark + k) bind_fn v) /\
         (!v. eq_undo_env_spec ts' to' mark (mark + SUC k) e' v =
              eq_undo_env_spec ts to mark (mark + k) env_fn v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; eq_undo_bind_spec; eq_undo_env_spec; ADD_SUB2;
                                    eq_undo_bind_rec; eq_undo_env_rec] THEN
  SUBGOAL_THEN `bit 31 (word_or (word idx:int32) (word 0x80000000)) /\
                val (word_and (word_or (word idx:int32) (word 0x80000000)) (word 0x7fffffff)) = idx`
    STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [BITBLAST_TAC;
    SUBGOAL_THEN `~bit 31 (word idx:int32)` ASSUME_TAC THENL
    [REWRITE_TAC[BIT_VAL; VAL_WORD; DIMINDEX_32] THEN
     SUBGOAL_THEN `idx MOD 2 EXP 32 = idx` SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
     SUBGOAL_THEN `idx DIV 2 EXP 31 = 0` SUBST1_TAC THENL [MATCH_MP_TAC DIV_LT THEN ASM_ARITH_TAC; REWRITE_TAC[ODD]]; ALL_TAC] THEN
    SUBGOAL_THEN `word_and (word_or (word idx:int32) (word 0x80000000)) (word 0x7fffffff) = word idx` SUBST1_TAC THENL
    [UNDISCH_TAC `~bit 31 (word idx:int32)` THEN SPEC_TAC (`word idx:int32`, `w:int32`) THEN BITBLAST_TAC;
     REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]]; ALL_TAC] THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `v:num` THENL [
    MATCH_MP_TAC EQ_UNDO_BIND_REC_EXT THEN CONJ_TAC THENL
    [X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
     SUBGOAL_THEN `~(i = mark + k)` (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC;
     REFL_TAC];
    MATCH_MP_TAC EQ_UNDO_ENV_REC_EXT THEN CONJ_TAC THENL
    [X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
     SUBGOAL_THEN `~(i = mark + k)` (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC;
     REWRITE_TAC[COND_RATOR] THEN BETA_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]]
  ]);;

let TCALC_X86_EQ_UNDO_LOOP = prove
 (`!k pc vm trail_p bind_p env_p mark bind_cap env_cap
     trail_slot trail_old bind_fn env_fn stackpointer returnaddress.
     mark + SUC k < 2 EXP 64 /\
     8 * (mark + SUC k) <= 2 EXP 64 /\
     4 * bind_cap <= 2 EXP 64 /\
     4 * env_cap <= 2 EXP 64 /\
     (!i. mark <= i /\ i < mark + SUC k
          ==> (~bit 31 (trail_slot i) ==> val (trail_slot i) < bind_cap) /\
              (bit 31 (trail_slot i) ==> val (word_and (trail_slot i) (word 0x7fffffff)) < env_cap)) /\
     nonoverlapping (word (pc + 0x009b), 66) (word_add vm (word 112), 8) /\
     nonoverlapping (word (pc + 0x009b), 66) (bind_p, 4 * bind_cap) /\
     nonoverlapping (word (pc + 0x009b), 66) (env_p, 4 * env_cap) /\
     nonoverlapping (stackpointer, 8) (word_add vm (word 112), 8) /\
     nonoverlapping (stackpointer, 8) (bind_p, 4 * bind_cap) /\
     nonoverlapping (stackpointer, 8) (env_p, 4 * env_cap) /\
     nonoverlapping (trail_p, 8 * (mark + SUC k)) (word_add vm (word 112), 8) /\
     nonoverlapping (trail_p, 8 * (mark + SUC k)) (bind_p, 4 * bind_cap) /\
     nonoverlapping (trail_p, 8 * (mark + SUC k)) (env_p, 4 * env_cap) /\
     nonoverlapping (word_add vm (word 112), 8) (bind_p, 4 * bind_cap) /\
     nonoverlapping (word_add vm (word 112), 8) (env_p, 4 * env_cap) /\
     nonoverlapping (bind_p, 4 * bind_cap) (env_p, 4 * env_cap)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x009b)) tcalc_x86_eq_undo_mc /\
                read RIP s = word (pc + 0x00b0) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read RSI s = word mark /\
                read RAX s = word (mark + SUC k) /\
                read RCX s = trail_p /\ read R8 s = bind_p /\ read R9 s = env_p /\
                (!i. mark <= i /\ i < mark + SUC k
                     ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                         read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
                (!v. v < bind_cap ==> read (memory :> bytes32 (word_add bind_p (word (4 * v)))) s = bind_fn v) /\
                (!v. v < env_cap  ==> read (memory :> bytes32 (word_add env_p (word (4 * v)))) s = env_fn v))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read (memory :> bytes64 (word_add vm (word 112))) s = word mark /\
                (!v. v < bind_cap
                     ==> read (memory :> bytes32 (word_add bind_p (word (4 * v)))) s =
                           eq_undo_bind_spec trail_slot trail_old mark (mark + SUC k) bind_fn v) /\
                (!v. v < env_cap
                     ==> read (memory :> bytes32 (word_add env_p (word (4 * v)))) s =
                           eq_undo_env_spec trail_slot trail_old mark (mark + SUC k) env_fn v))
           (MAYCHANGE [RSP; RIP; RAX; RDX; R10] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes64 (word_add vm (word 112))] ,,
            MAYCHANGE [memory :> bytes (bind_p, 4 * bind_cap);
                       memory :> bytes (env_p, 4 * env_cap)] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THENL [
    (* Base case k = 0: single iteration, then rax = mark -> ja not taken -> store ntrail, ret *)
    REWRITE_TAC[eq_undo_bind_spec; eq_undo_env_spec; ADD_SUB2; eq_undo_bind_rec; eq_undo_env_rec;
                ADD_CLAUSES; LET_DEF; LET_END_DEF] THEN
    SUBGOAL_THEN `val (word mark:int64) = mark /\
                  word_sub (word (SUC mark):int64) (word 1) = word mark` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      REWRITE_TAC[ADD1; WORD_ADD] THEN CONV_TAC WORD_RULE]; ALL_TAC] THEN
    SUBGOAL_THEN `(~bit 31 ((trail_slot:num->int32) mark) ==> val (trail_slot mark) < bind_cap) /\
                  (bit 31 (trail_slot mark) ==> val (word_and (trail_slot mark) (word 0x7fffffff)) < env_cap)`
      STRIP_ASSUME_TAC THENL
    [FIRST_ASSUM (MP_TAC o SPEC `mark:num` o check (fun th ->
       is_forall (concl th) && can (find_term (fun t -> is_const t && fst (dest_const t) = "bit")) (concl th))) THEN
     ANTS_TAC THENL [ARITH_TAC; REWRITE_TAC[]]; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (MP_TAC o SPEC `mark:num` o check (fun th ->
      is_forall (concl th) && can (find_term ((=) `trail_p:int64`)) (concl th))) THEN
    ANTS_TAC THENL [ARITH_TAC; STRIP_TAC] THEN
    ABBREV_TAC `pc_un = pc + 0x009b` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_un + 0x015)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_un" THEN REWRITE_TAC[ARITH_RULE `(pc + 155) + 21 = pc + 176`]; ALL_TAC] THEN
    SUBGOAL_THEN `word_add (word_add (trail_p:int64) (word (8 * mark))) (word 4) = word_add trail_p (word (8 * mark + 4))`
      ASSUME_TAC THENL [REWRITE_TAC[EQ_WORD_ADD_4_MUL_8]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNDO_EXEC (1--5) THEN
    ASM_CASES_TAC `bit 31 ((trail_slot:num->int32) mark)` THENL [
      (* Local slot *)
      ASM_REWRITE_TAC[] THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_TESTL_BIT31] THEN
      ABBREV_TAC `li = val (word_and ((trail_slot:num->int32) mark) (word 0x7fffffff))` THEN
      SUBGOAL_THEN `li < env_cap /\ val (word_zx (word_and ((trail_slot:num->int32) mark) (word 0x7fffffff)):int64) = li /\ val (word_zx (word_and ((trail_slot:num->int32) mark) (word 0x7fffffff)):int64) < env_cap` STRIP_ASSUME_TAC THENL
      [REPEAT CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[VAL_WORD_ZX_32_64]; ASM_REWRITE_TAC[VAL_WORD_ZX_32_64] THEN ASM_MESON_TAC[]]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_UNDO_EXEC (6--9) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP; LT_REFL] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_UNDO_EXEC (10--11) THEN
      ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; WORD_4_MUL_ZX32; ASSUME `val (word_and ((trail_slot:num->int32) mark) (word 0x7fffffff)) = li`]) THEN
      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64] THEN
      REPEAT CONJ_TAC THEN
      TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC) THEN
      TRY (X_GEN_TAC `v:num` THEN DISCH_TAC THEN
           SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * v)):int64, 4) (word_add vm (word 112), 8) /\
                         nonoverlapping (word_add bind_p (word (4 * v)):int64, 4) (word_add env_p (word (4 * li)), 4)`
             STRIP_ASSUME_TAC THENL [CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      X_GEN_TAC `v:num` THEN DISCH_TAC THEN BETA_TAC THEN
      ASM_CASES_TAC `v:num = li` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * v)):int64, 4) (word_add vm (word 112), 8) /\
                    nonoverlapping (word_add env_p (word (4 * v)):int64, 4) (word_add env_p (word (4 * li)), 4)`
        STRIP_ASSUME_TAC THENL
      [CONJ_TAC THENL [NONOVERLAPPING_TAC; MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `env_cap:num` THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
      PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
      (* Frame bind slot *)
      ASM_REWRITE_TAC[] THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_TESTL_BIT31] THEN
      ABBREV_TAC `bi = val ((trail_slot:num->int32) mark)` THEN
      SUBGOAL_THEN `bi < bind_cap /\ val (word_zx ((trail_slot:num->int32) mark):int64) = bi /\ val (word_zx ((trail_slot:num->int32) mark):int64) < bind_cap` STRIP_ASSUME_TAC THENL
      [REPEAT CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[VAL_WORD_ZX_32_64]; ASM_REWRITE_TAC[VAL_WORD_ZX_32_64] THEN ASM_MESON_TAC[]]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_UNDO_EXEC (6--9) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP; LT_REFL] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_UNDO_EXEC (10--11) THEN
      ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; WORD_4_MUL_ZX32; ASSUME `val ((trail_slot:num->int32) mark) = bi`]) THEN
      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64] THEN
      REPEAT CONJ_TAC THEN
      TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC) THEN
      TRY (X_GEN_TAC `v:num` THEN DISCH_TAC THEN
           SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * v)):int64, 4) (word_add vm (word 112), 8) /\
                         nonoverlapping (word_add env_p (word (4 * v)):int64, 4) (word_add bind_p (word (4 * bi)), 4)`
             STRIP_ASSUME_TAC THENL [CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      X_GEN_TAC `v:num` THEN DISCH_TAC THEN BETA_TAC THEN
      ASM_CASES_TAC `v:num = bi` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * v)):int64, 4) (word_add vm (word 112), 8) /\
                    nonoverlapping (word_add bind_p (word (4 * v)):int64, 4) (word_add bind_p (word (4 * bi)), 4)`
        STRIP_ASSUME_TAC THENL
      [CONJ_TAC THENL [NONOVERLAPPING_TAC; MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `bind_cap:num` THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
      PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
    ];
    (* Inductive step SUC k: unwind slot mark + SUC k, jump back to pc + 0x00b0 -> IH *)
    ABBREV_TAC `e:int32 = trail_slot (mark + SUC k)` THEN
    ABBREV_TAC `ov:int32 = trail_old (mark + SUC k)` THEN
    ABBREV_TAC `bind_fn':num->int32 = if ~bit 31 (e:int32) then (\u. if u = val e then ov else bind_fn u) else bind_fn` THEN
    ABBREV_TAC `env_fn':num->int32 = if bit 31 (e:int32) then (\u. if u = val (word_and e (word 0x7fffffff)) then ov else env_fn u) else env_fn` THEN
    SUBGOAL_THEN `val (word mark:int64) = mark /\
                  val (word (mark + SUC k):int64) = mark + SUC k /\
                  word_sub (word (mark + SUC (SUC k)):int64) (word 1) = word (mark + SUC k)` STRIP_ASSUME_TAC THENL
    [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      REWRITE_TAC[ADD_CLAUSES; ADD1; WORD_ADD] THEN CONV_TAC WORD_RULE]; ALL_TAC] THEN
    SUBGOAL_THEN `(~bit 31 (e:int32) ==> val e < bind_cap) /\
                  (bit 31 e ==> val (word_and e (word 0x7fffffff)) < env_cap)` STRIP_ASSUME_TAC THENL
    [EXPAND_TAC "e" THEN FIRST_ASSUM (MP_TAC o SPEC `mark + SUC k` o check (fun th ->
       is_forall (concl th) && can (find_term (fun t -> is_const t && fst (dest_const t) = "bit")) (concl th))) THEN
     ANTS_TAC THENL [ARITH_TAC; REWRITE_TAC[]]; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x00b0`
     `\s. bytes_loaded s (word (pc + 0x009b)) tcalc_x86_eq_undo_mc /\
          read RSP s = stackpointer /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RDI s = vm /\ read RSI s = word mark /\
          read RAX s = word (mark + SUC k) /\
          read RCX s = trail_p /\ read R8 s = bind_p /\ read R9 s = env_p /\
          (!i. mark <= i /\ i < mark + SUC k
               ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                   read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
          (!v. v < bind_cap ==> read (memory :> bytes32 (word_add bind_p (word (4 * v)))) s = bind_fn' v) /\
          (!v. v < env_cap  ==> read (memory :> bytes32 (word_add env_p (word (4 * v)))) s = env_fn' v)` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (MP_TAC o SPEC `mark + SUC k` o check (fun th ->
        is_forall (concl th) && can (find_term ((=) `trail_p:int64`)) (concl th))) THEN
      ANTS_TAC THENL [ARITH_TAC; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
      ABBREV_TAC `pc_un = pc + 0x009b` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_un + 0x015)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_un" THEN REWRITE_TAC[ARITH_RULE `(pc + 155) + 21 = pc + 176`]; ALL_TAC] THEN
      SUBGOAL_THEN `word_add (word_add (trail_p:int64) (word (8 * (mark + SUC k)))) (word 4) =
                    word_add trail_p (word (8 * (mark + SUC k) + 4))` ASSUME_TAC THENL
      [REWRITE_TAC[EQ_WORD_ADD_4_MUL_8]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_UNDO_EXEC (1--5) THEN
      ASM_CASES_TAC `bit 31 (e:int32)` THENL [
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_TESTL_BIT31] THEN
        ABBREV_TAC `li = val (word_and (e:int32) (word 0x7fffffff))` THEN
        SUBGOAL_THEN `li < env_cap /\ val (word_zx (word_and (e:int32) (word 0x7fffffff)):int64) = li /\ val (word_zx (word_and (e:int32) (word 0x7fffffff)):int64) < env_cap` STRIP_ASSUME_TAC THENL
        [REPEAT CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[VAL_WORD_ZX_32_64]; ASM_REWRITE_TAC[VAL_WORD_ZX_32_64] THEN ASM_MESON_TAC[]]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_UNDO_EXEC (6--9) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP; ARITH_RULE `mark < mark + SUC k`] THEN
        ENSURES_FINAL_STATE_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; WORD_4_MUL_ZX32; ASSUME `val (word_and (e:int32) (word 0x7fffffff)) = li`]) THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64] THEN
        REPEAT CONJ_TAC THEN
        TRY (EXPAND_TAC "pc_un" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (REWRITE_TAC[bytes_loaded; LENGTH; tcalc_x86_eq_undo_mc] THEN CONV_TAC NUM_REDUCE_CONV THEN
             SUBGOAL_THEN `nonoverlapping (word (pc + 155):int64, 66) (word_add env_p (word (4 * li)), 4)` ASSUME_TAC THENL
             [NONOVERLAPPING_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o check (fun th -> can (find_term ((=) `tcalc_x86_eq_undo_mc`)) (concl th))) THEN
             REWRITE_TAC[bytes_loaded; LENGTH; tcalc_x86_eq_undo_mc] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[] THEN NO_TAC) THEN
        TRY (SUBGOAL_THEN `nonoverlapping (stackpointer:int64, 8) (word_add env_p (word (4 * li)), 4)` ASSUME_TAC THENL
             [NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]] THEN NO_TAC) THEN
        TRY (X_GEN_TAC `i:num` THEN STRIP_TAC THEN
             FIRST_ASSUM (MP_TAC o SPEC `i:num` o check (fun th ->
               is_forall (concl th) && can (find_term ((=) `trail_p:int64`)) (concl th) &&
               can (find_term (fun t -> is_var t && fst (dest_var t) = "s9")) (concl th))) THEN
             ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]] THEN NO_TAC) THEN
        TRY (X_GEN_TAC `v:num` THEN DISCH_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM o check (fun th -> is_eq (concl th) && is_var (rhs (concl th)) && fst (dest_var (rhs (concl th))) = "bind_fn'")) THEN ASM_REWRITE_TAC[] THEN
             ((ASM_SIMP_TAC[] THEN NO_TAC) ORELSE
              (SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * v)):int64, 4) (word_add env_p (word (4 * li)), 4)`
                 ASSUME_TAC THENL [NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]] THEN NO_TAC))) THEN
        TRY (X_GEN_TAC `v:num` THEN DISCH_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM o check (fun th -> is_eq (concl th) && is_var (rhs (concl th)) && fst (dest_var (rhs (concl th))) = "env_fn'")) THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
             ASM_CASES_TAC `v:num = li` THENL [
               ASM_REWRITE_TAC[] THEN NO_TAC;
               ASM_REWRITE_TAC[] THEN
               SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * v)):int64, 4) (word_add env_p (word (4 * li)), 4)`
                 ASSUME_TAC THENL
               [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `env_cap:num` THEN SAFE_ARITH_TAC;
                PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]] THEN NO_TAC
             ]) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC;
        (* Frame bind slot *)
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_TESTL_BIT31] THEN
        ABBREV_TAC `bi = val (e:int32)` THEN
        SUBGOAL_THEN `bi < bind_cap /\ val (word_zx (e:int32):int64) = bi /\ val (word_zx (e:int32):int64) < bind_cap` STRIP_ASSUME_TAC THENL
        [REPEAT CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[VAL_WORD_ZX_32_64]; ASM_REWRITE_TAC[VAL_WORD_ZX_32_64] THEN ASM_MESON_TAC[]]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_UNDO_EXEC (6--9) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP; ARITH_RULE `mark < mark + SUC k`] THEN
        ENSURES_FINAL_STATE_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; WORD_4_MUL_ZX32; ASSUME `val (e:int32) = bi`]) THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64] THEN
        REPEAT CONJ_TAC THEN
        TRY (EXPAND_TAC "pc_un" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (REWRITE_TAC[bytes_loaded; LENGTH; tcalc_x86_eq_undo_mc] THEN CONV_TAC NUM_REDUCE_CONV THEN
             SUBGOAL_THEN `nonoverlapping (word (pc + 155):int64, 66) (word_add bind_p (word (4 * bi)), 4)` ASSUME_TAC THENL
             [NONOVERLAPPING_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o check (fun th -> can (find_term ((=) `tcalc_x86_eq_undo_mc`)) (concl th))) THEN
             REWRITE_TAC[bytes_loaded; LENGTH; tcalc_x86_eq_undo_mc] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[] THEN NO_TAC) THEN
        TRY (SUBGOAL_THEN `nonoverlapping (stackpointer:int64, 8) (word_add bind_p (word (4 * bi)), 4)` ASSUME_TAC THENL
             [NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]] THEN NO_TAC) THEN
        TRY (X_GEN_TAC `i:num` THEN STRIP_TAC THEN
             FIRST_ASSUM (MP_TAC o SPEC `i:num` o check (fun th ->
               is_forall (concl th) && can (find_term ((=) `trail_p:int64`)) (concl th) &&
               can (find_term (fun t -> is_var t && fst (dest_var t) = "s9")) (concl th))) THEN
             ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]] THEN NO_TAC) THEN
        TRY (X_GEN_TAC `v:num` THEN DISCH_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM o check (fun th -> is_eq (concl th) && is_var (rhs (concl th)) && fst (dest_var (rhs (concl th))) = "bind_fn'")) THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
             ASM_CASES_TAC `v:num = bi` THENL [
               ASM_REWRITE_TAC[] THEN NO_TAC;
               ASM_REWRITE_TAC[] THEN
               SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * v)):int64, 4) (word_add bind_p (word (4 * bi)), 4)`
                 ASSUME_TAC THENL
               [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `bind_cap:num` THEN SAFE_ARITH_TAC;
                PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]] THEN NO_TAC
             ]) THEN
        TRY (X_GEN_TAC `v:num` THEN DISCH_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM o check (fun th -> is_eq (concl th) && is_var (rhs (concl th)) && fst (dest_var (rhs (concl th))) = "env_fn'")) THEN ASM_REWRITE_TAC[] THEN
             ((ASM_SIMP_TAC[] THEN NO_TAC) ORELSE
              (SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * v)):int64, 4) (word_add bind_p (word (4 * bi)), 4)`
                 ASSUME_TAC THENL [NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]] THEN NO_TAC))) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC
      ];
      (* IH *)
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`pc:num`; `vm:int64`; `trail_p:int64`; `bind_p:int64`; `env_p:int64`;
         `mark:num`; `bind_cap:num`; `env_cap:num`;
         `trail_slot:num->int32`; `trail_old:num->int32`; `bind_fn':num->int32`; `env_fn':num->int32`;
         `stackpointer:int64`; `returnaddress:int64`]) THEN
      ANTS_TAC THENL [
        ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
        TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
        TRY (X_GEN_TAC `i:num` THEN STRIP_TAC THEN
             FIRST_ASSUM (MP_TAC o SPEC `i:num` o check (fun th ->
               is_forall (concl th) && can (find_term (fun t -> is_const t && fst (dest_const t) = "bit")) (concl th))) THEN
             ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]] THEN NO_TAC) THEN
        NONOVERLAPPING_TAC;
        REWRITE_TAC[eq_undo_bind_spec; eq_undo_env_spec; ADD_SUB2; eq_undo_bind_rec; eq_undo_env_rec; LET_DEF; LET_END_DEF] THEN
        MAP_EVERY (fun nm -> FIRST_X_ASSUM (SUBST1_TAC o SYM o check (fun th -> is_eq (concl th) && is_var (rhs (concl th)) && fst (dest_var (rhs (concl th))) = nm))) ["bind_fn'"; "env_fn'"; "e"; "ov"] THEN
        REWRITE_TAC[SOME_FLAGS] THEN IH_ENSURES_TAC
      ]
    ]
  ]);;

let TCALC_X86_EQ_UNDO_CORRECT = prove
 (`!pc vm trail_p bind_p env_p mark ntrail bind_cap env_cap
     trail_slot trail_old bind_fn env_fn stackpointer returnaddress.
     mark < 2 EXP 64 /\ ntrail < 2 EXP 64 /\
     8 * ntrail <= 2 EXP 64 /\ 4 * bind_cap <= 2 EXP 64 /\ 4 * env_cap <= 2 EXP 64 /\
     (!i. mark <= i /\ i < ntrail
          ==> (~bit 31 (trail_slot i) ==> val (trail_slot i) < bind_cap) /\
              (bit 31 (trail_slot i) ==> val (word_and (trail_slot i) (word 0x7fffffff)) < env_cap)) /\
     nonoverlapping (word (pc + 0x009b), 66) (word_add vm (word 112), 8) /\
     nonoverlapping (word (pc + 0x009b), 66) (bind_p, 4 * bind_cap) /\
     nonoverlapping (word (pc + 0x009b), 66) (env_p, 4 * env_cap) /\
     nonoverlapping (stackpointer, 8) (word_add vm (word 112), 8) /\
     nonoverlapping (stackpointer, 8) (bind_p, 4 * bind_cap) /\
     nonoverlapping (stackpointer, 8) (env_p, 4 * env_cap) /\
     nonoverlapping (trail_p, 8 * ntrail) (word_add vm (word 112), 8) /\
     nonoverlapping (trail_p, 8 * ntrail) (bind_p, 4 * bind_cap) /\
     nonoverlapping (trail_p, 8 * ntrail) (env_p, 4 * env_cap) /\
     nonoverlapping (word_add vm (word 112), 8) (bind_p, 4 * bind_cap) /\
     nonoverlapping (word_add vm (word 112), 8) (env_p, 4 * env_cap) /\
     nonoverlapping (bind_p, 4 * bind_cap) (env_p, 4 * env_cap)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x009b)) tcalc_x86_eq_undo_mc /\
                read RIP s = word (pc + 0x009b) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read RSI s = word mark /\
                read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
                read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
                read (memory :> bytes64 (word_add vm (word 16))) s = bind_p /\
                read (memory :> bytes64 (word_add vm (word 24))) s = env_p /\
                (!i. mark <= i /\ i < ntrail
                     ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                         read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
                (!v. v < bind_cap ==> read (memory :> bytes32 (word_add bind_p (word (4 * v)))) s = bind_fn v) /\
                (!v. v < env_cap  ==> read (memory :> bytes32 (word_add env_p (word (4 * v)))) s = env_fn v))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read (memory :> bytes64 (word_add vm (word 112))) s = word (MIN ntrail mark) /\
                (!v. v < bind_cap
                     ==> read (memory :> bytes32 (word_add bind_p (word (4 * v)))) s =
                           eq_undo_bind_spec trail_slot trail_old mark ntrail bind_fn v) /\
                (!v. v < env_cap
                     ==> read (memory :> bytes32 (word_add env_p (word (4 * v)))) s =
                           eq_undo_env_spec trail_slot trail_old mark ntrail env_fn v))
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; R8; R9; R10] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes64 (word_add vm (word 112))] ,,
            MAYCHANGE [memory :> bytes (bind_p, 4 * bind_cap);
                       memory :> bytes (env_p, 4 * env_cap)] ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val (word mark:int64) = mark /\ val (word ntrail:int64) = ntrail` STRIP_ASSUME_TAC THENL
  [CONJ_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `ntrail <= mark` THENL [
    SUBGOAL_THEN `MIN ntrail mark = ntrail` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[EQ_UNDO_BIND_EMPTY; EQ_UNDO_ENV_EMPTY] THEN
    ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_un = pc + 0x009b` THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNDO_EXEC (1--3) THEN
    RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JBE_SIMP] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNDO_EXEC [4] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `read memory s4 = read memory s0`
      (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]) THENL
    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_SIMP_TAC[] THEN SAFE_MONOTONE_MAYCHANGE_TAC];
    SUBGOAL_THEN `?k. ntrail = mark + SUC k` (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THENL
    [EXISTS_TAC `ntrail - mark - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `MIN (mark + SUC k) mark = mark` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[SOME_FLAGS] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x00b0`
     `\s. bytes_loaded s (word (pc + 0x009b)) tcalc_x86_eq_undo_mc /\
          read RSP s = stackpointer /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RDI s = vm /\ read RSI s = word mark /\
          read RAX s = word (mark + SUC k) /\
          read RCX s = trail_p /\ read R8 s = bind_p /\ read R9 s = env_p /\
          (!i. mark <= i /\ i < mark + SUC k
               ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                   read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
          (!v. v < bind_cap ==> read (memory :> bytes32 (word_add bind_p (word (4 * v)))) s = bind_fn v) /\
          (!v. v < env_cap  ==> read (memory :> bytes32 (word_add env_p (word (4 * v)))) s = env_fn v)` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      ABBREV_TAC `pc_un = pc + 0x009b` THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_UNDO_EXEC (1--3) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JBE_SIMP] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_UNDO_EXEC (4--6) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `read memory s6 = read memory s0`
        (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded]) THENL
      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
      REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_un" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC;
      MP_TAC (SPECL [`k:num`; `pc:num`; `vm:int64`; `trail_p:int64`; `bind_p:int64`; `env_p:int64`;
                     `mark:num`; `bind_cap:num`; `env_cap:num`;
                     `trail_slot:num->int32`; `trail_old:num->int32`; `bind_fn:num->int32`; `env_fn:num->int32`;
                     `stackpointer:int64`; `returnaddress:int64`] TCALC_X86_EQ_UNDO_LOOP) THEN
      ASM_REWRITE_TAC[SOME_FLAGS] THEN
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
      ]
    ]
  ]);;

(* ========================================================================= *)
(* Slice 6: .Leq_pairs_begin [0x0187 .. 0x01c5) (62 bytes)                   *)
(* ========================================================================= *)

let tcalc_x86_eq_pairs_begin_mc =
  assert_elf_slice "tcalc_x86_eq_pairs_begin_mc" tcalc_x86_core_object 0x0187
[
  0x8b; 0x87; 0xac; 0x00; 0x00; 0x00;       (* 0x0187 (+0x000): mov    0xac(%rdi),%eax *)
  0xff; 0xc0;                               (* 0x018d (+0x006): inc    %eax *)
  0x75; 0x2d;                               (* 0x018f (+0x008): jne    0x1be (+0x037) *)
  0x48; 0x8b; 0x57; 0x68;                   (* 0x0191 (+0x00a): mov    0x68(%rdi),%rdx *)
  0x48; 0x8b; 0x8f; 0x98; 0x00; 0x00; 0x00; (* 0x0195 (+0x00e): mov    0x98(%rdi),%rcx *)
  0x48; 0x85; 0xc9;                         (* 0x019c (+0x015): test   %rcx,%rcx *)
  0x74; 0x18;                               (* 0x019f (+0x018): je     0x1b9 (+0x032) *)
  0x48; 0xff; 0xc1;                         (* 0x01a1 (+0x01a): inc    %rcx *)
  0x45; 0x31; 0xc0;                         (* 0x01a4 (+0x01d): xor    %r8d,%r8d *)
  0x42; 0xc7; 0x44; 0xc2; 0x08; 0x00; 0x00; 0x00; 0x00; (* 0x01a7 (+0x020): movl $0x0,0x8(%rdx,%r8,8) *)
  0x49; 0x83; 0xc0; 0x02;                   (* 0x01b0 (+0x029): add    $0x2,%r8 *)
  0x48; 0xff; 0xc9;                         (* 0x01b4 (+0x02d): dec    %rcx *)
  0x75; 0xee;                               (* 0x01b7 (+0x030): jne    0x1a7 (+0x020) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;             (* 0x01b9 (+0x032): mov    $0x1,%eax *)
  0x89; 0x87; 0xac; 0x00; 0x00; 0x00;       (* 0x01be (+0x037): mov    %eax,0xac(%rdi) *)
  0xc3                                      (* 0x01c4 (+0x03d): ret *)
];;

let TCALC_X86_EQ_PAIRS_BEGIN_EXEC = X86_MK_EXEC_RULE tcalc_x86_eq_pairs_begin_mc;;
let BYTES_LOADED_EQ_PAIRS_BEGIN =
  prove_eq_slice_loaded 0x0187 tcalc_x86_eq_pairs_begin_mc;;

let eq_pairs_begin_gen = new_definition
 `eq_pairs_begin_gen (gen:int32) : int32 =
    let g1 = word_add gen (word 1) in
    if g1 = word 0 then word 1 else g1`;;

let eq_pairs_begin_pgen = new_definition
 `eq_pairs_begin_pgen (gen:int32) (mask:int64) (pgen_fn:int64->int32) : int64->int32 =
    if word_add gen (word 1) = word 0 /\ ~(mask = word 0)
    then (\j. word 0)
    else pgen_fn`;;

let TCALC_X86_EQ_PAIRS_BEGIN_ZERO_LOOP = prove
 (`!rem_n pc vm pairs mask idx pkey_fn pgen_fn stackpointer returnaddress.
     1 <= rem_n /\ idx + rem_n = val mask + 1 /\ 16 * (val mask + 1) <= 2 EXP 64 /\
     nonoverlapping (word (pc + 0x0187), 62) (word_add vm (word 172), 4) /\
     nonoverlapping (word (pc + 0x0187), 62) (pairs, 16 * (val mask + 1)) /\
     nonoverlapping (stackpointer, 8) (word_add vm (word 172), 4) /\
     nonoverlapping (stackpointer, 8) (pairs, 16 * (val mask + 1)) /\
     nonoverlapping (word_add vm (word 172), 4) (pairs, 16 * (val mask + 1))
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0187)) tcalc_x86_eq_pairs_begin_mc /\
                read RIP s = word (pc + 0x01a7) /\
                read RDI s = vm /\ read RDX s = pairs /\
                read RCX s = word rem_n /\ read R8 s = word (2 * idx) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read (memory :> bytes32 (word_add vm (word 172))) s = word 1 /\
                eq_pairs_mem pairs mask pkey_fn
                  (\j. if idx <= val j then word 0 else pgen_fn j) s)
           (MAYCHANGE [RIP; RSP; RAX; RCX; R8] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes32 (word_add vm (word 172))] ,,
            MAYCHANGE [memory :> bytes (pairs, 16 * (val mask + 1))] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THENL [
    ARITH_TAC;
    STRIP_TAC THEN
    SUBGOAL_THEN `val (word (2 * idx):int64) = 2 * idx /\
                  val (word (SUC rem_n):int64) = SUC rem_n /\
                  word_sub (word (SUC rem_n):int64) (word 1) = word rem_n /\
                  word_add (word (2 * idx):int64) (word 2) = word (2 * SUC idx)` STRIP_ASSUME_TAC THENL
    [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      REWRITE_TAC[ADD1; WORD_ADD] THEN CONV_TAC WORD_RULE;
      REWRITE_TAC[ARITH_RULE `2 * SUC idx = 2 * idx + 2`; WORD_ADD] THEN CONV_TAC WORD_RULE]; ALL_TAC] THEN
    ASM_CASES_TAC `rem_n = 0` THENL [
      SUBST_ALL_TAC (ASSUME `rem_n = 0`) THEN
      ENSURES_INIT_TAC "s0" THEN
      ABBREV_TAC `pc_pb = pc + 0x0187` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_pb + 0x020)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pb" THEN REWRITE_TAC[ARITH_RULE `(pc + 391) + 32 = pc + 423`]; ALL_TAC] THEN
      SUBGOAL_THEN `word_add (word_add (pairs:int64) (word (8 * (2 * idx)))) (word 8) =
                    word_add (word_add pairs (word (16 * idx))) (word 8)` ASSUME_TAC THENL
      [REWRITE_TAC[EQ_WORD_8_MUL_2]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_PAIRS_BEGIN_EXEC [1] THEN
      RULE_ASSUM_TAC (REWRITE_RULE[EQ_WORD_8_MUL_2; ASSUME `val (word (2 * idx):int64) = 2 * idx`]) THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_PAIRS_BEGIN_EXEC (2--4) THEN
      RESOLVE_RIP_TAC[VAL_WORD_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_PAIRS_BEGIN_EXEC (5--7) THEN
      ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC (REWRITE_RULE[EQ_WORD_8_MUL_2; ASSUME `val (word (2 * idx):int64) = 2 * idx`]) THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL [
        REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN
        X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN BETA_TAC THEN
        FIRST_ASSUM (MP_TAC o SPEC `sl:int64` o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        ASM_CASES_TAC `idx <= val (sl:int64)` THENL [
          SUBGOAL_THEN `val (sl:int64) = idx` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `nonoverlapping (word_add pairs (word (16 * idx)):int64, 8) (word_add vm (word 172), 4) /\
                        nonoverlapping (word_add pairs (word (16 * idx)):int64, 8) (word_add (word_add pairs (word (16 * idx))) (word 8), 4)`
            STRIP_ASSUME_TAC THENL [CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
          PRESERVE_READ_BY_MAYCHANGE_TAC THEN SUBST1_TAC (GSYM (ASSUME `val (sl:int64) = idx`)) THEN FIRST_ASSUM ACCEPT_TAC;
          ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `nonoverlapping (word_add pairs (word (16 * val (sl:int64))):int64, 16)
                                       (word_add pairs (word (16 * idx)), 16)` ASSUME_TAC THENL
          [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (mask:int64) + 1` THEN SAFE_ARITH_TAC; ALL_TAC] THEN
          SUBGOAL_THEN
            `nonoverlapping (word_add pairs (word (16 * val (sl:int64))):int64, 8) (word_add vm (word 172), 4) /\
             nonoverlapping (word_add pairs (word (16 * val sl)):int64, 8) (word_add (word_add pairs (word (16 * idx))) (word 8), 4) /\
             nonoverlapping (word_add (word_add pairs (word (16 * val sl))) (word 8):int64, 4) (word_add vm (word 172), 4) /\
             nonoverlapping (word_add (word_add pairs (word (16 * val sl))) (word 8):int64, 4) (word_add (word_add pairs (word (16 * idx))) (word 8), 4)`
            STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
          CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
        ];
        SAFE_MONOTONE_MAYCHANGE_TAC
      ];
      (* rem >= 1: zero slot idx, loop back to pc + 0x01a7 -> IH *)
      SUBGOAL_THEN `~(word rem_n:int64 = word 0)` ASSUME_TAC THENL
      [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD; DIMINDEX_64] THEN
       SUBGOAL_THEN `rem_n MOD 2 EXP 64 = rem_n` SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]; ALL_TAC] THEN
      ABBREV_TAC `pgen1:int64->int32 = (\j. if val j = idx then word 0 else pgen_fn j)` THEN
      ENSURES_SEQUENCE_TAC `pc + 0x01a7`
       `\s. bytes_loaded s (word (pc + 0x0187)) tcalc_x86_eq_pairs_begin_mc /\
            read RDI s = vm /\ read RDX s = pairs /\
            read RCX s = word rem_n /\ read R8 s = word (2 * SUC idx) /\
            read RSP s = stackpointer /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            eq_pairs_mem pairs mask pkey_fn pgen1 s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        ABBREV_TAC `pc_pb = pc + 0x0187` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_pb + 0x020)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pb" THEN REWRITE_TAC[ARITH_RULE `(pc + 391) + 32 = pc + 423`]; ALL_TAC] THEN
        SUBGOAL_THEN `word_add (word_add (pairs:int64) (word (8 * (2 * idx)))) (word 8) =
                      word_add (word_add pairs (word (16 * idx))) (word 8)` ASSUME_TAC THENL
        [REWRITE_TAC[EQ_WORD_8_MUL_2]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_PAIRS_BEGIN_EXEC [1] THEN
        RULE_ASSUM_TAC (REWRITE_RULE[EQ_WORD_8_MUL_2; ASSUME `val (word (2 * idx):int64) = 2 * idx`]) THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_PAIRS_BEGIN_EXEC (2--4) THEN
        RESOLVE_RIP_TAC[VAL_EQ_0] THEN
        ENSURES_FINAL_STATE_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE[EQ_WORD_8_MUL_2; ASSUME `val (word (2 * idx):int64) = 2 * idx`]) THEN
        ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (EXPAND_TAC "pc_pb" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (REWRITE_TAC[bytes_loaded; LENGTH; tcalc_x86_eq_pairs_begin_mc] THEN CONV_TAC NUM_REDUCE_CONV THEN
             SUBGOAL_THEN `nonoverlapping (word (pc + 391):int64, 62) (word_add (word_add pairs (word (16 * idx))) (word 8), 4)` ASSUME_TAC THENL
             [NONOVERLAPPING_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o check (fun th -> can (find_term ((=) `tcalc_x86_eq_pairs_begin_mc`)) (concl th))) THEN
             REWRITE_TAC[bytes_loaded; LENGTH; tcalc_x86_eq_pairs_begin_mc] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[] THEN NO_TAC) THEN
        TRY (SUBGOAL_THEN `nonoverlapping (stackpointer:int64, 8) (word_add (word_add pairs (word (16 * idx))) (word 8), 4)` ASSUME_TAC THENL
             [NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN
             EXPAND_TAC "pgen1" THEN BETA_TAC THEN
             FIRST_ASSUM (MP_TAC o SPEC `sl:int64` o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o
               check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN
             ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
             ASM_CASES_TAC `val (sl:int64) = idx` THENL [
               ASM_REWRITE_TAC[] THEN
               SUBGOAL_THEN `nonoverlapping (word_add pairs (word (16 * idx)):int64, 8)
                                            (word_add (word_add pairs (word (16 * idx))) (word 8), 4)` ASSUME_TAC THENL
               [NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN SUBST1_TAC (GSYM (ASSUME `val (sl:int64) = idx`)) THEN FIRST_ASSUM ACCEPT_TAC];
               ASM_REWRITE_TAC[] THEN
               SUBGOAL_THEN `nonoverlapping (word_add pairs (word (16 * val (sl:int64))):int64, 16)
                                            (word_add pairs (word (16 * idx)), 16)` ASSUME_TAC THENL
               [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (mask:int64) + 1` THEN SAFE_ARITH_TAC; ALL_TAC] THEN
               SUBGOAL_THEN
                 `nonoverlapping (word_add pairs (word (16 * val (sl:int64))):int64, 8) (word_add (word_add pairs (word (16 * idx))) (word 8), 4) /\
                  nonoverlapping (word_add (word_add pairs (word (16 * val sl))) (word 8):int64, 4) (word_add (word_add pairs (word (16 * idx))) (word 8), 4)`
                 STRIP_ASSUME_TAC THENL [CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
               CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
             ] THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC;
        FIRST_X_ASSUM (MP_TAC o SPECL
          [`pc:num`; `vm:int64`; `pairs:int64`; `mask:int64`; `SUC idx`;
           `pkey_fn:int64->int64`; `pgen1:int64->int32`; `stackpointer:int64`; `returnaddress:int64`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `(\j:int64. if SUC idx <= val j then (word 0:int32) else pgen1 j) =
                      (\j:int64. if idx <= val j then (word 0:int32) else pgen_fn j)` SUBST1_TAC THENL
        [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:int64` THEN EXPAND_TAC "pgen1" THEN BETA_TAC THEN
         COND_CASES_TAC THENL
         [SUBGOAL_THEN `idx <= val (j:int64)` (fun h -> REWRITE_TAC[h]) THEN ASM_ARITH_TAC;
          COND_CASES_TAC THENL
          [SUBGOAL_THEN `idx <= val (j:int64)` (fun h -> REWRITE_TAC[h]) THEN ASM_ARITH_TAC;
           SUBGOAL_THEN `~(idx <= val (j:int64))` (fun h -> REWRITE_TAC[h]) THEN ASM_ARITH_TAC]];
         REWRITE_TAC[SOME_FLAGS] THEN IH_ENSURES_TAC]
      ]
    ]
  ]);;

let TCALC_X86_EQ_PAIRS_BEGIN_CORRECT = prove
 (`!pc vm pairs mask gen pkey_fn pgen_fn stackpointer returnaddress.
     16 * (val mask + 1) <= 2 EXP 64 /\
     nonoverlapping (word (pc + 0x0187), 62) (word_add vm (word 172), 4) /\
     nonoverlapping (word (pc + 0x0187), 62) (pairs, 16 * (val mask + 1)) /\
     nonoverlapping (stackpointer, 8) (word_add vm (word 172), 4) /\
     nonoverlapping (stackpointer, 8) (pairs, 16 * (val mask + 1)) /\
     nonoverlapping (word_add vm (word 172), 4) (pairs, 16 * (val mask + 1))
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0187)) tcalc_x86_eq_pairs_begin_mc /\
                read RIP s = word (pc + 0x0187) /\
                read RDI s = vm /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read (memory :> bytes32 (word_add vm (word 172))) s = eq_pairs_begin_gen gen /\
                eq_pairs_mem pairs mask pkey_fn (eq_pairs_begin_pgen gen mask pgen_fn) s)
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; R8] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes32 (word_add vm (word 172))] ,,
            MAYCHANGE [memory :> bytes (pairs, 16 * (val mask + 1))] ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eq_pairs_begin_gen; eq_pairs_begin_pgen; LET_DEF; LET_END_DEF] THEN
  ASM_CASES_TAC `word_add (gen:int32) (word 1) = word 0` THENL [
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `mask:int64 = word 0` THENL [
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
      ABBREV_TAC `pc_pb = pc + 0x0187` THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_PAIRS_BEGIN_EXEC (1--3) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_PAIRS_BEGIN_EXEC (4--7) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_PAIRS_BEGIN_EXEC (8--10) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL [
        REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN
        SUBGOAL_THEN `val (sl:int64) <= val (mask:int64)` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        FIRST_ASSUM (MP_TAC o SPEC `sl:int64` o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        SUBGOAL_THEN
          `nonoverlapping (word_add pairs (word (16 * val (sl:int64))):int64, 8) (word_add vm (word 172), 4) /\
           nonoverlapping (word_add (word_add pairs (word (16 * val sl))) (word 8):int64, 4) (word_add vm (word 172), 4)`
          STRIP_ASSUME_TAC THENL [CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
        CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
        SAFE_MONOTONE_MAYCHANGE_TAC
      ];
      (* Wraparound with mask <> 0: enter zero loop *)
      ASM_REWRITE_TAC[SOME_FLAGS] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x01a7`
       `\s. bytes_loaded s (word (pc + 0x0187)) tcalc_x86_eq_pairs_begin_mc /\
            read RDI s = vm /\ read RDX s = pairs /\
            read RCX s = word (val mask + 1) /\ read R8 s = word (2 * 0) /\
            read RSP s = stackpointer /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            eq_pairs_mem pairs mask pkey_fn pgen_fn s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        ABBREV_TAC `pc_pb = pc + 0x0187` THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_PAIRS_BEGIN_EXEC (1--3) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_PAIRS_BEGIN_EXEC (4--7) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_PAIRS_BEGIN_EXEC (8--9) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES; WORD_ADD; WORD_VAL] THEN
        SUBGOAL_THEN `read memory s9 = read memory s0`
          (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_pairs_mem; READ_COMPONENT_COMPOSE] THEN
                     PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_pairs_mem]) THENL
        [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
        REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_pb" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC;
        MP_TAC (SPECL [`val (mask:int64) + 1`; `pc:num`; `vm:int64`; `pairs:int64`; `mask:int64`;
                       `0`; `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `stackpointer:int64`; `returnaddress:int64`]
                      TCALC_X86_EQ_PAIRS_BEGIN_ZERO_LOOP) THEN
        ASM_REWRITE_TAC[ADD_CLAUSES; LE_0; SOME_FLAGS] THEN
        ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
        ]
      ]
    ];
    (* Fast path: gen + 1 <> 0 *)
    ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_pb = pc + 0x0187` THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_PAIRS_BEGIN_EXEC (1--3) THEN
    RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_EQ_0] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_PAIRS_BEGIN_EXEC (4--5) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
    REPEAT CONJ_TAC THENL [
      REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN
      FIRST_ASSUM (MP_TAC o SPEC `sl:int64` o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o
        check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
        `nonoverlapping (word_add pairs (word (16 * val (sl:int64))):int64, 8) (word_add vm (word 172), 4) /\
         nonoverlapping (word_add (word_add pairs (word (16 * val sl))) (word 8):int64, 4) (word_add vm (word 172), 4)`
        STRIP_ASSUME_TAC THENL [CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
      CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
      SAFE_MONOTONE_MAYCHANGE_TAC
    ]
  ]);;

(* ========================================================================= *)
(* Slice 7: .Leq_pairs_add [0x01c5 .. 0x0249) (132 bytes)                    *)
(* Canonical unordered pair hash-table probe & insertion (coinductive memo). *)
(* ========================================================================= *)

let tcalc_x86_eq_pairs_add_mc =
  assert_elf_slice "tcalc_x86_eq_pairs_add_mc" tcalc_x86_core_object 0x01c5
[
  0x4c; 0x8b; 0x87; 0x98; 0x00; 0x00; 0x00; (* 0x01c5 (+0x00): mov    0x98(%rdi),%r8 *)
  0x4d; 0x85; 0xc0;                         (* 0x01cc (+0x07): test   %r8,%r8 *)
  0x74; 0x70;                               (* 0x01cf (+0x0a): je     0x241 (+0x7c) *)
  0x39; 0xd6;                               (* 0x01d1 (+0x0c): cmp    %edx,%esi *)
  0x76; 0x02;                               (* 0x01d3 (+0x0e): jbe    0x1d7 (+0x12) *)
  0x87; 0xf2;                               (* 0x01d5 (+0x10): xchg   %esi,%edx *)
  0x89; 0xf0;                               (* 0x01d7 (+0x12): mov    %esi,%eax *)
  0x48; 0xc1; 0xe0; 0x20;                   (* 0x01d9 (+0x14): shl    $0x20,%rax *)
  0x89; 0xd2;                               (* 0x01dd (+0x18): mov    %edx,%edx *)
  0x48; 0x09; 0xd0;                         (* 0x01df (+0x1a): or     %rdx,%rax *)
  0x49; 0x89; 0xc2;                         (* 0x01e2 (+0x1d): mov    %rax,%r10 *)
  0x48; 0x89; 0xc1;                         (* 0x01e5 (+0x20): mov    %rax,%rcx *)
  0x48; 0xc1; 0xe9; 0x1e;                   (* 0x01e8 (+0x23): shr    $0x1e,%rcx *)
  0x48; 0x31; 0xc8;                         (* 0x01ec (+0x27): xor    %rcx,%rax *)
  0x48; 0xb9; 0xb9; 0xe5; 0xe4; 0x1c; 0x6d; (* 0x01ef (+0x2a): movabs $0xbf58476d1ce4e5b9,%rcx *)
  0x47; 0x58; 0xbf;
  0x48; 0x0f; 0xaf; 0xc1;                   (* 0x01f9 (+0x34): imul   %rcx,%rax *)
  0x4c; 0x21; 0xc0;                         (* 0x01fd (+0x38): and    %r8,%rax *)
  0x4c; 0x8b; 0x4f; 0x68;                   (* 0x0200 (+0x3b): mov    0x68(%rdi),%r9 *)
  0x44; 0x8b; 0x9f; 0xac; 0x00; 0x00; 0x00; (* 0x0204 (+0x3f): mov    0xac(%rdi),%r11d *)
  0x31; 0xc9;                               (* 0x020b (+0x46): xor    %ecx,%ecx *)
  0x83; 0xf9; 0x20;                         (* 0x020d (+0x48): cmp    $0x20,%ecx *)
  0x73; 0x2f;                               (* 0x0210 (+0x4b): jae    0x241 (+0x7c) *)
  0x48; 0x89; 0xc2;                         (* 0x0212 (+0x4d): mov    %rax,%rdx *)
  0x48; 0xc1; 0xe2; 0x04;                   (* 0x0215 (+0x50): shl    $0x4,%rdx *)
  0x4c; 0x01; 0xca;                         (* 0x0219 (+0x54): add    %r9,%rdx *)
  0x44; 0x3b; 0x5a; 0x08;                   (* 0x021c (+0x57): cmp    0x8(%rdx),%r11d *)
  0x75; 0x0f;                               (* 0x0220 (+0x5b): jne    0x231 (+0x6c) *)
  0x4c; 0x3b; 0x12;                         (* 0x0222 (+0x5d): cmp    (%rdx),%r10 *)
  0x74; 0x17;                               (* 0x0225 (+0x60): je     0x23e (+0x79) *)
  0x48; 0xff; 0xc0;                         (* 0x0227 (+0x62): inc    %rax *)
  0x4c; 0x21; 0xc0;                         (* 0x022a (+0x65): and    %r8,%rax *)
  0xff; 0xc1;                               (* 0x022d (+0x68): inc    %ecx *)
  0xeb; 0xdc;                               (* 0x022f (+0x6a): jmp    0x20d (+0x48) *)
  0x4c; 0x89; 0x12;                         (* 0x0231 (+0x6c): mov    %r10,(%rdx) *)
  0x44; 0x89; 0x5a; 0x08;                   (* 0x0234 (+0x6f): mov    %r11d,0x8(%rdx) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;             (* 0x0238 (+0x73): mov    $0x1,%eax *)
  0xc3;                                     (* 0x023d (+0x78): ret *)
  0x31; 0xc0;                               (* 0x023e (+0x79): xor    %eax,%eax *)
  0xc3;                                     (* 0x0240 (+0x7b): ret *)
  0x48; 0xc7; 0xc0; 0xfb; 0xff; 0xff; 0xff; (* 0x0241 (+0x7c): mov    $-5,%rax *)
  0xc3                                      (* 0x0248 (+0x83): ret *)
];;

let TCALC_X86_EQ_PAIRS_ADD_EXEC = X86_MK_EXEC_RULE tcalc_x86_eq_pairs_add_mc;;
let BYTES_LOADED_EQ_PAIRS_ADD =
  prove_eq_slice_loaded 0x01c5 tcalc_x86_eq_pairs_add_mc;;

let eq_pair_canon_key = new_definition
 `eq_pair_canon_key (x:int32) (y:int32) : int64 =
    let a = if val x <= val y then x else y in
    let b = if val x <= val y then y else x in
    word_or (word_shl (word_zx a:int64) 32) (word_zx b:int64)`;;

let EQ_PAIR_CANON_KEY_SYM = prove
 (`!x y. eq_pair_canon_key x y = eq_pair_canon_key y x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[eq_pair_canon_key; LET_DEF; LET_END_DEF] THEN
  ASM_CASES_TAC `val (x:int32) <= val (y:int32)` THEN ASM_REWRITE_TAC[] THENL [
    ASM_CASES_TAC `val (y:int32) <= val (x:int32)` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `x:int32 = y` (fun h -> REWRITE_TAC[h]) THEN
    REWRITE_TAC[GSYM VAL_EQ] THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `val (y:int32) <= val (x:int32)` (fun h -> REWRITE_TAC[h]) THEN ASM_ARITH_TAC
  ]);;

let eq_pair_hash = new_definition
 `eq_pair_hash (key:int64) : int64 =
    word_mul (word_xor key (word_ushr key 30)) (word 0xbf58476d1ce4e5b9)`;;

let eq_pairs_probe_spec = define
 `(eq_pairs_probe_spec (mask:int64) (pkey_fn:int64->int64) (pgen_fn:int64->int32)
                       (gen:int32) (key:int64) 0 (slot:int64) =
     (word 0xfffffffffffffffb:int64, pkey_fn, pgen_fn)) /\
  (eq_pairs_probe_spec mask pkey_fn pgen_fn gen key (SUC cnt) slot =
     if ~(pgen_fn slot = gen) then
       (word 1:int64,
        (\j. if j = slot then key else pkey_fn j),
        (\j. if j = slot then gen else pgen_fn j))
     else if pkey_fn slot = key then
       (word 0:int64, pkey_fn, pgen_fn)
     else
       eq_pairs_probe_spec mask pkey_fn pgen_fn gen key cnt
                           (word_and (word_add slot (word 1)) mask))`;;

let eq_pairs_add_spec = new_definition
 `eq_pairs_add_spec (mask:int64) (pkey_fn:int64->int64) (pgen_fn:int64->int32)
                    (gen:int32) (x:int32) (y:int32) =
    if mask = word 0 then
      (word 0xfffffffffffffffb:int64, pkey_fn, pgen_fn)
    else
      let key = eq_pair_canon_key x y in
      eq_pairs_probe_spec mask pkey_fn pgen_fn gen key 32 (word_and (eq_pair_hash key) mask)`;;

let TCALC_X86_EQ_PAIRS_ADD_PROBE = prove
 (`!cnt pc pairs mask pkey_fn pgen_fn gen key slot stackpointer returnaddress.
     cnt <= 32 /\ val slot <= val mask /\ 16 * (val mask + 1) <= 2 EXP 64 /\
     nonoverlapping (word pc, 132) (pairs, 16 * (val mask + 1)) /\
     nonoverlapping (stackpointer, 8) (pairs, 16 * (val mask + 1))
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_pairs_add_mc /\
                read RIP s = word (pc + 0x48) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RAX s = slot /\ read RCX s = word (32 - cnt) /\
                read R8 s = mask /\ read R9 s = pairs /\
                read R10 s = key /\ read R11 s = word_zx gen /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s)
           (\s. let res = eq_pairs_probe_spec mask pkey_fn pgen_fn gen key cnt slot in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                eq_pairs_mem pairs mask (FST (SND res)) (SND (SND res)) s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (pairs, 16 * (val mask + 1))] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THENL [
    STRIP_TAC THEN REWRITE_TAC[eq_pairs_probe_spec; FST; SND; SUB_0] THEN
    ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[VAL_WORD; DIMINDEX_32; ARITH_RULE `32 MOD 2 EXP 32 = 32`; ARITH_RULE `~(32 < 32)`] THEN
    X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `read memory s4 = read memory s0` ASSUME_TAC THENL
    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
     REWRITE_TAC[eq_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
     FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] o
       check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN
     ASM_SIMP_TAC[]];
    STRIP_TAC THEN REWRITE_TAC[eq_pairs_probe_spec] THEN
    ASM_CASES_TAC `pgen_fn (slot:int64) = (gen:int32)` THENL [
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `pkey_fn (slot:int64) = (key:int64)` THENL [
        ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `eq_pairs_mem`)) (concl th)
          then STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
                 (MP (SPEC `slot:int64` (REWRITE_RULE[eq_pairs_mem] th))
                     (ASSUME `val (slot:int64) <= val (mask:int64)`)))
          else fail()) THEN
        ABBREV_TAC `entry:int64 = word_add pairs (word (16 * val (slot:int64)))` THEN
        X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (1--2) THEN
        SUBGOAL_THEN `~(32 <= val (word (32 - SUC cnt):int32))` ASSUME_TAC THENL
        [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
         SUBGOAL_THEN `(32 - SUC cnt) MOD 2 EXP 32 = 32 - SUC cnt` SUBST1_TAC THENL
         [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `SUC cnt <= 32` THEN ARITH_TAC;
          UNDISCH_TAC `SUC cnt <= 32` THEN ARITH_TAC]; ALL_TAC] THEN
        RESOLVE_RIP_TAC[WORD_ZX_WORD_32; WORD_SUBWORD_WORD_32; CMP32_IMM_CF_EQ; ARITH_RULE `32 < 2 EXP 32`] THEN
        X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (3--5) THEN
        SUBGOAL_THEN `read RDX s5 = entry`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s5` then h else th)) THENL
        [ASM_REWRITE_TAC[EQ_WORD_SHL_4_EQ_16] THEN EXPAND_TAC "entry" THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (6--7) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (8--9) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (10--11) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `read memory s11 = read memory s0` ASSUME_TAC THENL
        [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
         REWRITE_TAC[eq_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
         FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] o
           check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN
         ASM_SIMP_TAC[]];
        ASM_REWRITE_TAC[] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x48`
         `\s. read RSP s = stackpointer /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read RAX s = word_and (word_add slot (word 1)) mask /\
              read RCX s = word (32 - cnt) /\
              read R8 s = mask /\ read R9 s = pairs /\
              read R10 s = key /\ read R11 s = word_zx (gen:int32) /\
              eq_pairs_mem pairs mask pkey_fn pgen_fn s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `eq_pairs_mem`)) (concl th)
            then STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
                   (MP (SPEC `slot:int64` (REWRITE_RULE[eq_pairs_mem] th))
                       (ASSUME `val (slot:int64) <= val (mask:int64)`)))
            else fail()) THEN
          ABBREV_TAC `entry:int64 = word_add pairs (word (16 * val (slot:int64)))` THEN
          X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (1--2) THEN
          SUBGOAL_THEN `~(32 <= val (word (32 - SUC cnt):int32))` ASSUME_TAC THENL
          [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
           SUBGOAL_THEN `(32 - SUC cnt) MOD 2 EXP 32 = 32 - SUC cnt` SUBST1_TAC THENL
           [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `SUC cnt <= 32` THEN ARITH_TAC;
            UNDISCH_TAC `SUC cnt <= 32` THEN ARITH_TAC]; ALL_TAC] THEN
          RESOLVE_RIP_TAC[WORD_ZX_WORD_32; WORD_SUBWORD_WORD_32; CMP32_IMM_CF_EQ; ARITH_RULE `32 < 2 EXP 32`] THEN
          X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (3--5) THEN
          SUBGOAL_THEN `read RDX s5 = entry`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s5` then h else th)) THENL
          [ASM_REWRITE_TAC[EQ_WORD_SHL_4_EQ_16] THEN EXPAND_TAC "entry" THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (6--7) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (8--9) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (10--13) THEN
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
             REWRITE_TAC[eq_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] o
               check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN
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
      ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (fun th ->
        if can (find_term ((=) `eq_pairs_mem`)) (concl th)
        then STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
               (MP (SPEC `slot:int64` (REWRITE_RULE[eq_pairs_mem] th))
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
      X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (1--2) THEN
      SUBGOAL_THEN `~(32 <= val (word (32 - SUC cnt):int32))` ASSUME_TAC THENL
      [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
       SUBGOAL_THEN `(32 - SUC cnt) MOD 2 EXP 32 = 32 - SUC cnt` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `SUC cnt <= 32` THEN ARITH_TAC;
        UNDISCH_TAC `SUC cnt <= 32` THEN ARITH_TAC]; ALL_TAC] THEN
      RESOLVE_RIP_TAC[WORD_ZX_WORD_32; WORD_SUBWORD_WORD_32; CMP32_IMM_CF_EQ; ARITH_RULE `32 < 2 EXP 32`] THEN
      X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (3--5) THEN
      SUBGOAL_THEN `read RDX s5 = entry`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s5` then h else th)) THENL
      [ASM_REWRITE_TAC[EQ_WORD_SHL_4_EQ_16] THEN EXPAND_TAC "entry" THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (6--7) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (8--11) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
      CONJ_TAC THENL [
        MATCH_MP_TAC EQ_PAIRS_MEM_UPDATE THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
        X_GEN_TAC `j:int64` THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
        SUBGOAL_THEN `nonoverlapping (word_add pairs (word (16 * val (j:int64))), 16) (entry:int64, 16)` ASSUME_TAC THENL
        [REWRITE_TAC[GSYM (ASSUME `word_add pairs (word (16 * val (slot:int64))) = (entry:int64)`)] THEN
         MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (mask:int64) + 1` THEN
         ASM_REWRITE_TAC[VAL_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
          `nonoverlapping (word_add pairs (word (16 * val (j:int64))), 8) (entry:int64, 8) /\
           nonoverlapping (word_add pairs (word (16 * val (j:int64))), 8) (word_add entry (word 8), 4) /\
           nonoverlapping (word_add (word_add pairs (word (16 * val (j:int64)))) (word 8), 4) (entry:int64, 8) /\
           nonoverlapping (word_add (word_add pairs (word (16 * val (j:int64)))) (word 8), 4) (word_add entry (word 8), 4)`
          STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
        CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
        RULE_ASSUM_TAC (REWRITE_RULE[GSYM (ASSUME `word_add pairs (word (16 * val (slot:int64))) = (entry:int64)`)]) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC
      ]
    ]
  ]);;

let TCALC_X86_EQ_PAIRS_ADD_CORRECT = prove
 (`!pc vm pairs mask pkey_fn pgen_fn gen x y stackpointer returnaddress.
     16 * (val mask + 1) <= 2 EXP 64 /\
     nonoverlapping (word pc, 132) (pairs, 16 * (val mask + 1)) /\
     nonoverlapping (stackpointer, 8) (pairs, 16 * (val mask + 1))
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_pairs_add_mc /\
                read RIP s = word pc /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read ESI s = x /\ read EDX s = y /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s)
           (\s. let res = eq_pairs_add_spec mask pkey_fn pgen_fn gen x y in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                eq_pairs_mem pairs mask (FST (SND res)) (SND (SND res)) s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (pairs, 16 * (val mask + 1))] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; eq_pairs_add_spec; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ASM_CASES_TAC `mask:int64 = word 0` THENL [
    ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (1--3) THEN
    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
    X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (4--5) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `read memory s5 = read memory s0` ASSUME_TAC THENL
    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
     REWRITE_TAC[eq_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
     FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] o
       check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN
     ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `key:int64 = eq_pair_canon_key x y` THEN
    ABBREV_TAC `slot0:int64 = word_and (eq_pair_hash key) mask` THEN
    ENSURES_SEQUENCE_TAC `pc + 0x48`
     `\s. read RSP s = stackpointer /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RAX s = slot0 /\ read RCX s = word 0 /\
          read R8 s = mask /\ read R9 s = pairs /\
          read R10 s = key /\ read R11 s = word_zx (gen:int32) /\
          eq_pairs_mem pairs mask pkey_fn pgen_fn s` THEN
    CONJ_TAC THENL [
      GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
      GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
      ENSURES_INIT_TAC "s0" THEN
      EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
      EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
      X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (1--3) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
      X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (4--5) THEN
      ASM_CASES_TAC `val (x:int32) <= val (y:int32)` THENL [
        RESOLVE_RIP_TAC[CMP32_CF_EQ; VAL_WORD_SUB_EQ_0; JBE_SIMP] THEN
        X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (6--19) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; eq_pair_canon_key; eq_pair_hash; LET_DEF; LET_END_DEF] THEN
        CONJ_TAC THENL [
          EXPAND_TAC "slot0" THEN EXPAND_TAC "key" THEN
          REWRITE_TAC[eq_pair_canon_key; eq_pair_hash; LET_DEF; LET_END_DEF; ASSUME `val (x:int32) <= val (y:int32)`] THEN
          CONV_TAC WORD_RULE;
          CONJ_TAC THENL [
            EXPAND_TAC "key" THEN
            REWRITE_TAC[eq_pair_canon_key; LET_DEF; LET_END_DEF; ASSUME `val (x:int32) <= val (y:int32)`] THEN
            CONV_TAC WORD_RULE;
            SUBGOAL_THEN `read memory s19 = read memory s0` ASSUME_TAC THENL
            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
             REWRITE_TAC[eq_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] o
               check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN
             ASM_SIMP_TAC[]]
          ]
        ];
        RESOLVE_RIP_TAC[CMP32_CF_EQ; VAL_WORD_SUB_EQ_0; JBE_SIMP] THEN
        X86_STEPS_TAC TCALC_X86_EQ_PAIRS_ADD_EXEC (6--20) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; eq_pair_canon_key; eq_pair_hash; LET_DEF; LET_END_DEF] THEN
        CONJ_TAC THENL [
          EXPAND_TAC "slot0" THEN EXPAND_TAC "key" THEN
          REWRITE_TAC[eq_pair_canon_key; eq_pair_hash; LET_DEF; LET_END_DEF; ASSUME `~(val (x:int32) <= val (y:int32))`] THEN
          CONV_TAC WORD_RULE;
          CONJ_TAC THENL [
            EXPAND_TAC "key" THEN
            REWRITE_TAC[eq_pair_canon_key; LET_DEF; LET_END_DEF; ASSUME `~(val (x:int32) <= val (y:int32))`] THEN
            CONV_TAC WORD_RULE;
            SUBGOAL_THEN `read memory s20 = read memory s0` ASSUME_TAC THENL
            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
             REWRITE_TAC[eq_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] o
               check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN
             ASM_SIMP_TAC[]]
          ]
        ]
      ];
      MP_TAC (SPECL [`32`; `pc:num`; `pairs:int64`; `mask:int64`; `pkey_fn:int64->int64`;
                     `pgen_fn:int64->int32`; `gen:int32`; `key:int64`; `slot0:int64`;
                     `stackpointer:int64`; `returnaddress:int64`] TCALC_X86_EQ_PAIRS_ADD_PROBE) THEN
      ASM_REWRITE_TAC[LE_REFL; SUB_REFL; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      ANTS_TAC THENL [EXPAND_TAC "slot0" THEN REWRITE_TAC[VAL_WORD_AND_LE];
        REWRITE_TAC[SOME_FLAGS] THEN IH_ENSURES_TAC]
    ]
  ]);;

(* ========================================================================= *)
(* Slice 8: .Leq_bind_first [0x0249 .. 0x028b) (66 bytes)                    *)
(* ========================================================================= *)

let tcalc_x86_eq_bind_first_mc =
  assert_elf_slice "tcalc_x86_eq_bind_first_mc" tcalc_x86_core_object 0x0249
[
  0x4c; 0x8b; 0x07;                         (* 0x0249 (+0x000): mov    (%rdi),%r8 *)
  0x89; 0xf0;                               (* 0x024c (+0x003): mov    %esi,%eax *)
  0x48; 0x8d; 0x04; 0x80;                   (* 0x024e (+0x005): lea    (%rax,%rax,4),%rax *)
  0x48; 0xc1; 0xe0; 0x03;                   (* 0x0252 (+0x009): shl    $0x3,%rax *)
  0x89; 0xd1;                               (* 0x0256 (+0x00d): mov    %edx,%ecx *)
  0x48; 0x8d; 0x0c; 0x89;                   (* 0x0258 (+0x00f): lea    (%rcx,%rcx,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                   (* 0x025c (+0x013): shl    $0x3,%rcx *)
  0x45; 0x0f; 0xb6; 0x0c; 0x00;             (* 0x0260 (+0x017): movzbl (%r8,%rax,1),%r9d *)
  0x45; 0x0f; 0xb6; 0x14; 0x08;             (* 0x0265 (+0x01c): movzbl (%r8,%rcx,1),%r10d *)
  0x45; 0x39; 0xd1;                         (* 0x026a (+0x021): cmp    %r10d,%r9d *)
  0x74; 0x0b;                               (* 0x026d (+0x024): je     0x27a (+0x031) *)
  0x41; 0x83; 0xf9; 0x04;                   (* 0x026f (+0x026): cmp    $0x4,%r9d *)
  0x0f; 0x94; 0xc0;                         (* 0x0273 (+0x02a): sete   %al *)
  0x0f; 0xb6; 0xc0;                         (* 0x0276 (+0x02d): movzbl %al,%eax *)
  0xc3;                                     (* 0x0279 (+0x030): ret *)
  0x4d; 0x8b; 0x4c; 0x00; 0x18;             (* 0x027a (+0x031): mov    0x18(%r8,%rax,1),%r9 *)
  0x4d; 0x3b; 0x4c; 0x08; 0x18;             (* 0x027f (+0x036): cmp    0x18(%r8,%rcx,1),%r9 *)
  0x0f; 0x97; 0xc0;                         (* 0x0284 (+0x03b): seta   %al *)
  0x0f; 0xb6; 0xc0;                         (* 0x0287 (+0x03e): movzbl %al,%eax *)
  0xc3                                      (* 0x028a (+0x041): ret *)
];;

let TCALC_X86_EQ_BIND_FIRST_EXEC = X86_MK_EXEC_RULE tcalc_x86_eq_bind_first_mc;;
let BYTES_LOADED_EQ_BIND_FIRST =
  prove_eq_slice_loaded 0x0249 tcalc_x86_eq_bind_first_mc;;

let eq_bind_first_spec = new_definition
 `eq_bind_first_spec (kind_fn:int32->byte) (val_fn:int32->int64) (x:int32) (y:int32) : bool <=>
    if kind_fn x = kind_fn y then val (val_fn y) < val (val_fn x)
    else kind_fn x = word 4`;;

let TCALC_X86_EQ_BIND_FIRST_CORRECT = prove
 (`!pc vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
     x y stackpointer returnaddress.
     val x < val nnodes /\ val y < val nnodes
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0249)) tcalc_x86_eq_bind_first_mc /\
                read RIP s = word (pc + 0x0249) /\
                read RDI s = vm /\ read ESI s = x /\ read EDX s = y /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = (if eq_bind_first_spec kind_fn val_fn x y then word 1 else word 0))
           (MAYCHANGE [RIP; RSP; RAX; RCX; R8; R9; R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eq_bind_first_spec] THEN
  GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
  GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
  ENSURES_INIT_TAC "s0" THEN
  EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
  EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
  FIRST_ASSUM (fun th ->
    if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
      let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
      STRIP_ASSUME_TAC d THEN
      STRIP_ASSUME_TAC (MP (SPEC `x:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (x:int32) < val (nnodes:int32)`)) THEN
      STRIP_ASSUME_TAC (MP (SPEC `y:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (y:int32) < val (nnodes:int32)`))
    else fail()) THEN
  ABBREV_TAC `pc_bf = pc + 0x0249` THEN
  X86_STEPS_NORM_TAC TCALC_X86_EQ_BIND_FIRST_EXEC (1--11) THEN
  ASM_CASES_TAC `kind_fn (x:int32) = kind_fn (y:int32)` THENL [
    ASM_REWRITE_TAC[] THEN
    RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE_ADDR_SIB; VAL_WORD_SUB_EQ_0; VAL_EQ; WORD_ZX_8_32_INJ] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_BIND_FIRST_EXEC (12--16) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[EQ_NODE_ADDR_SIB; SETCC_JOIN_ZBL_64; CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP;
                    ARITH_RULE `!(a:num) b. ~(a < b \/ a = b) <=> b < a`] THEN
    TRY SAFE_MONOTONE_MAYCHANGE_TAC;
    ASM_REWRITE_TAC[] THEN
    RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE_ADDR_SIB; VAL_WORD_SUB_EQ_0; VAL_EQ; WORD_ZX_8_32_INJ] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_BIND_FIRST_EXEC (12--15) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE_ADDR_SIB; SETCC_JOIN_ZBL_64; EQ_WORD_SUB_ZX_BYTE_4] THEN
    TRY SAFE_MONOTONE_MAYCHANGE_TAC
  ]);;

(* ========================================================================= *)
(* Slice 9: .Leq_bind_node [0x028b .. 0x030b) (128 bytes)                    *)
(* ========================================================================= *)

let tcalc_x86_eq_bind_node_mc =
  assert_elf_slice "tcalc_x86_eq_bind_node_mc" tcalc_x86_core_object 0x028b
[
  0x48; 0x8b; 0x4f; 0x70;                   (* 0x028b (+0x000): mov    0x70(%rdi),%rcx *)
  0x48; 0x3b; 0x4f; 0x78;                   (* 0x028f (+0x004): cmp    0x78(%rdi),%rcx *)
  0x73; 0x6e;                               (* 0x0293 (+0x008): jae    0x303 (+0x078) *)
  0x89; 0xf0;                               (* 0x0295 (+0x00a): mov    %esi,%eax *)
  0x48; 0x8d; 0x04; 0x80;                   (* 0x0297 (+0x00c): lea    (%rax,%rax,4),%rax *)
  0x48; 0xc1; 0xe0; 0x03;                   (* 0x029b (+0x010): shl    $0x3,%rax *)
  0x48; 0x03; 0x07;                         (* 0x029f (+0x014): add    (%rdi),%rax *)
  0x44; 0x0f; 0xb6; 0x00;                   (* 0x02a2 (+0x017): movzbl (%rax),%r8d *)
  0x44; 0x8b; 0x48; 0x18;                   (* 0x02a6 (+0x01b): mov    0x18(%rax),%r9d *)
  0x4c; 0x8b; 0x57; 0x20;                   (* 0x02aa (+0x01f): mov    0x20(%rdi),%r10 *)
  0x41; 0x83; 0xf8; 0x03;                   (* 0x02ae (+0x023): cmp    $0x3,%r8d *)
  0x74; 0x2b;                               (* 0x02b2 (+0x027): je     0x2df (+0x054) *)
  0x4c; 0x8b; 0x5f; 0x18;                   (* 0x02b4 (+0x029): mov    0x18(%rdi),%r11 *)
  0x43; 0x8b; 0x04; 0x8b;                   (* 0x02b8 (+0x02d): mov    (%r11,%r9,4),%eax *)
  0x43; 0x89; 0x14; 0x8b;                   (* 0x02bc (+0x031): mov    %edx,(%r11,%r9,4) *)
  0x41; 0x81; 0xc9; 0x00; 0x00; 0x00; 0x80; (* 0x02c0 (+0x035): or     $0x80000000,%r9d *)
  0x45; 0x89; 0x0c; 0xca;                   (* 0x02c7 (+0x03c): mov    %r9d,(%r10,%rcx,8) *)
  0x41; 0x89; 0x44; 0xca; 0x04;             (* 0x02cb (+0x040): mov    %eax,0x4(%r10,%rcx,8) *)
  0x48; 0xff; 0xc1;                         (* 0x02d0 (+0x045): inc    %rcx *)
  0x48; 0x89; 0x4f; 0x70;                   (* 0x02d3 (+0x048): mov    %rcx,0x70(%rdi) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00; (* 0x02d7 (+0x04c): mov    $0x1,%rax *)
  0xc3;                                     (* 0x02de (+0x053): ret *)
  0x4c; 0x8b; 0x5f; 0x10;                   (* 0x02df (+0x054): mov    0x10(%rdi),%r11 *)
  0x43; 0x8b; 0x04; 0x8b;                   (* 0x02e3 (+0x058): mov    (%r11,%r9,4),%eax *)
  0x43; 0x89; 0x14; 0x8b;                   (* 0x02e7 (+0x05c): mov    %edx,(%r11,%r9,4) *)
  0x45; 0x89; 0x0c; 0xca;                   (* 0x02eb (+0x060): mov    %r9d,(%r10,%rcx,8) *)
  0x41; 0x89; 0x44; 0xca; 0x04;             (* 0x02ef (+0x064): mov    %eax,0x4(%r10,%rcx,8) *)
  0x48; 0xff; 0xc1;                         (* 0x02f4 (+0x069): inc    %rcx *)
  0x48; 0x89; 0x4f; 0x70;                   (* 0x02f7 (+0x06c): mov    %rcx,0x70(%rdi) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00; (* 0x02fb (+0x070): mov    $0x1,%rax *)
  0xc3;                                     (* 0x0302 (+0x077): ret *)
  0x48; 0xc7; 0xc0; 0xfc; 0xff; 0xff; 0xff; (* 0x0303 (+0x078): mov    $-4,%rax *)
  0xc3                                      (* 0x030a (+0x07f): ret *)
];;

let TCALC_X86_EQ_BIND_NODE_EXEC = X86_MK_EXEC_RULE tcalc_x86_eq_bind_node_mc;;
let BYTES_LOADED_EQ_BIND_NODE =
  prove_eq_slice_loaded 0x028b tcalc_x86_eq_bind_node_mc;;

let eq_bind_node_spec = new_definition
 `eq_bind_node_spec (kind_fn:int32->byte) (val_fn:int32->int64)
                    (ntrail:num) (captrail:num)
                    (trail_slot:num->int32) (trail_old:num->int32)
                    (bind_fn:num->int32) (env_fn:num->int32)
                    (vterm:int32) (val_t:int32) =
    if captrail <= ntrail then
      (word 0xfffffffffffffffc:int64, ntrail, trail_slot, trail_old, bind_fn, env_fn)
    else
      let idx = word_zx (val_fn vterm):int32 in
      if kind_fn vterm = word 3 then
        (word 1:int64, SUC ntrail,
         (\i. if i = ntrail then idx else trail_slot i),
         (\i. if i = ntrail then bind_fn (val idx) else trail_old i),
         (\u. if u = val idx then val_t else bind_fn u),
         env_fn)
      else
        (word 1:int64, SUC ntrail,
         (\i. if i = ntrail then word_or idx (word 0x80000000) else trail_slot i),
         (\i. if i = ntrail then env_fn (val idx) else trail_old i),
         bind_fn,
         (\u. if u = val idx then val_t else env_fn u))`;;

let TCALC_X86_EQ_BIND_NODE_CORRECT = prove
 (`!pc vm nodes argv trail_p bind_p env_p nnodes nargv capbind capenv ntrail captrail
     kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
     trail_slot trail_old bind_fn env_fn vterm val_t stackpointer returnaddress.
     val vterm < val nnodes /\ ntrail < 2 EXP 64 /\ captrail < 2 EXP 64 /\
     8 * captrail <= 2 EXP 64 /\ 4 * val capbind <= 2 EXP 64 /\ 4 * val capenv <= 2 EXP 64 /\
     ~(bind_p = word 0) /\ ~(env_p = word 0) /\
     (kind_fn vterm = word 3 ==> val (word_zx (val_fn vterm):int32) < val capbind) /\
     (~(kind_fn vterm = word 3) ==> val (word_zx (val_fn vterm):int32) < val capenv) /\
     nonoverlapping (word (pc + 0x028b), 128) (word_add vm (word 112), 8) /\
     nonoverlapping (word (pc + 0x028b), 128) (trail_p, 8 * captrail) /\
     nonoverlapping (word (pc + 0x028b), 128) (bind_p, 4 * val capbind) /\
     nonoverlapping (word (pc + 0x028b), 128) (env_p, 4 * val capenv) /\
     nonoverlapping (stackpointer, 8) (word_add vm (word 112), 8) /\
     nonoverlapping (stackpointer, 8) (trail_p, 8 * captrail) /\
     nonoverlapping (stackpointer, 8) (bind_p, 4 * val capbind) /\
     nonoverlapping (stackpointer, 8) (env_p, 4 * val capenv) /\
     nonoverlapping (vm, 232) (trail_p, 8 * captrail) /\
     nonoverlapping (vm, 232) (bind_p, 4 * val capbind) /\
     nonoverlapping (vm, 232) (env_p, 4 * val capenv) /\
     nonoverlapping (trail_p, 8 * captrail) (bind_p, 4 * val capbind) /\
     nonoverlapping (trail_p, 8 * captrail) (env_p, 4 * val capenv) /\
     nonoverlapping (bind_p, 4 * val capbind) (env_p, 4 * val capenv)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x028b)) tcalc_x86_eq_bind_node_mc /\
                read RIP s = word (pc + 0x028b) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read ESI s = vterm /\ read EDX s = val_t /\
                read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
                read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
                read (memory :> bytes64 (word_add vm (word 120))) s = word captrail /\
                (!i. i < ntrail
                     ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                         read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s)
           (\s. let res = eq_bind_node_spec kind_fn val_fn ntrail captrail trail_slot trail_old bind_fn env_fn vterm val_t in
                let rc = FST res in
                let nt1 = FST (SND res) in
                let ts1 = FST (SND (SND res)) in
                let to1 = FST (SND (SND (SND res))) in
                let b1 = FST (SND (SND (SND (SND res)))) in
                let e1 = SND (SND (SND (SND (SND res)))) in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = rc /\
                read (memory :> bytes64 (word_add vm (word 112))) s = word nt1 /\
                (!i. i < nt1
                     ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = ts1 i /\
                         read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = to1 i) /\
                eq_bind_env_mem vm bind_p env_p capbind capenv b1 e1 s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes64 (word_add vm (word 112))] ,,
            MAYCHANGE [memory :> bytes (trail_p, 8 * captrail);
                       memory :> bytes (bind_p, 4 * val capbind);
                       memory :> bytes (env_p, 4 * val capenv)] ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eq_bind_node_spec; LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `val (word ntrail:int64) = ntrail /\ val (word captrail:int64) = captrail` STRIP_ASSUME_TAC THENL
  [CONJ_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `captrail <= ntrail` THENL [
    ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_bn = pc + 0x028b` THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_BIND_NODE_EXEC (1--3) THEN
    RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_BIND_NODE_EXEC (4--5) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `read memory s5 = read memory s0`
      (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[eq_bind_env_mem; READ_COMPONENT_COMPOSE] THEN
                 PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM eq_bind_env_mem]) THENL
    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN SAFE_MONOTONE_MAYCHANGE_TAC];
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `idx:int32 = word_zx (val_fn (vterm:int32):int64)` THEN
    SUBGOAL_THEN `word_add (word ntrail:int64) (word 1) = word (SUC ntrail) /\
                  word_add (word_add (trail_p:int64) (word (8 * ntrail))) (word 4) =
                  word_add trail_p (word (8 * ntrail + 4))` STRIP_ASSUME_TAC THENL
    [REWRITE_TAC[ADD1; WORD_ADD; EQ_WORD_ADD_4_MUL_8]; ALL_TAC] THEN
    GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
    GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
    ENSURES_INIT_TAC "s0" THEN
    EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
    EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
    FIRST_ASSUM (fun th ->
      if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
        let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
        STRIP_ASSUME_TAC d THEN
        STRIP_ASSUME_TAC (MP (SPEC `vterm:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (vterm:int32) < val (nnodes:int32)`))
      else fail()) THEN
    FIRST_ASSUM (fun th ->
      if can (find_term ((=) `eq_bind_env_mem`)) (concl th) then
        STRIP_ASSUME_TAC (REWRITE_RULE[eq_bind_env_mem] th)
      else fail()) THEN
    ABBREV_TAC `pc_bn = pc + 0x028b` THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_BIND_NODE_EXEC (1--3) THEN
    RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_BIND_NODE_EXEC (4--12) THEN
    ASM_CASES_TAC `kind_fn (vterm:int32) = (word 3:byte)` THENL [
      (* KIND_VAR *)
      ASM_REWRITE_TAC[FST; SND] THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; EQ_WORD_SUB_ZX_BYTE_3] THEN
      SUBGOAL_THEN `val (idx:int32) < val (capbind:int32) /\ val (word_zx (idx:int32):int64) = val idx /\ val (word_zx (idx:int32):int64) < val capbind /\ ntrail < captrail /\ val (word ntrail:int64) < captrail` STRIP_ASSUME_TAC THENL
      [REPEAT CONJ_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[VAL_WORD_ZX_32_64]; REWRITE_TAC[VAL_WORD_ZX_32_64] THEN ASM_MESON_TAC[]; ASM_ARITH_TAC; ASM_ARITH_TAC]; ALL_TAC] THEN
      SUBGOAL_THEN `read (memory :> bytes32 (word_add bind_p (word (4 * val (idx:int32))))) s12 = bind_fn (val idx)` ASSUME_TAC THENL
      [ASM_SIMP_TAC[]; ALL_TAC] THEN
      RULE_ASSUM_TAC (REWRITE_RULE[EQ_NODE40_ADDR; ASSUME `(word_zx ((val_fn:int32->int64) vterm):int32) = idx`]) THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_BIND_NODE_EXEC (13--21) THEN
      ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; WORD_4_MUL_ZX32; EQ_WORD_ADD_4_MUL_8; ASSUME `val (word ntrail:int64) = ntrail`]) THEN
      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64] THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        ASM_CASES_TAC `i:num = ntrail` THENL [
          ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN
            `nonoverlapping (word_add trail_p (word (8 * ntrail)):int64, 4) (word_add vm (word 112), 8) /\
             nonoverlapping (word_add trail_p (word (8 * ntrail)):int64, 4) (word_add trail_p (word (8 * ntrail + 4)), 4) /\
             nonoverlapping (word_add trail_p (word (8 * ntrail + 4)):int64, 4) (word_add vm (word 112), 8)`
            STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
          CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `i < ntrail` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
          SUBGOAL_THEN `nonoverlapping (word_add trail_p (word (8 * i)):int64, 8) (word_add trail_p (word (8 * ntrail)), 8)` ASSUME_TAC THENL
          [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `captrail:num` THEN SAFE_ARITH_TAC; ALL_TAC] THEN
          SUBGOAL_THEN
            `nonoverlapping (word_add trail_p (word (8 * i)):int64, 4) (word_add vm (word 112), 8) /\
             nonoverlapping (word_add trail_p (word (8 * i)):int64, 4) (word_add bind_p (word (4 * val (idx:int32))), 4) /\
             nonoverlapping (word_add trail_p (word (8 * i)):int64, 4) (word_add trail_p (word (8 * ntrail)), 4) /\
             nonoverlapping (word_add trail_p (word (8 * i)):int64, 4) (word_add trail_p (word (8 * ntrail + 4)), 4) /\
             nonoverlapping (word_add trail_p (word (8 * i + 4)):int64, 4) (word_add vm (word 112), 8) /\
             nonoverlapping (word_add trail_p (word (8 * i + 4)):int64, 4) (word_add bind_p (word (4 * val idx)), 4) /\
             nonoverlapping (word_add trail_p (word (8 * i + 4)):int64, 4) (word_add trail_p (word (8 * ntrail)), 4) /\
             nonoverlapping (word_add trail_p (word (8 * i + 4)):int64, 4) (word_add trail_p (word (8 * ntrail + 4)), 4)`
            STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
          CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
        ];
        REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN
        TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (DISCH_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (SUBGOAL_THEN `nonoverlapping (word_add vm (word 16):int64, 8) (word_add vm (word 112), 8) /\
                           nonoverlapping (word_add vm (word 24):int64, 8) (word_add vm (word 112), 8) /\
                           nonoverlapping (word_add vm (word 160):int64, 4) (word_add vm (word 112), 8) /\
                           nonoverlapping (word_add vm (word 164):int64, 4) (word_add vm (word 112), 8)`
               STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (DISCH_TAC THEN X_GEN_TAC `u:num` THEN DISCH_TAC THEN
             SUBGOAL_THEN
               `nonoverlapping (word_add env_p (word (4 * u)):int64, 4) (word_add vm (word 112), 8) /\
                nonoverlapping (word_add env_p (word (4 * u)):int64, 4) (word_add bind_p (word (4 * val (idx:int32))), 4) /\
                nonoverlapping (word_add env_p (word (4 * u)):int64, 4) (word_add trail_p (word (8 * ntrail)), 4) /\
                nonoverlapping (word_add env_p (word (4 * u)):int64, 4) (word_add trail_p (word (8 * ntrail + 4)), 4)`
               STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o check (fun th -> is_imp (concl th) && can (find_term ((=) `env_p:int64`)) (concl th) && can (find_term (fun t -> is_var t && fst (dest_var t) = "s0")) (concl th))) THEN
             ASM_SIMP_TAC[] THEN NO_TAC) THEN
        DISCH_TAC THEN X_GEN_TAC `u:num` THEN DISCH_TAC THEN BETA_TAC THEN
        ASM_CASES_TAC `u:num = val (idx:int32)` THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * u)):int64, 4) (word_add bind_p (word (4 * val (idx:int32))), 4)` ASSUME_TAC THENL
        [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capbind:int32)` THEN SAFE_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
          `nonoverlapping (word_add bind_p (word (4 * u)):int64, 4) (word_add vm (word 112), 8) /\
           nonoverlapping (word_add bind_p (word (4 * u)):int64, 4) (word_add trail_p (word (8 * ntrail)), 4) /\
           nonoverlapping (word_add bind_p (word (4 * u)):int64, 4) (word_add trail_p (word (8 * ntrail + 4)), 4)`
          STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN
        FIRST_ASSUM (MP_TAC o check (fun th -> is_imp (concl th) && can (find_term ((=) `bind_p:int64`)) (concl th) && can (find_term (fun t -> is_var t && fst (dest_var t) = "s0")) (concl th))) THEN
        ASM_SIMP_TAC[];
        SAFE_MONOTONE_MAYCHANGE_TAC
      ];
      (* KIND_LOCAL *)
      ASM_REWRITE_TAC[FST; SND] THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; EQ_WORD_SUB_ZX_BYTE_3] THEN
      SUBGOAL_THEN `val (idx:int32) < val (capenv:int32) /\ val (word_zx (idx:int32):int64) = val idx /\ val (word_zx (idx:int32):int64) < val capenv /\ ntrail < captrail /\ val (word ntrail:int64) < captrail` STRIP_ASSUME_TAC THENL
      [REPEAT CONJ_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[VAL_WORD_ZX_32_64]; REWRITE_TAC[VAL_WORD_ZX_32_64] THEN ASM_MESON_TAC[]; ASM_ARITH_TAC; ASM_ARITH_TAC]; ALL_TAC] THEN
      SUBGOAL_THEN `read (memory :> bytes32 (word_add env_p (word (4 * val (idx:int32))))) s12 = env_fn (val idx)` ASSUME_TAC THENL
      [ASM_SIMP_TAC[]; ALL_TAC] THEN
      RULE_ASSUM_TAC (REWRITE_RULE[EQ_NODE40_ADDR; ASSUME `(word_zx ((val_fn:int32->int64) vterm):int32) = idx`]) THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_BIND_NODE_EXEC (13--22) THEN
      ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; WORD_4_MUL_ZX32; EQ_WORD_ADD_4_MUL_8; ASSUME `val (word ntrail:int64) = ntrail`]) THEN
      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64] THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        ASM_CASES_TAC `i:num = ntrail` THENL [
          ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN
            `nonoverlapping (word_add trail_p (word (8 * ntrail)):int64, 4) (word_add vm (word 112), 8) /\
             nonoverlapping (word_add trail_p (word (8 * ntrail)):int64, 4) (word_add trail_p (word (8 * ntrail + 4)), 4) /\
             nonoverlapping (word_add trail_p (word (8 * ntrail + 4)):int64, 4) (word_add vm (word 112), 8)`
            STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
          CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `i < ntrail` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
          SUBGOAL_THEN `nonoverlapping (word_add trail_p (word (8 * i)):int64, 8) (word_add trail_p (word (8 * ntrail)), 8)` ASSUME_TAC THENL
          [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `captrail:num` THEN SAFE_ARITH_TAC; ALL_TAC] THEN
          SUBGOAL_THEN
            `nonoverlapping (word_add trail_p (word (8 * i)):int64, 4) (word_add vm (word 112), 8) /\
             nonoverlapping (word_add trail_p (word (8 * i)):int64, 4) (word_add env_p (word (4 * val (idx:int32))), 4) /\
             nonoverlapping (word_add trail_p (word (8 * i)):int64, 4) (word_add trail_p (word (8 * ntrail)), 4) /\
             nonoverlapping (word_add trail_p (word (8 * i)):int64, 4) (word_add trail_p (word (8 * ntrail + 4)), 4) /\
             nonoverlapping (word_add trail_p (word (8 * i + 4)):int64, 4) (word_add vm (word 112), 8) /\
             nonoverlapping (word_add trail_p (word (8 * i + 4)):int64, 4) (word_add env_p (word (4 * val idx)), 4) /\
             nonoverlapping (word_add trail_p (word (8 * i + 4)):int64, 4) (word_add trail_p (word (8 * ntrail)), 4) /\
             nonoverlapping (word_add trail_p (word (8 * i + 4)):int64, 4) (word_add trail_p (word (8 * ntrail + 4)), 4)`
            STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
          CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
        ];
        REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN
        TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (DISCH_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (SUBGOAL_THEN `nonoverlapping (word_add vm (word 16):int64, 8) (word_add vm (word 112), 8) /\
                           nonoverlapping (word_add vm (word 24):int64, 8) (word_add vm (word 112), 8) /\
                           nonoverlapping (word_add vm (word 160):int64, 4) (word_add vm (word 112), 8) /\
                           nonoverlapping (word_add vm (word 164):int64, 4) (word_add vm (word 112), 8)`
               STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (DISCH_TAC THEN X_GEN_TAC `u:num` THEN DISCH_TAC THEN
             SUBGOAL_THEN
               `nonoverlapping (word_add bind_p (word (4 * u)):int64, 4) (word_add vm (word 112), 8) /\
                nonoverlapping (word_add bind_p (word (4 * u)):int64, 4) (word_add env_p (word (4 * val (idx:int32))), 4) /\
                nonoverlapping (word_add bind_p (word (4 * u)):int64, 4) (word_add trail_p (word (8 * ntrail)), 4) /\
                nonoverlapping (word_add bind_p (word (4 * u)):int64, 4) (word_add trail_p (word (8 * ntrail + 4)), 4)`
               STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o check (fun th -> is_imp (concl th) && can (find_term ((=) `bind_p:int64`)) (concl th) && can (find_term (fun t -> is_var t && fst (dest_var t) = "s0")) (concl th))) THEN
             ASM_SIMP_TAC[] THEN NO_TAC) THEN
        DISCH_TAC THEN X_GEN_TAC `u:num` THEN DISCH_TAC THEN BETA_TAC THEN
        ASM_CASES_TAC `u:num = val (idx:int32)` THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * u)):int64, 4) (word_add env_p (word (4 * val (idx:int32))), 4)` ASSUME_TAC THENL
        [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capenv:int32)` THEN SAFE_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
          `nonoverlapping (word_add env_p (word (4 * u)):int64, 4) (word_add vm (word 112), 8) /\
           nonoverlapping (word_add env_p (word (4 * u)):int64, 4) (word_add trail_p (word (8 * ntrail)), 4) /\
           nonoverlapping (word_add env_p (word (4 * u)):int64, 4) (word_add trail_p (word (8 * ntrail + 4)), 4)`
          STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN
        FIRST_ASSUM (MP_TAC o check (fun th -> is_imp (concl th) && can (find_term ((=) `env_p:int64`)) (concl th) && can (find_term (fun t -> is_var t && fst (dest_var t) = "s0")) (concl th))) THEN
        ASM_SIMP_TAC[];
        SAFE_MONOTONE_MAYCHANGE_TAC
      ]
    ]
  ]);;

let () = Printf.printf "[PROVED] eq_helpers (deref 115B + undo 66B + pairs_begin 62B + pairs_add 132B + bind_first 66B + bind_node 128B)\n%!";;
