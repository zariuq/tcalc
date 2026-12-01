(* ========================================================================= *)
(* HOL Light machine-code verification of coinductive rational bisimilarity  *)
(* and disequation separation in build/tcalc_x86_eq.o:                       *)
(*   - Slice 15: tcalc_x86_eq_same_rational      [0x0991 .. 0x0b61) (464B)   *)
(*   - Slice 17: tcalc_x86_eq_separated_rational [0x0e48 .. 0x0ed9) (145B)   *)
(* Composes pairs_begin, fuel_tick, deref, cc_equiv, and pairs_add.          *)
(* ========================================================================= *)

(* ========================================================================= *)
(* Slice 15: tcalc_x86_eq_same_rational [0x0991 .. 0x0b61) (464 bytes)       *)
(* ========================================================================= *)

let tcalc_x86_eq_same_rational_mc =
  assert_elf_slice "tcalc_x86_eq_same_rational_mc" tcalc_x86_core_object 0x0991
[
  0x53;                                     (* 0x0991 (+0x000): push   %rbx *)
  0x55;                                     (* 0x0992 (+0x001): push   %rbp *)
  0x41; 0x54;                               (* 0x0993 (+0x002): push   %r12 *)
  0x41; 0x55;                               (* 0x0995 (+0x004): push   %r13 *)
  0x41; 0x56;                               (* 0x0997 (+0x006): push   %r14 *)
  0x41; 0x57;                               (* 0x0999 (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x08;                   (* 0x099b (+0x00a): sub    $0x8,%rsp *)
  0x48; 0x89; 0xfb;                         (* 0x099f (+0x00e): mov    %rdi,%rbx *)
  0x48; 0x89; 0xf5;                         (* 0x09a2 (+0x011): mov    %rsi,%rbp *)
  0x41; 0x89; 0xd4;                         (* 0x09a5 (+0x014): mov    %edx,%r12d *)
  0x41; 0x89; 0xcd;                         (* 0x09a8 (+0x017): mov    %ecx,%r13d *)
  0x48; 0x83; 0xbb; 0x80; 0x00; 0x00; 0x00; 0x02; (* 0x09ab (+0x01a): cmpq   $0x2,0x80(%rbx) *)
  0x0f; 0x82; 0x89; 0x01; 0x00; 0x00;       (* 0x09b3 (+0x022): jb     0xb42 (+0x1b1) *)
  0x48; 0x89; 0xdf;                         (* 0x09b9 (+0x028): mov    %rbx,%rdi *)
  0xe8; 0xc6; 0xf7; 0xff; 0xff;             (* 0x09bc (+0x02b): call   0x0187 (.Leq_pairs_begin) *)
  0x48; 0x8b; 0x43; 0x30;                   (* 0x09c1 (+0x030): mov    0x30(%rbx),%rax *)
  0x44; 0x89; 0x20;                         (* 0x09c5 (+0x034): mov    %r12d,(%rax) *)
  0x44; 0x89; 0x68; 0x04;                   (* 0x09c8 (+0x037): mov    %r13d,0x4(%rax) *)
  0x49; 0xc7; 0xc6; 0x02; 0x00; 0x00; 0x00; (* 0x09cc (+0x03b): mov    $0x2,%r14 *)
  0x4d; 0x85; 0xf6;                         (* 0x09d3 (+0x042): test   %r14,%r14 *)
  0x0f; 0x84; 0x4b; 0x01; 0x00; 0x00;       (* 0x09d6 (+0x045): je     0xb27 (+0x196) *)
  0x48; 0x89; 0xdf;                         (* 0x09dc (+0x04b): mov    %rbx,%rdi *)
  0xe8; 0x1c; 0xf6; 0xff; 0xff;             (* 0x09df (+0x04e): call   0x0000 (.Leq_fuel_tick) *)
  0x85; 0xc0;                               (* 0x09e4 (+0x053): test   %eax,%eax *)
  0x0f; 0x84; 0x4d; 0x01; 0x00; 0x00;       (* 0x09e6 (+0x055): je     0xb39 (+0x1a8) *)
  0x49; 0x83; 0xee; 0x02;                   (* 0x09ec (+0x05b): sub    $0x2,%r14 *)
  0x48; 0x8b; 0x43; 0x30;                   (* 0x09f0 (+0x05f): mov    0x30(%rbx),%rax *)
  0x42; 0x8b; 0x34; 0xb0;                   (* 0x09f4 (+0x063): mov    (%rax,%r14,4),%esi *)
  0x46; 0x8b; 0x7c; 0xb0; 0x04;             (* 0x09f8 (+0x067): mov    0x4(%rax,%r14,4),%r15d *)
  0x48; 0x89; 0xdf;                         (* 0x09fd (+0x06c): mov    %rbx,%rdi *)
  0xe8; 0x23; 0xf6; 0xff; 0xff;             (* 0x0a00 (+0x06f): call   0x0028 (.Leq_deref) *)
  0x41; 0x89; 0xc4;                         (* 0x0a05 (+0x074): mov    %eax,%r12d *)
  0x48; 0x89; 0xdf;                         (* 0x0a08 (+0x077): mov    %rbx,%rdi *)
  0x44; 0x89; 0xfe;                         (* 0x0a0b (+0x07a): mov    %r15d,%esi *)
  0xe8; 0x15; 0xf6; 0xff; 0xff;             (* 0x0a0e (+0x07d): call   0x0028 (.Leq_deref) *)
  0x41; 0x89; 0xc5;                         (* 0x0a13 (+0x082): mov    %eax,%r13d *)
  0x45; 0x39; 0xec;                         (* 0x0a16 (+0x085): cmp    %r13d,%r12d *)
  0x74; 0xb8;                               (* 0x0a19 (+0x088): je     0x9d3 (+0x042) *)
  0x48; 0x85; 0xed;                         (* 0x0a1b (+0x08a): test   %rbp,%rbp *)
  0x74; 0x19;                               (* 0x0a1e (+0x08d): je     0xa39 (+0x0a8) *)
  0x83; 0x7d; 0x2c; 0x00;                   (* 0x0a20 (+0x08f): cmpl   $0x0,0x2c(%rbp) *)
  0x74; 0x13;                               (* 0x0a24 (+0x093): je     0xa39 (+0x0a8) *)
  0x48; 0x89; 0xef;                         (* 0x0a26 (+0x095): mov    %rbp,%rdi *)
  0x44; 0x89; 0xe6;                         (* 0x0a29 (+0x098): mov    %r12d,%esi *)
  0x44; 0x89; 0xea;                         (* 0x0a2c (+0x09b): mov    %r13d,%edx *)
  0xe8; 0xf4; 0xfb; 0xff; 0xff;             (* 0x0a2f (+0x09e): call   0x0628 (tcalc_x86_eq_cc_equiv) *)
  0x48; 0x85; 0xc0;                         (* 0x0a34 (+0x0a3): test   %rax,%rax *)
  0x75; 0x9a;                               (* 0x0a37 (+0x0a6): jne    0x9d3 (+0x042) *)
  0x44; 0x89; 0xe0;                         (* 0x0a39 (+0x0a8): mov    %r12d,%eax *)
  0x4c; 0x8d; 0x04; 0x80;                   (* 0x0a3c (+0x0ab): lea    (%rax,%rax,4),%r8 *)
  0x49; 0xc1; 0xe0; 0x03;                   (* 0x0a40 (+0x0af): shl    $0x3,%r8 *)
  0x4c; 0x03; 0x03;                         (* 0x0a44 (+0x0b3): add    (%rbx),%r8 *)
  0x44; 0x89; 0xe8;                         (* 0x0a47 (+0x0b6): mov    %r13d,%eax *)
  0x4c; 0x8d; 0x0c; 0x80;                   (* 0x0a4a (+0x0b9): lea    (%rax,%rax,4),%r9 *)
  0x49; 0xc1; 0xe1; 0x03;                   (* 0x0a4e (+0x0bd): shl    $0x3,%r9 *)
  0x4c; 0x03; 0x0b;                         (* 0x0a52 (+0x0c1): add    (%rbx),%r9 *)
  0x41; 0x0f; 0xb6; 0x40; 0x01;             (* 0x0a55 (+0x0c4): movzbl 0x1(%r8),%eax *)
  0x41; 0x0a; 0x41; 0x01;                   (* 0x0a5a (+0x0c9): or     0x1(%r9),%al *)
  0xa8; 0x10;                               (* 0x0a5e (+0x0cd): test   $0x10,%al *)
  0x0f; 0x85; 0xe5; 0x00; 0x00; 0x00;       (* 0x0a60 (+0x0cf): jne    0xb4b (+0x1ba) *)
  0x41; 0x0f; 0xb6; 0x08;                   (* 0x0a66 (+0x0d5): movzbl (%r8),%ecx *)
  0x41; 0x3a; 0x09;                         (* 0x0a6a (+0x0d9): cmp    (%r9),%cl *)
  0x0f; 0x85; 0xbd; 0x00; 0x00; 0x00;       (* 0x0a6d (+0x0dc): jne    0xb30 (+0x19f) *)
  0x83; 0xf9; 0x00;                         (* 0x0a73 (+0x0e2): cmp    $0x0,%ecx *)
  0x74; 0x09;                               (* 0x0a76 (+0x0e5): je     0xa81 (+0x0f0) *)
  0x83; 0xf9; 0x08;                         (* 0x0a78 (+0x0e7): cmp    $0x8,%ecx *)
  0x0f; 0x85; 0xaf; 0x00; 0x00; 0x00;       (* 0x0a7b (+0x0ea): jne    0xb30 (+0x19f) *)
  0x49; 0x8b; 0x40; 0x18;                   (* 0x0a81 (+0x0f0): mov    0x18(%r8),%rax *)
  0x49; 0x3b; 0x41; 0x18;                   (* 0x0a85 (+0x0f4): cmp    0x18(%r9),%rax *)
  0x0f; 0x85; 0xa1; 0x00; 0x00; 0x00;       (* 0x0a89 (+0x0f8): jne    0xb30 (+0x19f) *)
  0x41; 0x8b; 0x48; 0x04;                   (* 0x0a8f (+0x0fe): mov    0x4(%r8),%ecx *)
  0x41; 0x3b; 0x49; 0x04;                   (* 0x0a93 (+0x102): cmp    0x4(%r9),%ecx *)
  0x0f; 0x85; 0x93; 0x00; 0x00; 0x00;       (* 0x0a97 (+0x106): jne    0xb30 (+0x19f) *)
  0x48; 0x89; 0xdf;                         (* 0x0a9d (+0x10c): mov    %rbx,%rdi *)
  0x44; 0x89; 0xe6;                         (* 0x0aa0 (+0x10f): mov    %r12d,%esi *)
  0x44; 0x89; 0xea;                         (* 0x0aa3 (+0x112): mov    %r13d,%edx *)
  0xe8; 0x1a; 0xf7; 0xff; 0xff;             (* 0x0aa6 (+0x115): call   0x01c5 (.Leq_pairs_add) *)
  0x48; 0x85; 0xc0;                         (* 0x0aab (+0x11a): test   %rax,%rax *)
  0x0f; 0x88; 0x9e; 0x00; 0x00; 0x00;       (* 0x0aae (+0x11d): js     0xb52 (+0x1c1) *)
  0x0f; 0x84; 0x19; 0xff; 0xff; 0xff;       (* 0x0ab4 (+0x123): je     0x9d3 (+0x042) *)
  0x44; 0x89; 0xe0;                         (* 0x0aba (+0x129): mov    %r12d,%eax *)
  0x4c; 0x8d; 0x04; 0x80;                   (* 0x0abd (+0x12c): lea    (%rax,%rax,4),%r8 *)
  0x49; 0xc1; 0xe0; 0x03;                   (* 0x0ac1 (+0x130): shl    $0x3,%r8 *)
  0x4c; 0x03; 0x03;                         (* 0x0ac5 (+0x134): add    (%rbx),%r8 *)
  0x44; 0x89; 0xe8;                         (* 0x0ac8 (+0x137): mov    %r13d,%eax *)
  0x4c; 0x8d; 0x0c; 0x80;                   (* 0x0acb (+0x13a): lea    (%rax,%rax,4),%r9 *)
  0x49; 0xc1; 0xe1; 0x03;                   (* 0x0acf (+0x13e): shl    $0x3,%r9 *)
  0x4c; 0x03; 0x0b;                         (* 0x0ad3 (+0x142): add    (%rbx),%r9 *)
  0x41; 0x8b; 0x48; 0x04;                   (* 0x0ad6 (+0x145): mov    0x4(%r8),%ecx *)
  0x85; 0xc9;                               (* 0x0ada (+0x149): test   %ecx,%ecx *)
  0x0f; 0x84; 0xf1; 0xfe; 0xff; 0xff;       (* 0x0adc (+0x14b): je     0x9d3 (+0x042) *)
  0x49; 0x8d; 0x04; 0x4e;                   (* 0x0ae2 (+0x151): lea    (%r14,%rcx,2),%rax *)
  0x48; 0x3b; 0x83; 0x80; 0x00; 0x00; 0x00; (* 0x0ae6 (+0x155): cmp    0x80(%rbx),%rax *)
  0x77; 0x53;                               (* 0x0aed (+0x15c): ja     0xb42 (+0x1b1) *)
  0x45; 0x8b; 0x50; 0x08;                   (* 0x0aef (+0x15e): mov    0x8(%r8),%r10d *)
  0x45; 0x8b; 0x59; 0x08;                   (* 0x0af3 (+0x162): mov    0x8(%r9),%r11d *)
  0x48; 0x8b; 0x53; 0x08;                   (* 0x0af7 (+0x166): mov    0x8(%rbx),%rdx *)
  0x48; 0x8b; 0x73; 0x30;                   (* 0x0afb (+0x16a): mov    0x30(%rbx),%rsi *)
  0x31; 0xff;                               (* 0x0aff (+0x16e): xor    %edi,%edi *)
  0x41; 0x8d; 0x04; 0x3a;                   (* 0x0b01 (+0x170): lea    (%r10,%rdi,1),%eax *)
  0x8b; 0x04; 0x82;                         (* 0x0b05 (+0x174): mov    (%rdx,%rax,4),%eax *)
  0x42; 0x89; 0x04; 0xb6;                   (* 0x0b08 (+0x177): mov    %eax,(%rsi,%r14,4) *)
  0x41; 0x8d; 0x04; 0x3b;                   (* 0x0b0c (+0x17b): lea    (%r11,%rdi,1),%eax *)
  0x8b; 0x04; 0x82;                         (* 0x0b10 (+0x17f): mov    (%rdx,%rax,4),%eax *)
  0x42; 0x89; 0x44; 0xb6; 0x04;             (* 0x0b13 (+0x182): mov    %eax,0x4(%rsi,%r14,4) *)
  0x49; 0x83; 0xc6; 0x02;                   (* 0x0b18 (+0x187): add    $0x2,%r14 *)
  0xff; 0xc7;                               (* 0x0b1c (+0x18b): inc    %edi *)
  0x39; 0xcf;                               (* 0x0b1e (+0x18d): cmp    %ecx,%edi *)
  0x72; 0xdf;                               (* 0x0b20 (+0x18f): jb     0xb01 (+0x170) *)
  0xe9; 0xac; 0xfe; 0xff; 0xff;             (* 0x0b22 (+0x191): jmp    0x9d3 (+0x042) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00; (* 0x0b27 (+0x196): mov    $0x1,%rax *)
  0xeb; 0x22;                               (* 0x0b2e (+0x19d): jmp    0xb52 (+0x1c1) *)
  0x48; 0xc7; 0xc0; 0x00; 0x00; 0x00; 0x00; (* 0x0b30 (+0x19f): mov    $0x0,%rax *)
  0xeb; 0x19;                               (* 0x0b37 (+0x1a6): jmp    0xb52 (+0x1c1) *)
  0x48; 0xc7; 0xc0; 0xfe; 0xff; 0xff; 0xff; (* 0x0b39 (+0x1a8): mov    $0xfffffffffffffffe,%rax *)
  0xeb; 0x10;                               (* 0x0b40 (+0x1af): jmp    0xb52 (+0x1c1) *)
  0x48; 0xc7; 0xc0; 0xfd; 0xff; 0xff; 0xff; (* 0x0b42 (+0x1b1): mov    $0xfffffffffffffffd,%rax *)
  0xeb; 0x07;                               (* 0x0b49 (+0x1b8): jmp    0xb52 (+0x1c1) *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff; (* 0x0b4b (+0x1ba): mov    $0xfffffffffffffff9,%rax *)
  0x48; 0x83; 0xc4; 0x08;                   (* 0x0b52 (+0x1c1): add    $0x8,%rsp *)
  0x41; 0x5f;                               (* 0x0b56 (+0x1c5): pop    %r15 *)
  0x41; 0x5e;                               (* 0x0b58 (+0x1c7): pop    %r14 *)
  0x41; 0x5d;                               (* 0x0b5a (+0x1c9): pop    %r13 *)
  0x41; 0x5c;                               (* 0x0b5c (+0x1cb): pop    %r12 *)
  0x5d;                                     (* 0x0b5e (+0x1cd): pop    %rbp *)
  0x5b;                                     (* 0x0b5f (+0x1ce): pop    %rbx *)
  0xc3                                      (* 0x0b60 (+0x1cf): ret *)
];;

let TCALC_X86_EQ_SAME_RATIONAL_EXEC = X86_MK_EXEC_RULE tcalc_x86_eq_same_rational_mc;;
let BYTES_LOADED_EQ_SAME_RATIONAL =
  prove_eq_slice_loaded 0x0991 tcalc_x86_eq_same_rational_mc;;

(* Work-stack representation for pairs of 32-bit term IDs *)

let eq_work_pairs_mem = new_definition
 `eq_work_pairs_mem (work:int64) (ps:(int32#int32)list) (s:x86state) <=>
    !i:num. i < LENGTH ps ==>
      read (memory :> bytes32 (word_add work (word (8 * i)))) s = FST (EL i (REVERSE ps)) /\
      read (memory :> bytes32 (word_add work (word (8 * i + 4)))) s = SND (EL i (REVERSE ps))`;;
let () = ro_mem_defs := eq_work_pairs_mem :: !ro_mem_defs;;

let EQ_WORK_PAIRS_PUSH = prove
 (`!work x y ps s.
     eq_work_pairs_mem work ps s /\
     read (memory :> bytes32 (word_add work (word (8 * LENGTH ps)))) s = x /\
     read (memory :> bytes32 (word_add work (word (8 * LENGTH ps + 4)))) s = y
     ==> eq_work_pairs_mem work (CONS (x, y) ps) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[eq_work_pairs_mem; LENGTH; REVERSE] THEN
  STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `i < LENGTH (ps:(int32#int32)list)` THENL [
    ASM_SIMP_TAC[EL_APPEND; LENGTH_REVERSE];
    SUBGOAL_THEN `i = LENGTH (ps:(int32#int32)list)` SUBST_ALL_TAC THENL
    [ASM_ARITH_TAC; ASM_REWRITE_TAC[EL_APPEND; LENGTH_REVERSE; LT_REFL; SUB_REFL; EL; HD]]
  ]);;

let EQ_WORK_PAIRS_TOP_POP = prove
 (`!work x y rest s.
     eq_work_pairs_mem work (CONS (x, y) rest) s
     ==> read (memory :> bytes32 (word_add work (word (8 * LENGTH rest)))) s = x /\
         read (memory :> bytes32 (word_add work (word (8 * LENGTH rest + 4)))) s = y /\
         eq_work_pairs_mem work rest s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[eq_work_pairs_mem; LENGTH; REVERSE] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL [
    FIRST_X_ASSUM (MP_TAC o SPEC `LENGTH (rest:(int32#int32)list)`) THEN
    REWRITE_TAC[LT_SUC_LE; LE_REFL; EL_APPEND; LENGTH_REVERSE; LT_REFL; SUB_REFL; EL; HD] THEN
    SIMP_TAC[];
    FIRST_X_ASSUM (MP_TAC o SPEC `LENGTH (rest:(int32#int32)list)`) THEN
    REWRITE_TAC[LT_SUC_LE; LE_REFL; EL_APPEND; LENGTH_REVERSE; LT_REFL; SUB_REFL; EL; HD] THEN
    SIMP_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `i:num`) THEN
    ASM_SIMP_TAC[ARITH_RULE `i < n ==> i < SUC n`; EL_APPEND; LENGTH_REVERSE]
  ]);;

let eq_push_child_pairs_rec = new_recursive_definition num_RECURSION
 `(eq_push_child_pairs_rec 0 (argv_fn:int32->int32) (ax_v:int32) (ay:int32) (k:num) (ps:(int32#int32)list) = ps) /\
  (eq_push_child_pairs_rec (SUC rem_n) argv_fn ax_v ay k ps =
     eq_push_child_pairs_rec rem_n argv_fn ax_v ay (SUC k)
       (CONS (argv_fn (word (val ax_v + k)), argv_fn (word (val ay + k))) ps))`;;

let LENGTH_EQ_PUSH_CHILD_PAIRS = prove
 (`!rem_n argv_fn ax_v ay k ps.
     LENGTH (eq_push_child_pairs_rec rem_n argv_fn ax_v ay k ps) = LENGTH ps + rem_n`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[eq_push_child_pairs_rec; LENGTH; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC);;

let EQ_PUSH_CHILD_PAIRS_IN_BOUNDS = prove
 (`!rem_n argv_fn ax_v ay k ps nargv (nnodes:int32).
     val ax_v + k + rem_n <= nargv /\ val ay + k + rem_n <= nargv /\ nargv < 2 EXP 32 /\
     (!j:int32. val j < nargv ==> val (argv_fn j) < val nnodes) /\
     ALL (\p:int32#int32. val (FST p) < val nnodes /\ val (SND p) < val nnodes) ps
     ==> ALL (\p:int32#int32. val (FST p) < val nnodes /\ val (SND p) < val nnodes)
           (eq_push_child_pairs_rec rem_n argv_fn ax_v ay k ps)`,
  INDUCT_TAC THENL [
    REPEAT GEN_TAC THEN REWRITE_TAC[eq_push_child_pairs_rec] THEN SIMP_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[eq_push_child_pairs_rec] THEN STRIP_TAC THEN
    FIRST_X_ASSUM (MATCH_MP_TAC o SPECL
      [`argv_fn:int32->int32`; `ax_v:int32`; `ay:int32`; `SUC k`;
       `CONS ((argv_fn:int32->int32) (word (val (ax_v:int32) + k)), argv_fn (word (val (ay:int32) + k))) ps`;
       `nargv:num`; `nnodes:int32`]) THEN
    ASM_REWRITE_TAC[ALL] THEN BETA_TAC THEN REWRITE_TAC[FST; SND] THEN
    SUBGOAL_THEN `val (word (val (ax_v:int32) + k):int32) = val ax_v + k /\
                  val (word (val (ay:int32) + k):int32) = val ay + k` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY (ASM_ARITH_TAC THEN NO_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC
  ]);;

let EQ_BYTE_HAS_APPLY = prove
 (`!a:byte b:byte.
     (val (word_and (word_or a b) (word 16:byte)) = 0) <=>
     (word_and (word_or a b) (word 16:byte) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_EQ_0]);;

let EQ_WORD_SUB_ZX_BYTE_0 = prove
 (`!b:byte. (val (word_sub (word_zx b:int32) (word 0)) = 0) <=> b = word 0`,
  GEN_TAC THEN MP_TAC (SPECL [`b:byte`; `0`] WORD_SUB_ZX_BYTE) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let EQ_WORD_SUB_ZX_BYTE_8 = prove
 (`!b:byte. (val (word_sub (word_zx b:int32) (word 8)) = 0) <=> b = word 8`,
  GEN_TAC THEN MP_TAC (SPECL [`b:byte`; `8`] WORD_SUB_ZX_BYTE) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

(* Pure recursive specification of same_rational loop and entry *)

let eq_same_rational_loop_spec = new_recursive_definition num_RECURSION
 `(eq_same_rational_loop_spec 0 (df:int32->int32) (eqv:int64) (bubble_en:int32)
                              (uf:int64) (cap_uf:int64) (uf_fn:int32->int32)
                              (kind_fn:int32->byte) (flags_fn:int32->byte)
                              (nargs_fn:int32->int32) (args_fn:int32->int32)
                              (val_fn:int32->int64) (argv_fn:int32->int32)
                              (capwork:int64) (fuel_en:int32) (mask:int64) (gen:int32)
                              (ps:(int32#int32)list) (pkey_fn:int64->int64)
                              (pgen_fn:int64->int32) (fuel:int64) =
     (word 0xfffffffffffffffe:int64, pkey_fn, pgen_fn, fuel)) /\
  (eq_same_rational_loop_spec (SUC nsteps) df eqv bubble_en uf cap_uf uf_fn
                              kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                              capwork fuel_en mask gen ps pkey_fn pgen_fn fuel =
     match ps with
     | [] -> (word 1:int64, pkey_fn, pgen_fn, fuel)
     | CONS p rest ->
         if ~(fuel_en = word 0) /\ fuel = word 0 then
           (word 0xfffffffffffffffe:int64, pkey_fn, pgen_fn, fuel)
         else
           let fuel1 = if ~(fuel_en = word 0) then word_sub fuel (word 1) else fuel in
           let x = df (FST p) in
           let y = df (SND p) in
           if x = y then
             eq_same_rational_loop_spec nsteps df eqv bubble_en uf cap_uf uf_fn
               kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
               capwork fuel_en mask gen rest pkey_fn pgen_fn fuel1
           else if ~(eqv = word 0) /\ ~(bubble_en = word 0) /\
                   eq_cc_equiv_spec bubble_en uf cap_uf uf_fn x y then
             eq_same_rational_loop_spec nsteps df eqv bubble_en uf cap_uf uf_fn
               kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
               capwork fuel_en mask gen rest pkey_fn pgen_fn fuel1
           else if ~(word_and (word_or (flags_fn x) (flags_fn y)) (word 16:byte) = word 0) then
             (word 0xfffffffffffffff9:int64, pkey_fn, pgen_fn, fuel1)
           else if ~(kind_fn x = kind_fn y) \/
                   (~(kind_fn x = word 0) /\ ~(kind_fn x = word 8)) \/
                   ~(val_fn x = val_fn y) \/ ~(nargs_fn x = nargs_fn y) then
             (word 0:int64, pkey_fn, pgen_fn, fuel1)
           else
             let pa = eq_pairs_add_spec mask pkey_fn pgen_fn gen x y in
             let pa_rc = FST pa in
             let pkey1 = FST (SND pa) in
             let pgen1 = SND (SND pa) in
             if ival pa_rc < &0 then
               (pa_rc, pkey1, pgen1, fuel1)
             else if pa_rc = word 0 then
               eq_same_rational_loop_spec nsteps df eqv bubble_en uf cap_uf uf_fn
                 kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                 capwork fuel_en mask gen rest pkey1 pgen1 fuel1
             else if nargs_fn x = word 0 then
               eq_same_rational_loop_spec nsteps df eqv bubble_en uf cap_uf uf_fn
                 kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                 capwork fuel_en mask gen rest pkey1 pgen1 fuel1
             else if val capwork < 2 * LENGTH rest + 2 * val (nargs_fn x) then
               (word 0xfffffffffffffffd:int64, pkey1, pgen1, fuel1)
             else
               let ps1 = eq_push_child_pairs_rec (val (nargs_fn x)) argv_fn (args_fn x) (args_fn y) 0 rest in
               eq_same_rational_loop_spec nsteps df eqv bubble_en uf cap_uf uf_fn
                 kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                 capwork fuel_en mask gen ps1 pkey1 pgen1 fuel1)`;;

let eq_same_rational_loop_halts = new_recursive_definition num_RECURSION
 `(eq_same_rational_loop_halts 0 (df:int32->int32) (eqv:int64) (bubble_en:int32)
                               (uf:int64) (cap_uf:int64) (uf_fn:int32->int32)
                               (kind_fn:int32->byte) (flags_fn:int32->byte)
                               (nargs_fn:int32->int32) (args_fn:int32->int32)
                               (val_fn:int32->int64) (argv_fn:int32->int32)
                               (capwork:int64) (fuel_en:int32) (mask:int64) (gen:int32)
                               (ps:(int32#int32)list) (pkey_fn:int64->int64)
                               (pgen_fn:int64->int32) (fuel:int64) <=> F) /\
  (eq_same_rational_loop_halts (SUC nsteps) df eqv bubble_en uf cap_uf uf_fn
                               kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                               capwork fuel_en mask gen ps pkey_fn pgen_fn fuel <=>
     match ps with
     | [] -> T
     | CONS p rest ->
         if ~(fuel_en = word 0) /\ fuel = word 0 then T
         else
           let fuel1 = if ~(fuel_en = word 0) then word_sub fuel (word 1) else fuel in
           let x = df (FST p) in
           let y = df (SND p) in
           if x = y then
             eq_same_rational_loop_halts nsteps df eqv bubble_en uf cap_uf uf_fn
               kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
               capwork fuel_en mask gen rest pkey_fn pgen_fn fuel1
           else if ~(eqv = word 0) /\ ~(bubble_en = word 0) /\
                   eq_cc_equiv_spec bubble_en uf cap_uf uf_fn x y then
             eq_same_rational_loop_halts nsteps df eqv bubble_en uf cap_uf uf_fn
               kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
               capwork fuel_en mask gen rest pkey_fn pgen_fn fuel1
           else if ~(word_and (word_or (flags_fn x) (flags_fn y)) (word 16:byte) = word 0) then T
           else if ~(kind_fn x = kind_fn y) \/
                   (~(kind_fn x = word 0) /\ ~(kind_fn x = word 8)) \/
                   ~(val_fn x = val_fn y) \/ ~(nargs_fn x = nargs_fn y) then T
           else
             let pa = eq_pairs_add_spec mask pkey_fn pgen_fn gen x y in
             let pa_rc = FST pa in
             let pkey1 = FST (SND pa) in
             let pgen1 = SND (SND pa) in
             if ival pa_rc < &0 then T
             else if pa_rc = word 0 then
               eq_same_rational_loop_halts nsteps df eqv bubble_en uf cap_uf uf_fn
                 kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                 capwork fuel_en mask gen rest pkey1 pgen1 fuel1
             else if nargs_fn x = word 0 then
               eq_same_rational_loop_halts nsteps df eqv bubble_en uf cap_uf uf_fn
                 kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                 capwork fuel_en mask gen rest pkey1 pgen1 fuel1
             else if val capwork < 2 * LENGTH rest + 2 * val (nargs_fn x) then T
             else
               let ps1 = eq_push_child_pairs_rec (val (nargs_fn x)) argv_fn (args_fn x) (args_fn y) 0 rest in
               eq_same_rational_loop_halts nsteps df eqv bubble_en uf cap_uf uf_fn
                 kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                 capwork fuel_en mask gen ps1 pkey1 pgen1 fuel1)`;;

let eq_same_rational_spec = new_definition
 `eq_same_rational_spec nsteps df eqv bubble_en uf cap_uf uf_fn
                        kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                        capwork fuel_en mask gen pkey_fn pgen_fn fuel a b =
    if val capwork < 2 then
      (word 0xfffffffffffffffd:int64, gen, pkey_fn, pgen_fn, fuel)
    else
      let gen1 = eq_pairs_begin_gen gen in
      let pgen0 = eq_pairs_begin_pgen gen mask pgen_fn in
      let r = eq_same_rational_loop_spec nsteps df eqv bubble_en uf cap_uf uf_fn
                kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                capwork fuel_en mask gen1 [a, b] pkey_fn pgen0 fuel in
      (FST r, gen1, FST (SND r), FST (SND (SND r)), SND (SND (SND r)))`;;

let eq_same_rational_halts = new_definition
 `eq_same_rational_halts nsteps df eqv bubble_en uf cap_uf uf_fn
                         kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                         capwork fuel_en mask gen pkey_fn pgen_fn fuel a b <=>
    if val capwork < 2 then T
    else
      let gen1 = eq_pairs_begin_gen gen in
      let pgen0 = eq_pairs_begin_pgen gen mask pgen_fn in
      eq_same_rational_loop_halts nsteps df eqv bubble_en uf cap_uf uf_fn
        kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capwork fuel_en mask gen1 [a, b] pkey_fn pgen0 fuel`;;

(* Algebraic soundness: identical deref or bubble-equivalent terms return TC_TRUE immediately *)
let EQ_SAME_RATIONAL_REFL_SPEC = prove
 (`!nsteps df eqv bubble_en uf cap_uf uf_fn kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    capwork fuel_en mask gen pkey_fn pgen_fn fuel a.
     2 <= val capwork /\ (fuel_en = word 0 \/ ~(fuel = word 0))
     ==> FST (eq_same_rational_spec (SUC (SUC nsteps)) df eqv bubble_en uf cap_uf uf_fn
                kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                capwork fuel_en mask gen pkey_fn pgen_fn fuel a a) = word 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[eq_same_rational_spec; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(val (capwork:int64) < 2)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(~(fuel_en:int32 = word 0) /\ fuel:int64 = word 0)` ASSUME_TAC THENL
  [ASM_MESON_TAC[]; ASM_REWRITE_TAC[eq_same_rational_loop_spec; LET_DEF; LET_END_DEF; FST; SND]]);;

let eq_same_write_frame_raw = new_definition
 `eq_same_write_frame_raw (stackpointer:int64) (vm:int64) (work:int64) (pairs:int64)
                          (capwork:int64) (mask:int64) =
    (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11;
                RBX; RBP; R12; R13; R14; R15] ,,
     MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes (word_sub stackpointer (word 112), 112);
                memory :> bytes (work, 4 * val capwork);
                memory :> bytes (pairs, 16 * (val mask + 1))] ,,
     MAYCHANGE [memory :> bytes64 (word_add vm (word 144))] ,,
     MAYCHANGE [memory :> bytes32 (word_add vm (word 172))] ,,
     MAYCHANGE [events])`;;

let eq_same_write_frame = new_definition
 `eq_same_write_frame (stackpointer:int64) (vm:int64) (work:int64) (pairs:int64)
                      (capwork:int64) (mask:int64) =
    (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
     MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes (word_sub stackpointer (word 112), 112);
                memory :> bytes (work, 4 * val capwork);
                memory :> bytes (pairs, 16 * (val mask + 1))] ,,
     MAYCHANGE [memory :> bytes64 (word_add vm (word 144))] ,,
     MAYCHANGE [memory :> bytes32 (word_add vm (word 172))] ,,
     MAYCHANGE [events])`;;

let eq_same_nonoverlap = new_definition
 `eq_same_nonoverlap (pc:num) (vm:int64) (eqv:int64) (nodes:int64) (argv:int64)
                     (bind_p:int64) (env_p:int64) (work:int64) (pairs:int64) (uf:int64)
                     (nnodes:int32) (nargv:num) (capbind:int32) (capenv:int32)
                     (capwork:int64) (mask:int64) (cap_uf:int64) (stackpointer:int64) <=>
    let code_r = (word pc, 5475) in
    let sp_r = (word_sub stackpointer (word 112), 120) in
    let vm_r = (vm, 232) in
    let eqv_r = (eqv, 96) in
    let nodes_r = (nodes, 40 * val nnodes) in
    let argv_r = (argv, 4 * nargv) in
    let bind_r = (bind_p, 4 * val capbind) in
    let env_r = (env_p, 4 * val capenv) in
    let work_r = (work, 4 * val capwork) in
    let pairs_r = (pairs, 16 * (val mask + 1)) in
    let uf_r = (uf, 4 * val cap_uf) in
    nonoverlapping code_r sp_r /\ nonoverlapping code_r vm_r /\
    nonoverlapping code_r work_r /\ nonoverlapping code_r pairs_r /\
    nonoverlapping sp_r vm_r /\ nonoverlapping sp_r nodes_r /\ nonoverlapping sp_r argv_r /\
    nonoverlapping sp_r bind_r /\ nonoverlapping sp_r env_r /\
    nonoverlapping sp_r work_r /\ nonoverlapping sp_r pairs_r /\
    nonoverlapping vm_r nodes_r /\ nonoverlapping vm_r argv_r /\
    nonoverlapping vm_r bind_r /\ nonoverlapping vm_r env_r /\
    nonoverlapping vm_r work_r /\ nonoverlapping vm_r pairs_r /\
    nonoverlapping nodes_r work_r /\ nonoverlapping nodes_r pairs_r /\
    nonoverlapping argv_r work_r /\ nonoverlapping argv_r pairs_r /\
    nonoverlapping bind_r work_r /\ nonoverlapping bind_r pairs_r /\
    nonoverlapping env_r work_r /\ nonoverlapping env_r pairs_r /\
    nonoverlapping work_r pairs_r /\
    (~(eqv = word 0) ==>
       nonoverlapping sp_r eqv_r /\ nonoverlapping vm_r eqv_r /\
       nonoverlapping work_r eqv_r /\ nonoverlapping pairs_r eqv_r /\
       nonoverlapping sp_r uf_r /\ nonoverlapping vm_r uf_r /\
       nonoverlapping work_r uf_r /\ nonoverlapping pairs_r uf_r)`;;

let TCALC_X86_EQ_SAME_RATIONAL_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x0991)) tcalc_x86_eq_same_rational_mc /\
            read RIP s = word (pc + 0x0b52) /\
            read RSP s = word_sub stackpointer (word 56) /\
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
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_sr = pc + 0x0991` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x1c1)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 449 = pc + 2898`]; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY SAFE_MONOTONE_MAYCHANGE_TAC);;

(* Child-pair push inner loop [0x0b01 .. 0x0b22) *)
let TCALC_X86_EQ_SAME_PUSH_LOOP = prove
 (`!rem_n pc vm eqv argv work nargv (capwork:int64) argv_fn (nargs:int32) ax_v ay k ps stackpointer.
     k + rem_n = val nargs /\ 0 < rem_n /\
     val ax_v + val nargs <= nargv /\ val ay + val nargs <= nargv /\ nargv < 2 EXP 32 /\
     2 * LENGTH ps + 2 * rem_n <= val capwork /\ 4 * val capwork <= 2 EXP 64 /\
     nonoverlapping (word pc, 5475) (work, 4 * val capwork) /\
     nonoverlapping (argv, 4 * nargv) (work, 4 * val capwork) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (work, 4 * val capwork)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0991)) tcalc_x86_eq_same_rational_mc /\
                read RIP s = word (pc + 0x0b01) /\
                read RSP s = word_sub stackpointer (word 56) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read RCX s = word_zx nargs /\
                read R10 s = word_zx ax_v /\ read R11 s = word_zx ay /\
                read RDX s = argv /\ read RSI s = work /\
                read RDI s = word k /\ read R14 s = word (2 * LENGTH ps) /\
                (!j:int32. val j < nargv ==> read (memory :> bytes32 (word_add argv (word (4 * val j)))) s = argv_fn j) /\
                eq_work_pairs_mem work ps s)
           (\s. let ps' = eq_push_child_pairs_rec rem_n argv_fn ax_v ay k ps in
                read RIP s = word (pc + 0x09d3) /\
                read RSP s = word_sub stackpointer (word 56) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R14 s = word (2 * LENGTH ps') /\
                eq_work_pairs_mem work ps' s)
           (MAYCHANGE [RIP; RAX; RDI; R14] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (work, 4 * val capwork)] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[LT_REFL] THEN
  REWRITE_TAC[eq_push_child_pairs_rec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ABBREV_TAC `ix:int32 = word (val (ax_v:int32) + k)` THEN
  ABBREV_TAC `iy:int32 = word (val (ay:int32) + k)` THEN
  ABBREV_TAC `cx_v:int32 = (argv_fn:int32->int32) (ix:int32)` THEN
  ABBREV_TAC `cy:int32 = (argv_fn:int32->int32) (iy:int32)` THEN
  ABBREV_TAC `ps1 = CONS (cx_v:int32, cy:int32) ps` THEN
  SUBGOAL_THEN `val (ix:int32) = val ax_v + k /\ val ix < nargv /\
                val (iy:int32) = val ay + k /\ val iy < nargv /\
                val (word k:int32) = k /\ val (word (SUC k):int32) = SUC k /\
                val (word (2 * LENGTH (ps:(int32#int32)list)):int64) = 2 * LENGTH ps /\
                word_subword (word_add (word_zx ax_v:int64) (word k)) (0, 32):int32 = ix /\
                word_subword (word_add (word_zx ay:int64) (word k)) (0, 32):int32 = iy /\
                word_zx (word_add (word k:int32) (word 1)):int64 = word (SUC k) /\
                word_add (word (2 * LENGTH ps):int64) (word 2) = word (2 * LENGTH ps1) /\
                word_add (word_add work (word (4 * (2 * LENGTH ps)))) (word 4) =
                  word_add work (word (8 * LENGTH ps + 4)) /\
                4 * (2 * LENGTH ps) = 8 * LENGTH ps`
    STRIP_ASSUME_TAC THENL [
    MP_TAC (ISPEC `capwork:int64` VAL_BOUND) THEN MP_TAC (ISPEC `nargs:int32` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64; DIMINDEX_32] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `val (ix:int32) = val (ax_v:int32) + k /\ val (iy:int32) = val (ay:int32) + k` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL [EXPAND_TAC "ix"; EXPAND_TAC "iy"] THEN
     REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY (ASM_ARITH_TAC THEN NO_TAC) THENL [
      REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      EXPAND_TAC "ix" THEN REWRITE_TAC[GSYM VAL_EQ; WORD_SUBWORD_ZX32; VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD_ZX_32_64; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
      SUBGOAL_THEN `k MOD 2 EXP 64 = k /\ (val (ax_v:int32) + k) MOD 2 EXP 64 = val ax_v + k /\ (val ax_v + k) MOD 2 EXP 32 = val ax_v + k`
        (fun th -> REWRITE_TAC[th]) THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      EXPAND_TAC "iy" THEN REWRITE_TAC[GSYM VAL_EQ; WORD_SUBWORD_ZX32; VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD_ZX_32_64; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
      SUBGOAL_THEN `k MOD 2 EXP 64 = k /\ (val (ay:int32) + k) MOD 2 EXP 64 = val ay + k /\ (val ay + k) MOD 2 EXP 32 = val ay + k`
        (fun th -> REWRITE_TAC[th]) THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_32_64; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32; DIMINDEX_64; ADD1] THEN
      SUBGOAL_THEN `k MOD 2 EXP 32 = k /\ 1 MOD 2 EXP 32 = 1 /\ (k + 1) MOD 2 EXP 32 = k + 1 /\ (k + 1) MOD 2 EXP 64 = k + 1`
        (fun th -> REWRITE_TAC[th]) THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      EXPAND_TAC "ps1" THEN REWRITE_TAC[LENGTH; ARITH_RULE `2 * SUC n = 2 * n + 2`; WORD_ADD];
      REWRITE_TAC[ARITH_RULE `4 * (2 * n) = 8 * n`; EQ_WORD_ADD_4_MUL_8]
    ]; ALL_TAC
  ] THEN
  ASM_CASES_TAC `rem_n = 0` THENL [
    (* Final iteration: SUC k = val nargs -> jb not taken -> jmp 0x09d3 *)
    SUBGOAL_THEN `SUC k = val (nargs:int32)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[eq_push_child_pairs_rec] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (fun th ->
      if is_forall (concl th) && can (find_term ((=) `argv_fn:int32->int32`)) (concl th) then
        ASSUME_TAC (MP (SPEC `ix:int32` th) (ASSUME `val (ix:int32) < nargv`)) THEN
        ASSUME_TAC (MP (SPEC `iy:int32` th) (ASSUME `val (iy:int32) < nargv`))
      else fail()) THEN
    ABBREV_TAC `pc_sr = pc + 0x0991` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x170)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 368 = pc + 2817`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--10) THEN
    RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; CMP32_CF_EQ; LT_REFL] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC [11] THEN
    ENSURES_FINAL_STATE_TAC THEN
    RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64]) THEN
    ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64] THEN
    SUBGOAL_THEN
      `nonoverlapping (word_add work (word (8 * LENGTH (ps:(int32#int32)list))), 4)
                      (word_add work (word (8 * LENGTH ps + 4)), 4)` ASSUME_TAC THENL
    [REWRITE_TAC[ARITH_RULE `8 * n = 4 * (2 * n)`; ARITH_RULE `8 * n + 4 = 4 * (2 * n + 1)`] THEN
     MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capwork:int64)` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN
    TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (EXPAND_TAC "ps1" THEN MATCH_MP_TAC EQ_WORK_PAIRS_PUSH THEN
      REPEAT CONJ_TAC THENL [
        REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        FIRST_ASSUM (MP_TAC o SPEC `i:num` o REWRITE_RULE[eq_work_pairs_mem] o
          check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        SUBGOAL_THEN
          `nonoverlapping (word_add work (word (8 * i)), 4) (word_add work (word (8 * LENGTH (ps:(int32#int32)list))), 4) /\
           nonoverlapping (word_add work (word (8 * i)), 4) (word_add work (word (8 * LENGTH ps + 4)), 4) /\
           nonoverlapping (word_add work (word (8 * i + 4)), 4) (word_add work (word (8 * LENGTH ps)), 4) /\
           nonoverlapping (word_add work (word (8 * i + 4)), 4) (word_add work (word (8 * LENGTH ps + 4)), 4)`
          STRIP_ASSUME_TAC THENL
        [REWRITE_TAC[ARITH_RULE `8 * x = 4 * (2 * x)`; ARITH_RULE `8 * x + 4 = 4 * (2 * x + 1)`] THEN
         REPEAT CONJ_TAC THEN MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capwork:int64)` THEN ASM_ARITH_TAC; ALL_TAC] THEN
        CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]
      ] THEN NO_TAC) THEN
    SAFE_MONOTONE_MAYCHANGE_TAC;
    (* More iterations: rem > 0, SUC k < val nargs -> jb taken -> recurse *)
    SUBGOAL_THEN `SUC k < val (nargs:int32)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x0b01`
     `\s. bytes_loaded s (word (pc + 0x0991)) tcalc_x86_eq_same_rational_mc /\
          read RSP s = word_sub stackpointer (word 56) /\
          read RBX s = vm /\ read RBP s = eqv /\
          read RCX s = word_zx nargs /\
          read R10 s = word_zx ax_v /\ read R11 s = word_zx ay /\
          read RDX s = argv /\ read RSI s = work /\
          read RDI s = word (SUC k) /\ read R14 s = word (2 * LENGTH ps1) /\
          (!j:int32. val j < nargv ==> read (memory :> bytes32 (word_add argv (word (4 * val j)))) s = argv_fn j) /\
          eq_work_pairs_mem work ps1 s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (fun th ->
        if is_forall (concl th) && can (find_term ((=) `argv_fn:int32->int32`)) (concl th) then
          ASSUME_TAC (MP (SPEC `ix:int32` th) (ASSUME `val (ix:int32) < nargv`)) THEN
          ASSUME_TAC (MP (SPEC `iy:int32` th) (ASSUME `val (iy:int32) < nargv`))
        else fail()) THEN
      ABBREV_TAC `pc_sr = pc + 0x0991` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x170)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 368 = pc + 2817`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--10) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; CMP32_CF_EQ] THEN
      ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64]) THEN
      ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64] THEN
      SUBGOAL_THEN
        `nonoverlapping (word (pc + 0x0991), 464) (word_add work (word (8 * LENGTH (ps:(int32#int32)list))), 4) /\
         nonoverlapping (word (pc + 0x0991), 464) (word_add work (word (8 * LENGTH ps + 4)), 4) /\
         nonoverlapping (word_add work (word (8 * LENGTH ps)), 4) (word_add work (word (8 * LENGTH ps + 4)), 4)`
        STRIP_ASSUME_TAC THENL
      [REPEAT CONJ_TAC THEN TRY (NONOVERLAPPING_TAC THEN NO_TAC) THEN
       REWRITE_TAC[ARITH_RULE `8 * n = 4 * (2 * n)`; ARITH_RULE `8 * n + 4 = 4 * (2 * n + 1)`] THEN
       MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capwork:int64)` THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[bytes_loaded; tcalc_x86_eq_same_rational_mc; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN
        FIRST_ASSUM (MP_TAC o check (fun th ->
          can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes_loaded")) (concl th))) THEN
        REWRITE_TAC[bytes_loaded; tcalc_x86_eq_same_rational_mc; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[] THEN NO_TAC) THEN
      TRY (X_GEN_TAC `j:int32` THEN DISCH_TAC THEN
        SUBGOAL_THEN
          `nonoverlapping (word_add argv (word (4 * val (j:int32))), 4) (word_add work (word (8 * LENGTH (ps:(int32#int32)list))), 4) /\
           nonoverlapping (word_add argv (word (4 * val (j:int32))), 4) (word_add work (word (8 * LENGTH ps + 4)), 4)`
          STRIP_ASSUME_TAC THENL [CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (EXPAND_TAC "ps1" THEN MATCH_MP_TAC EQ_WORK_PAIRS_PUSH THEN
        REPEAT CONJ_TAC THENL [
          REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
          FIRST_ASSUM (MP_TAC o SPEC `i:num` o REWRITE_RULE[eq_work_pairs_mem] o
            check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
          SUBGOAL_THEN
            `nonoverlapping (word_add work (word (8 * i)), 4) (word_add work (word (8 * LENGTH (ps:(int32#int32)list))), 4) /\
             nonoverlapping (word_add work (word (8 * i)), 4) (word_add work (word (8 * LENGTH ps + 4)), 4) /\
             nonoverlapping (word_add work (word (8 * i + 4)), 4) (word_add work (word (8 * LENGTH ps)), 4) /\
             nonoverlapping (word_add work (word (8 * i + 4)), 4) (word_add work (word (8 * LENGTH ps + 4)), 4)`
            STRIP_ASSUME_TAC THENL
          [REWRITE_TAC[ARITH_RULE `8 * x = 4 * (2 * x)`; ARITH_RULE `8 * x + 4 = 4 * (2 * x + 1)`] THEN
           REPEAT CONJ_TAC THEN MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capwork:int64)` THEN ASM_ARITH_TAC; ALL_TAC] THEN
          CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[]
        ] THEN NO_TAC) THEN
      SAFE_MONOTONE_MAYCHANGE_TAC;
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`pc:num`; `vm:int64`; `eqv:int64`; `argv:int64`; `work:int64`; `nargv:num`; `capwork:int64`;
         `argv_fn:int32->int32`; `nargs:int32`; `ax_v:int32`; `ay:int32`; `SUC k`; `ps1:(int32#int32)list`;
         `stackpointer:int64`]) THEN
      ANTS_TAC THENL [EXPAND_TAC "ps1" THEN ASM_REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC; IH_ENSURES_TAC]
    ]
  ]);;

(* Main coinductive work-stack loop [0x09d3 .. 0x0b52) *)
let TCALC_X86_EQ_SAME_RATIONAL_LOOP = prove
 (`!nsteps pc vm eqv nodes argv bind_p env_p work pairs uf
    nnodes nargv capbind capenv capwork mask cap_uf fuel_en gen bubble_en
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn bind_fn env_fn uf_fn
    ps pkey_fn pgen_fn fuel stackpointer.
     let df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn in
     nargv < 2 EXP 32 /\ 4 * val capwork <= 2 EXP 64 /\ 16 * (val mask + 1) <= 2 EXP 64 /\
     4 * val cap_uf <= 2 EXP 64 /\ 2 * LENGTH ps <= val capwork /\
     ALL (\p:int32#int32. val (FST p) < val nnodes /\ val (SND p) < val nnodes) ps /\
     (!u:int32. val u < val nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
     (!j:int32. val j < nargv ==> val (argv_fn j) < val nnodes) /\
     (!i. i < val capbind /\ ~(bind_fn i = word 0) ==> val (bind_fn i) < val nnodes) /\
     (!i. i < val capenv /\ ~(env_fn i = word 0) ==> val (env_fn i) < val nnodes) /\
     (!u:int32. val u < val nnodes ==> val (df u) < val nnodes) /\
     eq_same_nonoverlap pc vm eqv nodes argv bind_p env_p work pairs uf
       nnodes nargv capbind capenv capwork mask cap_uf stackpointer /\
     eq_same_rational_loop_halts nsteps df eqv bubble_en uf cap_uf uf_fn
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       capwork fuel_en mask gen ps pkey_fn pgen_fn fuel
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x09d3) /\
                read RSP s = word_sub stackpointer (word 56) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R14 s = word (2 * LENGTH ps) /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_work_pairs_mem work ps s /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                (~(eqv = word 0) ==>
                   read (memory :> bytes64 eqv) s = uf /\
                   read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                   read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                   eq_uf_mem uf cap_uf uf_fn s))
           (\s. let res = eq_same_rational_loop_spec nsteps df eqv bubble_en uf cap_uf uf_fn
                            kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                            capwork fuel_en mask gen ps pkey_fn pgen_fn fuel in
                read RIP s = word (pc + 0x0b52) /\
                read RSP s = word_sub stackpointer (word 56) /\
                read RAX s = FST res /\
                read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND res)) /\
                eq_pairs_mem pairs mask (FST (SND res)) (FST (SND (SND res))) s)
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 112), 56);
                       memory :> bytes (work, 4 * val capwork);
                       memory :> bytes (pairs, 16 * (val mask + 1))] ,,
            MAYCHANGE [memory :> bytes64 (word_add vm (word 144))] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_same_rational_loop_halts; eq_same_rational_loop_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  ABBREV_TAC `df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn` THEN
  POP_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `h:int32#int32` (X_CHOOSE_THEN `t:(int32#int32)list` SUBST_ALL_TAC))
    (ISPEC `ps:(int32#int32)list` list_CASES) THENL [
    (* ps = [] -> TC_TRUE *)
    ASM_REWRITE_TAC[LENGTH; MULT_CLAUSES] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
    ABBREV_TAC `pc_sr = pc + 0x0991` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x042)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 66 = pc + 2515`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN
    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
    (* ps = CONS (a0, b0) rest *)
    X_CHOOSE_THEN `x':int32` (X_CHOOSE_THEN `y':int32` SUBST_ALL_TAC) (ISPEC `h:int32#int32` PAIR_SURJECTIVE) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ALL; LENGTH; FST; SND]) THEN
    REWRITE_TAC[LENGTH; FST; SND] THEN
    ABBREV_TAC `fuel1:int64 = (if ~(fuel_en:int32 = word 0) then word_sub (fuel:int64) (word 1) else fuel)` THEN
    POP_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h) THEN
    SUBGOAL_THEN `~(word (2 * SUC (LENGTH (t:(int32#int32)list))):int64 = word 0) /\
                  word_sub (word (2 * SUC (LENGTH t)):int64) (word 2) = word (2 * LENGTH t) /\
                  val (word (2 * LENGTH t):int64) = 2 * LENGTH t /\
                  4 * (2 * LENGTH t) = 8 * LENGTH t /\
                  word_add (word_add work (word (8 * LENGTH t))) (word 4) = word_add work (word (8 * LENGTH t + 4))`
      STRIP_ASSUME_TAC THENL [
      MP_TAC (ISPEC `capwork:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN DISCH_TAC THEN
      REPEAT CONJ_TAC THENL [
        REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_0; DIMINDEX_64] THEN
        SUBGOAL_THEN `(2 * SUC (LENGTH (t:(int32#int32)list))) MOD 2 EXP 64 = 2 * SUC (LENGTH t)`
          (fun th -> REWRITE_TAC[th]) THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ARITH_TAC];
        REWRITE_TAC[ARITH_RULE `2 * SUC n = 2 * n + 2`; WORD_ADD] THEN CONV_TAC WORD_RULE;
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
        ARITH_TAC;
        REWRITE_TAC[EQ_WORD_ADD_4_MUL_8]
      ]; ALL_TAC
    ] THEN
    (* Step 1: call .Leq_fuel_tick -> 0x09e4 *)
    ASM_CASES_TAC `~(fuel_en:int32 = word 0) /\ fuel:int64 = word 0` THENL [
      (* Budget exhausted -> TC_BUDGET = -2 *)
      ASM_REWRITE_TAC[] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x09e4`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 56) /\
            read RAX s = word 0 /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
            eq_pairs_mem pairs mask pkey_fn pgen_fn s` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x0000`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 64) /\
              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x09e4) /\
              read RDI s = vm /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
              eq_pairs_mem pairs mask pkey_fn pgen_fn s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          ABBREV_TAC `pc_sr = pc + 0x0991` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x042)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 66 = pc + 2515`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (3--4) THEN
          ENSURES_FINAL_STATE_TAC THEN
          RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN
          REWRITE_TAC (stack_frame_rews `112`) THEN
          ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 83 = pc + 2532`] THEN NO_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `112`;
          MP_TAC (SPECL [`pc:num`; `vm:int64`; `fuel_en:int32`; `fuel:int64`;
                         `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x09e4):int64`]
                        TCALC_X86_EQ_FUEL_TICK_CORRECT) THEN
          ANTS_TAC THENL
          [RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
           CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ADD_0] THEN
            MATCH_MP_TAC (REWRITE_RULE[ADD_CLAUSES] BYTES_LOADED_EQ_FUEL_TICK) THEN ASM_REWRITE_TAC[];
            REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
            NORM_STACK_ASSUMS_TAC THEN
            RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
            ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN REPEAT STRIP_TAC THEN
            PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
          ]
        ];
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
        ABBREV_TAC `pc_sr = pc + 0x0991` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x053)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 83 = pc + 2532`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (3--4) THEN
        ENSURES_FINAL_STATE_TAC THEN
        REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[]
      ];
      (* Fuel available: tick fuel -> pop (x_raw, y_raw) -> deref x, deref y -> 0x0a16 *)
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `x:int32 = df (x':int32)` THEN
      POP_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h) THEN
      ABBREV_TAC `y:int32 = df (y':int32)` THEN
      POP_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h) THEN
      SUBGOAL_THEN `val (x:int32) < val (nnodes:int32) /\ val (y:int32) < val nnodes` STRIP_ASSUME_TAC THENL
      [MAP_EVERY EXPAND_TAC ["x"; "y"] THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x0a16`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 56) /\
            read RBX s = vm /\ read RBP s = eqv /\
            read R12 s = word_zx x /\ read R13 s = word_zx y /\
            read R14 s = word (2 * LENGTH t) /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
            eq_work_pairs_mem work t s /\
            eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
            (~(eqv = word 0) ==>
               read (memory :> bytes64 eqv) s = uf /\
               read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
               read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
               eq_uf_mem uf cap_uf uf_fn s)` THEN
      CONJ_TAC THENL [
        (* Sequence: fuel_tick -> 0x09e4 -> deref(x') -> 0x0a05 -> deref(y') -> 0x0a13 -> mov -> 0x0a16 *)
        ENSURES_SEQUENCE_TAC `pc + 0x0a05`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 56) /\
              read RBX s = vm /\ read RBP s = eqv /\
              read RAX s = word_zx x /\ read R15 s = word_zx y' /\
              read R14 s = word (2 * LENGTH t) /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
              eq_work_pairs_mem work t s /\
              eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
              (~(eqv = word 0) ==>
                 read (memory :> bytes64 eqv) s = uf /\
                 read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                 read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                 eq_uf_mem uf cap_uf uf_fn s)` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x09e4`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 56) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read RAX s = word 1 /\
                read R14 s = word (2 * SUC (LENGTH t)) /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_work_pairs_mem work (CONS (x', y') t) s /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                (~(eqv = word 0) ==>
                   read (memory :> bytes64 eqv) s = uf /\
                   read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                   read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                   eq_uf_mem uf cap_uf uf_fn s)` THEN
          CONJ_TAC THENL [
            ENSURES_SEQUENCE_TAC `pc + 0x0000`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 64) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x09e4) /\
                  read RDI s = vm /\ read RBX s = vm /\ read RBP s = eqv /\
                  read R14 s = word (2 * SUC (LENGTH t)) /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                  eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                  eq_work_pairs_mem work (CONS (x', y') t) s /\
                  eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                  (~(eqv = word 0) ==>
                     read (memory :> bytes64 eqv) s = uf /\
                     read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                     read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                     eq_uf_mem uf cap_uf uf_fn s)` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
              RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              ABBREV_TAC `pc_sr = pc + 0x0991` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x042)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 66 = pc + 2515`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (3--4) THEN
              ENSURES_FINAL_STATE_TAC THEN
              RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN
              REWRITE_TAC (stack_frame_rews `112`) THEN
              ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 83 = pc + 2532`] THEN NO_TAC) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_work_pairs_mem; eq_pairs_mem; eq_uf_mem; LET_DEF; LET_END_DEF] THEN
                   REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `112`;
              MP_TAC (SPECL [`pc:num`; `vm:int64`; `fuel_en:int32`; `fuel:int64`;
                             `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x09e4):int64`]
                            TCALC_X86_EQ_FUEL_TICK_CORRECT) THEN
              ANTS_TAC THENL
              [RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
               CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ADD_0] THEN
                MATCH_MP_TAC (REWRITE_RULE[ADD_CLAUSES] BYTES_LOADED_EQ_FUEL_TICK) THEN ASM_REWRITE_TAC[];
                REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                NORM_STACK_ASSUMS_TAC THEN
                RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                SUBGOAL_THEN `(if ~(fuel_en:int32 = word 0) /\ ~(fuel:int64 = word 0) then word_sub fuel (word 1) else fuel) = fuel1`
                  (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
                [EXPAND_TAC "fuel1" THEN ASM_MESON_TAC[]; ALL_TAC] THEN
                ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_work_pairs_mem; eq_pairs_mem; eq_uf_mem; LET_DEF; LET_END_DEF] THEN
                REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
              ]
            ];
            (* 0x09e4 -> pop pair -> call deref(x') -> 0x0a05 *)
            ENSURES_SEQUENCE_TAC `pc + 0x0028`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 64) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x0a05) /\
                  read RDI s = vm /\ read ESI s = x' /\
                  read RBX s = vm /\ read RBP s = eqv /\
                  read R15 s = word_zx y' /\ read R14 s = word (2 * LENGTH t) /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                  eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                  eq_work_pairs_mem work t s /\
                  eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                  (~(eqv = word 0) ==>
                     read (memory :> bytes64 eqv) s = uf /\
                     read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                     read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                     eq_uf_mem uf cap_uf uf_fn s)` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
              FIRST_ASSUM (fun th ->
                if can (find_term ((=) `eq_work_pairs_mem`)) (concl th) then
                  STRIP_ASSUME_TAC (MATCH_MP EQ_WORK_PAIRS_TOP_POP th)
                else fail()) THEN
              RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              ABBREV_TAC `pc_sr = pc + 0x0991` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x053)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 83 = pc + 2532`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (3--8) THEN
              ENSURES_FINAL_STATE_TAC THEN
              ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
              RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN
              REWRITE_TAC (stack_frame_rews `112`) THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 116 = pc + 2565`] THEN NO_TAC) THEN
              TRY (PRESERVE_REG32_TAC ESI THEN REFL_TAC) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_work_pairs_mem; eq_pairs_mem; eq_uf_mem; LET_DEF; LET_END_DEF] THEN
                   REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `112`;
              MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                             `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                             `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                             `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                             `bind_fn:num->int32`; `env_fn:num->int32`; `x':int32`;
                             `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x0a05):int64`]
                            TCALC_X86_EQ_DEREF_CORRECT) THEN
              ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                MATCH_MP_TAC BYTES_LOADED_EQ_DEREF THEN ASM_REWRITE_TAC[];
                REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
                SUBGOAL_THEN `read memory s1 = read memory s0`
                  (fun th -> ASSUME_TAC th THEN
                    PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_bind_env_mem; eq_work_pairs_mem;
                                     eq_pairs_mem; eq_uf_mem; READ_COMPONENT_COMPOSE] THEN
                    PURE_REWRITE_TAC[th] THEN
                    PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;
                                     GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_bind_env_mem;
                                     GSYM eq_work_pairs_mem; GSYM eq_pairs_mem; GSYM eq_uf_mem]) THENL
                [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]]
              ]
            ]
          ];
          (* 0x0a05 -> call deref(y') -> 0x0a13 -> mov -> 0x0a16 *)
          ENSURES_SEQUENCE_TAC `pc + 0x0a13`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 56) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = word_zx x /\ read RAX s = word_zx y /\
                read R14 s = word (2 * LENGTH t) /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_work_pairs_mem work t s /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                (~(eqv = word 0) ==>
                   read (memory :> bytes64 eqv) s = uf /\
                   read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                   read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                   eq_uf_mem uf cap_uf uf_fn s)` THEN
          CONJ_TAC THENL [
            ENSURES_SEQUENCE_TAC `pc + 0x0028`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 64) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x0a13) /\
                  read RDI s = vm /\ read ESI s = y' /\
                  read RBX s = vm /\ read RBP s = eqv /\
                  read R12 s = word_zx x /\ read R14 s = word (2 * LENGTH t) /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                  eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                  eq_work_pairs_mem work t s /\
                  eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                  (~(eqv = word 0) ==>
                     read (memory :> bytes64 eqv) s = uf /\
                     read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                     read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                     eq_uf_mem uf cap_uf uf_fn s)` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
              RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              ABBREV_TAC `pc_sr = pc + 0x0991` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x074)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 116 = pc + 2565`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--4) THEN
              ENSURES_FINAL_STATE_TAC THEN
              ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
              RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN
              REWRITE_TAC (stack_frame_rews `112`) THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 130 = pc + 2579`] THEN NO_TAC) THEN
              TRY (PRESERVE_REG32_TAC ESI THEN REFL_TAC) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_work_pairs_mem; eq_pairs_mem; eq_uf_mem; LET_DEF; LET_END_DEF] THEN
                   REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `112`;
              MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                             `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                             `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                             `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                             `bind_fn:num->int32`; `env_fn:num->int32`; `y':int32`;
                             `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x0a13):int64`]
                            TCALC_X86_EQ_DEREF_CORRECT) THEN
              ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                MATCH_MP_TAC BYTES_LOADED_EQ_DEREF THEN ASM_REWRITE_TAC[];
                REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
                SUBGOAL_THEN `read memory s1 = read memory s0`
                  (fun th -> ASSUME_TAC th THEN
                    PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_bind_env_mem; eq_work_pairs_mem;
                                     eq_pairs_mem; eq_uf_mem; READ_COMPONENT_COMPOSE] THEN
                    PURE_REWRITE_TAC[th] THEN
                    PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;
                                     GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_bind_env_mem;
                                     GSYM eq_work_pairs_mem; GSYM eq_pairs_mem; GSYM eq_uf_mem]) THENL
                [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]]
              ]
            ];
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
            ABBREV_TAC `pc_sr = pc + 0x0991` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x082)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 130 = pc + 2579`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC [1] THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[]
          ]
        ];
        (* Now at 0x0a16: dispatch x = y, cc_equiv, @apply, structural check, pairs_add, push children *)
        let RECURSE_SAME_TAC ps_tm pk_tm pg_tm =
          TRY (FIRST_X_ASSUM (fun h ->
            if is_cond (concl h) && can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_same_rational_loop_halts")) (concl h)
            then MP_TAC h THEN ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC
            else fail())) THEN
          FIRST_X_ASSUM (MP_TAC o SPECL
            [`pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
             `work:int64`; `pairs:int64`; `uf:int64`;
             `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `capwork:int64`;
             `mask:int64`; `cap_uf:int64`; `fuel_en:int32`; `gen:int32`; `bubble_en:int32`;
             `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
             `val_fn:int32->int64`; `argv_fn:int32->int32`; `bind_fn:num->int32`; `env_fn:num->int32`; `uf_fn:int32->int32`;
             ps_tm; pk_tm; pg_tm; `fuel1:int64`; `stackpointer:int64`]) THEN
          ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] in
        ASM_CASES_TAC `x:int32 = y` THENL [
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x09d3`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 56) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R14 s = word (2 * LENGTH t) /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_work_pairs_mem work t s /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                (~(eqv = word 0) ==>
                   read (memory :> bytes64 eqv) s = uf /\
                   read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                   read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                   eq_uf_mem uf cap_uf uf_fn s)` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
            ABBREV_TAC `pc_sr = pc + 0x0991` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x085)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 133 = pc + 2582`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            ENSURES_FINAL_STATE_TAC THEN
            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
            RECURSE_SAME_TAC `t:(int32#int32)list` `pkey_fn:int64->int64` `pgen_fn:int64->int32` THEN
            ANTS_TAC THENL [ASM_ARITH_TAC; IH_ENSURES_TAC]
          ];
          (* x != y: check optional bubble cc_equiv, reaching either 0x09d3 or 0x0a39 *)
          ASM_REWRITE_TAC[] THEN
          ASM_CASES_TAC `~(eqv:int64 = word 0) /\ ~(bubble_en:int32 = word 0) /\ eq_cc_equiv_spec bubble_en uf cap_uf uf_fn x y` THENL [
            POP_ASSUM STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x09d3`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 56) /\
                  read RBX s = vm /\ read RBP s = eqv /\
                  read R14 s = word (2 * LENGTH t) /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                  eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                  eq_work_pairs_mem work t s /\
                  eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                  (~(eqv = word 0) ==>
                     read (memory :> bytes64 eqv) s = uf /\
                     read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                     read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                     eq_uf_mem uf cap_uf uf_fn s)` THEN
            CONJ_TAC THENL [
              ENSURES_SEQUENCE_TAC `pc + 0x0a34`
               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                    read RSP s = word_sub stackpointer (word 56) /\
                    read RBX s = vm /\ read RBP s = eqv /\
                    read RAX s = word 1 /\
                    read R14 s = word (2 * LENGTH t) /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                    eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                    eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                    eq_work_pairs_mem work t s /\
                    eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                    (~(eqv = word 0) ==>
                       read (memory :> bytes64 eqv) s = uf /\
                       read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                       read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                       eq_uf_mem uf cap_uf uf_fn s)` THEN
              CONJ_TAC THENL [
                ENSURES_SEQUENCE_TAC `pc + 0x0628`
                 `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                      read RSP s = word_sub stackpointer (word 64) /\
                      read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x0a34) /\
                      read RDI s = eqv /\ read ESI s = x /\ read EDX s = y /\
                      read RBX s = vm /\ read RBP s = eqv /\
                      read R12 s = word_zx x /\ read R13 s = word_zx y /\
                      read R14 s = word (2 * LENGTH t) /\
                      read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                      read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                      read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                      read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                      read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                      read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                      read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                      eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                      eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                      eq_work_pairs_mem work t s /\
                      eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                      read (memory :> bytes64 eqv) s = uf /\
                      read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                      read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                      eq_uf_mem uf cap_uf uf_fn s` THEN
                CONJ_TAC THENL [
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
                  RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                  SUBGOAL_THEN
                    `read (memory :> bytes64 eqv) s0 = uf /\
                     read (memory :> bytes64 (word_add eqv (word 8))) s0 = cap_uf /\
                     read (memory :> bytes32 (word_add eqv (word 44))) s0 = bubble_en /\
                     eq_uf_mem uf cap_uf uf_fn s0` STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
                  ABBREV_TAC `pc_sr = pc + 0x0991` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x085)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 133 = pc + 2582`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--2) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (3--4) THEN
                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (5--6) THEN
                  RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (7--10) THEN
                  ENSURES_FINAL_STATE_TAC THEN
                  ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                  RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN
                  REWRITE_TAC (stack_frame_rews `112`) THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                  TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN
                  TRY (EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 163 = pc + 2612`] THEN NO_TAC) THEN
                  TRY (PRESERVE_REG32_TAC ESI THEN REFL_TAC) THEN
                  TRY (PRESERVE_REG32_TAC EDX THEN REFL_TAC) THEN
                  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_work_pairs_mem; eq_pairs_mem; eq_uf_mem; LET_DEF; LET_END_DEF] THEN
                       REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  STACK_MAYCHANGE_TAC `112`;
                  MP_TAC (SPECL [`pc:num`; `eqv:int64`; `uf:int64`; `cap_uf:int64`; `bubble_en:int32`;
                                 `uf_fn:int32->int32`; `x:int32`; `y:int32`;
                                 `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x0a34):int64`;
                                 `vm:int64`; `eqv:int64`; `word_zx (x:int32):int64`; `word_zx (y:int32):int64`]
                                TCALC_X86_EQ_CC_EQUIV_CORRECT) THEN
                  ANTS_TAC THENL
                  [RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                   ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
                  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                  REPEAT CONJ_TAC THENL [
                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                    REWRITE_TAC[SOME_FLAGS] THEN
                    RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN
                    REWRITE_TAC (stack_frame_rews `112`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                    NORM_STACK_ASSUMS_TAC THEN
                    RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                    RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN
                    REWRITE_TAC (stack_frame_rews `112`) THEN
                    ASM_REWRITE_TAC[] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_work_pairs_mem; eq_pairs_mem; eq_uf_mem; LET_DEF; LET_END_DEF] THEN
                    REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
                  ]
                ];
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
                ABBREV_TAC `pc_sr = pc + 0x0991` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x0a3)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 163 = pc + 2612`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                ENSURES_FINAL_STATE_TAC THEN
                REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_SIMP_TAC[]
              ];
              RECURSE_SAME_TAC `t:(int32#int32)list` `pkey_fn:int64->int64` `pgen_fn:int64->int32` THEN
              ANTS_TAC THENL [ASM_ARITH_TAC; IH_ENSURES_TAC]
            ];
            (* Not bubble-equivalent: first reach 0x0a39 (.Lsr_no_bub), then structural & pairs_add *)
            ASM_REWRITE_TAC[] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x0a39`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 56) /\
                  read RBX s = vm /\ read RBP s = eqv /\
                  read R12 s = word_zx x /\ read R13 s = word_zx y /\
                  read R14 s = word (2 * LENGTH t) /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                  eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                  eq_work_pairs_mem work t s /\
                  eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                  (~(eqv = word 0) ==>
                     read (memory :> bytes64 eqv) s = uf /\
                     read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                     read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                     eq_uf_mem uf cap_uf uf_fn s)` THEN
            CONJ_TAC THENL [
              ASM_CASES_TAC `eqv:int64 = word 0` THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
                ABBREV_TAC `pc_sr = pc + 0x0991` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x085)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 133 = pc + 2582`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (3--4) THEN
                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                ENSURES_FINAL_STATE_TAC THEN
                REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_SIMP_TAC[];
                ASM_CASES_TAC `bubble_en:int32 = word 0` THENL [
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
                  SUBGOAL_THEN `read (memory :> bytes32 (word_add eqv (word 44))) s0 = word 0` ASSUME_TAC THENL
                  [ASM_SIMP_TAC[]; ALL_TAC] THEN
                  ABBREV_TAC `pc_sr = pc + 0x0991` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x085)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 133 = pc + 2582`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--2) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (3--4) THEN
                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (5--6) THEN
                  RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                  ENSURES_FINAL_STATE_TAC THEN
                  REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_SIMP_TAC[];
                  (* eqv != 0, bubble_en != 0, ~cc_equiv: call cc_equiv -> returns 0 -> fall through to 0x0a39 *)
                  SUBGOAL_THEN `~eq_cc_equiv_spec bubble_en uf cap_uf uf_fn x y` ASSUME_TAC THENL
                  [ASM_MESON_TAC[]; ALL_TAC] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x0a34`
                   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                        read RSP s = word_sub stackpointer (word 56) /\
                        read RBX s = vm /\ read RBP s = eqv /\
                        read R12 s = word_zx x /\ read R13 s = word_zx y /\
                        read RAX s = word 0 /\
                        read R14 s = word (2 * LENGTH t) /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                        read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                        eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                        eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                        eq_work_pairs_mem work t s /\
                        eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                        (~(eqv = word 0) ==>
                           read (memory :> bytes64 eqv) s = uf /\
                           read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                           read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                           eq_uf_mem uf cap_uf uf_fn s)` THEN
                  CONJ_TAC THENL [
                    ENSURES_SEQUENCE_TAC `pc + 0x0628`
                     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                          read RSP s = word_sub stackpointer (word 64) /\
                          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x0a34) /\
                          read RDI s = eqv /\ read ESI s = x /\ read EDX s = y /\
                          read RBX s = vm /\ read RBP s = eqv /\
                          read R12 s = word_zx x /\ read R13 s = word_zx y /\
                          read R14 s = word (2 * LENGTH t) /\
                          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                          read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                          read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                          eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                          eq_work_pairs_mem work t s /\
                          eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                          read (memory :> bytes64 eqv) s = uf /\
                          read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                          read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                          eq_uf_mem uf cap_uf uf_fn s` THEN
                    CONJ_TAC THENL [
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
                      RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                      SUBGOAL_THEN
                        `read (memory :> bytes64 eqv) s0 = uf /\
                         read (memory :> bytes64 (word_add eqv (word 8))) s0 = cap_uf /\
                         read (memory :> bytes32 (word_add eqv (word 44))) s0 = bubble_en /\
                         eq_uf_mem uf cap_uf uf_fn s0` STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
                      ABBREV_TAC `pc_sr = pc + 0x0991` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x085)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 133 = pc + 2582`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (3--4) THEN
                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (5--6) THEN
                      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (7--10) THEN
                      ENSURES_FINAL_STATE_TAC THEN
                      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                      RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN
                      REWRITE_TAC (stack_frame_rews `112`) THEN
                      REPEAT CONJ_TAC THEN
                      TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                      TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN
                      TRY (EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 163 = pc + 2612`] THEN NO_TAC) THEN
                      TRY (PRESERVE_REG32_TAC ESI THEN REFL_TAC) THEN
                      TRY (PRESERVE_REG32_TAC EDX THEN REFL_TAC) THEN
                      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_work_pairs_mem; eq_pairs_mem; eq_uf_mem; LET_DEF; LET_END_DEF] THEN
                           REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                      STACK_MAYCHANGE_TAC `112`;
                      MP_TAC (SPECL [`pc:num`; `eqv:int64`; `uf:int64`; `cap_uf:int64`; `bubble_en:int32`;
                                     `uf_fn:int32->int32`; `x:int32`; `y:int32`;
                                     `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x0a34):int64`;
                                     `vm:int64`; `eqv:int64`; `word_zx (x:int32):int64`; `word_zx (y:int32):int64`]
                                    TCALC_X86_EQ_CC_EQUIV_CORRECT) THEN
                      ANTS_TAC THENL
                      [RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                       ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
                      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                      REPEAT CONJ_TAC THENL [
                        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                        REWRITE_TAC[SOME_FLAGS] THEN
                        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN
                        REWRITE_TAC (stack_frame_rews `112`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                        NORM_STACK_ASSUMS_TAC THEN
                        RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN
                        REWRITE_TAC (stack_frame_rews `112`) THEN
                        ASM_REWRITE_TAC[] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_work_pairs_mem; eq_pairs_mem; eq_uf_mem; LET_DEF; LET_END_DEF] THEN
                        REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
                      ]
                    ];
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
                    ABBREV_TAC `pc_sr = pc + 0x0991` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x0a3)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 163 = pc + 2612`]; ALL_TAC] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                    ENSURES_FINAL_STATE_TAC THEN
                    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_SIMP_TAC[]
                  ]
                ]
              ];
              (* Now at 0x0a39 (.Lsr_no_bub): check FLAG_HAS_APPLY, kind, val, nargs, then pairs_add *)
              ASM_CASES_TAC `~(word_and (word_or (flags_fn (x:int32)) (flags_fn (y:int32))) (word 16:byte) = word 0)` THENL [
                ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
                FIRST_ASSUM (fun th ->
                  if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                    let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                    STRIP_ASSUME_TAC d THEN
                    STRIP_ASSUME_TAC (MP (SPEC `x:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (x:int32) < val (nnodes:int32)`)) THEN
                    STRIP_ASSUME_TAC (MP (SPEC `y:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (y:int32) < val (nnodes:int32)`))
                  else fail()) THEN
                ABBREV_TAC `pc_sr = pc + 0x0991` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x0a8)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 168 = pc + 2617`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--12) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; WORD_SUBWORD_ZX8; WORD_ZX_8_64_8; EQ_BYTE_HAS_APPLY] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC [13] THEN
                ENSURES_FINAL_STATE_TAC THEN
                REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_SIMP_TAC[];
                SUBGOAL_THEN `word_and (word_or (flags_fn (x:int32)) (flags_fn (y:int32))) (word 16:byte) = word 0` ASSUME_TAC THENL
                [ASM_MESON_TAC[]; ALL_TAC] THEN
                ASM_REWRITE_TAC[] THEN
                ASM_CASES_TAC `(kind_fn:int32->byte) (x:int32) = kind_fn (y:int32) /\
                               (kind_fn x = word 0 \/ kind_fn x = word 8) /\
                               (val_fn:int32->int64) x = val_fn y /\ (nargs_fn:int32->int32) x = nargs_fn y` THENL [
                  POP_ASSUM (fun th ->
                    let c1, r1 = CONJ_PAIR th in
                    let c2, r2 = CONJ_PAIR r1 in
                    let c3, c4 = CONJ_PAIR r2 in
                    MAP_EVERY ASSUME_TAC [SYM c1; c2; SYM c3; SYM c4]) THEN
                  SUBGOAL_THEN `~(~((kind_fn:int32->byte) (x:int32) = word 0) /\ ~(kind_fn x = word 8))` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                  SUBGOAL_THEN `~(~((kind_fn:int32->byte) (x:int32) = kind_fn (y:int32)) \/
                                  (~(kind_fn x = word 0) /\ ~(kind_fn x = word 8)) \/
                                  ~((val_fn:int32->int64) x = val_fn y) \/ ~((nargs_fn:int32->int32) x = nargs_fn y))`
                    (fun th -> ASSUME_TAC th THEN REWRITE_TAC[th]) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                  (* Reach 0x0aab via pairs_add *)
                  ABBREV_TAC `pa = eq_pairs_add_spec mask pkey_fn pgen_fn gen x y` THEN
                  ABBREV_TAC `pa_rc = FST (pa:int64#(int64->int64)#(int64->int32))` THEN
                  ABBREV_TAC `pkey1 = FST (SND (pa:int64#(int64->int64)#(int64->int32)))` THEN
                  ABBREV_TAC `pgen1 = SND (SND (pa:int64#(int64->int64)#(int64->int32)))` THEN
                  MAP_EVERY (fun v ->
                    FIRST_X_ASSUM (fun h ->
                      if is_eq (concl h) && is_var (rhs (concl h)) && fst (dest_var (rhs (concl h))) = v
                      then RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h
                      else fail())) ["pa"; "pa_rc"; "pkey1"; "pgen1"] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x0aab`
                   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                        read RSP s = word_sub stackpointer (word 56) /\
                        read RBX s = vm /\ read RBP s = eqv /\
                        read R12 s = word_zx x /\ read R13 s = word_zx y /\
                        read R14 s = word (2 * LENGTH t) /\
                        read RAX s = pa_rc /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                        read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                        eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                        eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                        eq_work_pairs_mem work t s /\
                        eq_pairs_mem pairs mask pkey1 pgen1 s /\
                        (~(eqv = word 0) ==>
                           read (memory :> bytes64 eqv) s = uf /\
                           read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                           read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                           eq_uf_mem uf cap_uf uf_fn s)` THEN
                  CONJ_TAC THENL [
                    ENSURES_SEQUENCE_TAC `pc + 0x01c5`
                     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                          read RSP s = word_sub stackpointer (word 64) /\
                          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x0aab) /\
                          read RDI s = vm /\ read ESI s = x /\ read EDX s = y /\
                          read RBX s = vm /\ read RBP s = eqv /\
                          read R12 s = word_zx x /\ read R13 s = word_zx y /\
                          read R14 s = word (2 * LENGTH t) /\
                          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                          read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                          read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                          eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                          eq_work_pairs_mem work t s /\
                          eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                          (~(eqv = word 0) ==>
                             read (memory :> bytes64 eqv) s = uf /\
                             read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                             read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                             eq_uf_mem uf cap_uf uf_fn s)` THEN
                    CONJ_TAC THENL [
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
                      FIRST_ASSUM (fun th ->
                        if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                          let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                          STRIP_ASSUME_TAC d THEN
                          STRIP_ASSUME_TAC (MP (SPEC `x:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (x:int32) < val (nnodes:int32)`)) THEN
                          STRIP_ASSUME_TAC (MP (SPEC `y:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (y:int32) < val (nnodes:int32)`))
                        else fail()) THEN
                      RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                      ABBREV_TAC `pc_sr = pc + 0x0991` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x0a8)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 168 = pc + 2617`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--12) THEN
                      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; WORD_SUBWORD_ZX8; WORD_ZX_8_64_8; EQ_BYTE_HAS_APPLY] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (13--15) THEN
                      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX8; WORD_ZX_8_64_8; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (16--17) THEN
                      (ASM_CASES_TAC `kind_fn (x:int32) = (word 0:byte)` THENL [
                        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_WORD_SUB_ZX_BYTE_0] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (18--20) THEN
                        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (21--23) THEN
                        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (24--27);
                        SUBGOAL_THEN `kind_fn (x:int32) = (word 8:byte)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_WORD_SUB_ZX_BYTE_0] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (18--19) THEN
                        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_WORD_SUB_ZX_BYTE_8] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (20--22) THEN
                        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (23--25) THEN
                        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (26--29)
                      ]) THEN
                      ENSURES_FINAL_STATE_TAC THEN
                      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                      RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN
                      REWRITE_TAC (stack_frame_rews `112`) THEN
                      REPEAT CONJ_TAC THEN
                      TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                      TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN
                      TRY (EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 282 = pc + 2731`] THEN NO_TAC) THEN
                      TRY (PRESERVE_REG32_TAC ESI THEN REFL_TAC) THEN
                      TRY (PRESERVE_REG32_TAC EDX THEN REFL_TAC) THEN
                      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_work_pairs_mem; eq_pairs_mem; eq_uf_mem; LET_DEF; LET_END_DEF] THEN
                           REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                      STACK_MAYCHANGE_TAC `112`;
                      MP_TAC (SPECL [`pc + 0x01c5`; `vm:int64`; `pairs:int64`; `mask:int64`;
                                     `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `gen:int32`; `x:int32`; `y:int32`;
                                     `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x0aab):int64`]
                                    TCALC_X86_EQ_PAIRS_ADD_CORRECT) THEN
                      ANTS_TAC THENL
                      [RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                       ASM_REWRITE_TAC[] THEN CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
                      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                      REPEAT CONJ_TAC THENL [
                        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                        MATCH_MP_TAC BYTES_LOADED_EQ_PAIRS_ADD THEN ASM_REWRITE_TAC[];
                        REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                        NORM_STACK_ASSUMS_TAC THEN
                        RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                        ASM_REWRITE_TAC[] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_work_pairs_mem; eq_uf_mem; LET_DEF; LET_END_DEF] THEN
                             REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                        ASM_MESON_TAC[]
                      ]
                    ];
                    (* At 0x0aab: test pa_rc (< 0, = 0, > 0) *)
                    ASM_CASES_TAC `ival (pa_rc:int64) < &0` THENL [
                      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
                      ABBREV_TAC `pc_sr = pc + 0x0991` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x11a)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 282 = pc + 2731`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                      ENSURES_FINAL_STATE_TAC THEN
                      REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_SIMP_TAC[];
                      ASM_CASES_TAC `pa_rc:int64 = word 0` THENL [
                        (* Coinductive cycle hit -> continue loop at 0x09d3! *)
                        ASM_REWRITE_TAC[] THEN
                        ENSURES_SEQUENCE_TAC `pc + 0x09d3`
                         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                              read RSP s = word_sub stackpointer (word 56) /\
                              read RBX s = vm /\ read RBP s = eqv /\
                              read R14 s = word (2 * LENGTH t) /\
                              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                              read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                              read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                              eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                              eq_work_pairs_mem work t s /\
                              eq_pairs_mem pairs mask pkey1 pgen1 s /\
                              (~(eqv = word 0) ==>
                                 read (memory :> bytes64 eqv) s = uf /\
                                 read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                                 read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                 eq_uf_mem uf cap_uf uf_fn s)` THEN
                        CONJ_TAC THENL [
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
                          ABBREV_TAC `pc_sr = pc + 0x0991` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x11a)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 282 = pc + 2731`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--2) THEN
                          RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC [3] THEN
                          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                          ENSURES_FINAL_STATE_TAC THEN
                          REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_SIMP_TAC[];
                          RECURSE_SAME_TAC `t:(int32#int32)list` `pkey1:int64->int64` `pgen1:int64->int32` THEN
                          ANTS_TAC THENL [ASM_ARITH_TAC; IH_ENSURES_TAC]
                        ];
                        (* pa_rc > 0: check nargs == 0, check capwork, push children *)
                        ASM_REWRITE_TAC[] THEN
                        ASM_CASES_TAC `(nargs_fn:int32->int32) (x:int32) = word 0` THENL [
                          ASM_REWRITE_TAC[] THEN
                          ENSURES_SEQUENCE_TAC `pc + 0x09d3`
                           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                read RSP s = word_sub stackpointer (word 56) /\
                                read RBX s = vm /\ read RBP s = eqv /\
                                read R14 s = word (2 * LENGTH t) /\
                                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                eq_work_pairs_mem work t s /\
                                eq_pairs_mem pairs mask pkey1 pgen1 s /\
                                (~(eqv = word 0) ==>
                                   read (memory :> bytes64 eqv) s = uf /\
                                   read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                                   read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                   eq_uf_mem uf cap_uf uf_fn s)` THEN
                          CONJ_TAC THENL [
                            ENSURES_INIT_TAC "s0" THEN
                            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
                            FIRST_ASSUM (fun th ->
                              if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                                let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                                STRIP_ASSUME_TAC d THEN
                                STRIP_ASSUME_TAC (MP (SPEC `x:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (x:int32) < val (nnodes:int32)`))
                              else fail()) THEN
                            ABBREV_TAC `pc_sr = pc + 0x0991` THEN
                            SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x11a)`
                              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 282 = pc + 2731`]; ALL_TAC] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--2) THEN
                            RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC [3] THEN
                            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (4--14) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; WORD_AND_IDEM32; VAL_WORD_0] THEN
                            ENSURES_FINAL_STATE_TAC THEN
                            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_SIMP_TAC[];
                            RECURSE_SAME_TAC `t:(int32#int32)list` `pkey1:int64->int64` `pgen1:int64->int32` THEN
                            ANTS_TAC THENL [ASM_ARITH_TAC; IH_ENSURES_TAC]
                          ];
                          (* nargs > 0: check 2*LENGTH t + 2*val(nargs) <= capwork *)
                          ASM_REWRITE_TAC[] THEN
                          SUBGOAL_THEN
                            `val (word_add (word (2 * LENGTH (t:(int32#int32)list)):int64)
                                           (word (2 * val (word_zx ((nargs_fn:int32->int32) (x:int32)):int64))):int64) =
                             2 * LENGTH t + 2 * val (nargs_fn x) /\
                             val (word_add (word (2 * LENGTH t):int64)
                                           (word_mul (word 2) (word_zx (nargs_fn x):int64)):int64) =
                             2 * LENGTH t + 2 * val (nargs_fn x)`
                            STRIP_ASSUME_TAC THENL [
                            MP_TAC (ISPEC `capwork:int64` VAL_BOUND) THEN MP_TAC (ISPEC `(nargs_fn:int32->int32) (x:int32)` VAL_BOUND) THEN
                            REWRITE_TAC[DIMINDEX_64; DIMINDEX_32] THEN REPEAT DISCH_TAC THEN
                            SUBGOAL_THEN `2 * LENGTH (t:(int32#int32)list) + 2 * val ((nargs_fn:int32->int32) (x:int32)) < 2 EXP 64` ASSUME_TAC THENL
                            [ASM_ARITH_TAC; ALL_TAC] THEN
                            REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_MUL; VAL_WORD_ZX_32_64; VAL_WORD; DIMINDEX_64] THEN
                            SUBGOAL_THEN
                              `(2 * LENGTH (t:(int32#int32)list)) MOD 2 EXP 64 = 2 * LENGTH t /\
                               (2 * val ((nargs_fn:int32->int32) (x:int32))) MOD 2 EXP 64 = 2 * val (nargs_fn x) /\
                               2 MOD 2 EXP 64 = 2 /\ val (nargs_fn x) MOD 2 EXP 64 = val (nargs_fn x)`
                              (fun th -> REWRITE_TAC[th]) THENL
                            [REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
                            REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC
                          ] THEN
                          ASM_CASES_TAC `val (capwork:int64) < 2 * LENGTH (t:(int32#int32)list) + 2 * val ((nargs_fn:int32->int32) (x:int32))` THENL [
                            (* Work-stack overflow -> TC_NEED_WORK = -3 *)
                            ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
                            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
                            FIRST_ASSUM (fun th ->
                              if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                                let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                                STRIP_ASSUME_TAC d THEN
                                STRIP_ASSUME_TAC (MP (SPEC `x:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (x:int32) < val (nnodes:int32)`))
                              else fail()) THEN
                            ABBREV_TAC `pc_sr = pc + 0x0991` THEN
                            SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x11a)`
                              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 282 = pc + 2731`]; ALL_TAC] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--2) THEN
                            RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC [3] THEN
                            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (4--14) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; WORD_AND_IDEM32; VAL_EQ_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (15--17) THEN
                            RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (18--19) THEN
                            ENSURES_FINAL_STATE_TAC THEN
                            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_SIMP_TAC[];
                            (* Fits! Push children via PUSH_LOOP and recurse *)
                            ASM_REWRITE_TAC[] THEN
                            ABBREV_TAC `ps1 = eq_push_child_pairs_rec (val ((nargs_fn:int32->int32) (x:int32))) argv_fn (args_fn x) (args_fn y) 0 t` THEN
                            POP_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h) THEN
                            ENSURES_SEQUENCE_TAC `pc + 0x09d3`
                             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                  read RSP s = word_sub stackpointer (word 56) /\
                                  read RBX s = vm /\ read RBP s = eqv /\
                                  read R14 s = word (2 * LENGTH ps1) /\
                                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                  read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                  eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                  eq_work_pairs_mem work ps1 s /\
                                  eq_pairs_mem pairs mask pkey1 pgen1 s /\
                                  (~(eqv = word 0) ==>
                                     read (memory :> bytes64 eqv) s = uf /\
                                     read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                                     read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                     eq_uf_mem uf cap_uf uf_fn s)` THEN
                            CONJ_TAC THENL [
                              ENSURES_SEQUENCE_TAC `pc + 0x0b01`
                               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                    read RSP s = word_sub stackpointer (word 56) /\
                                    read RBX s = vm /\ read RBP s = eqv /\
                                    read RCX s = word_zx (nargs_fn x) /\
                                    read R10 s = word_zx (args_fn x) /\ read R11 s = word_zx (args_fn y) /\
                                    read RDX s = argv /\ read RSI s = work /\
                                    read RDI s = word 0 /\ read R14 s = word (2 * LENGTH t) /\
                                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                    read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                    eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                    eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                    eq_work_pairs_mem work t s /\
                                    eq_pairs_mem pairs mask pkey1 pgen1 s /\
                                    (~(eqv = word 0) ==>
                                       read (memory :> bytes64 eqv) s = uf /\
                                       read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                                       read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                       eq_uf_mem uf cap_uf uf_fn s)` THEN
                              CONJ_TAC THENL [
                                ENSURES_INIT_TAC "s0" THEN
                                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
                                FIRST_ASSUM (fun th ->
                                  if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                                    let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                                    STRIP_ASSUME_TAC d THEN
                                    STRIP_ASSUME_TAC (MP (SPEC `x:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (x:int32) < val (nnodes:int32)`)) THEN
                                    STRIP_ASSUME_TAC (MP (SPEC `y:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (y:int32) < val (nnodes:int32)`))
                                  else fail()) THEN
                                ABBREV_TAC `pc_sr = pc + 0x0991` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x11a)`
                                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 282 = pc + 2731`]; ALL_TAC] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--2) THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC [3] THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (4--14) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; WORD_AND_IDEM32; VAL_EQ_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (15--17) THEN
                                RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (18--22) THEN
                                ENSURES_FINAL_STATE_TAC THEN
                                ASM_REWRITE_TAC[EQ_NODE40_ADDR; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                                REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_SIMP_TAC[];
                                MP_TAC (SPECL [`val ((nargs_fn:int32->int32) (x:int32))`; `pc:num`; `vm:int64`; `eqv:int64`;
                                               `argv:int64`; `work:int64`; `nargv:num`; `capwork:int64`;
                                               `argv_fn:int32->int32`; `(nargs_fn:int32->int32) (x:int32)`;
                                               `(args_fn:int32->int32) (x:int32)`; `(args_fn:int32->int32) (y:int32)`; `0`;
                                               `t:(int32#int32)list`; `stackpointer:int64`]
                                              TCALC_X86_EQ_SAME_PUSH_LOOP) THEN
                                ANTS_TAC THENL [
                                  RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                                  SUBGOAL_THEN `val ((args_fn:int32->int32) (x:int32)) + val ((nargs_fn:int32->int32) x) <= nargv /\
                                                val (args_fn (y:int32)) + val (nargs_fn x) <= nargv /\
                                                0 < val (nargs_fn x)` STRIP_ASSUME_TAC THENL [
                                    REPEAT CONJ_TAC THENL [
                                      FIRST_X_ASSUM (MP_TAC o SPEC `x:int32` o check (fun th ->
                                        is_forall (concl th) && can (find_term ((=) `args_fn:int32->int32`)) (concl th))) THEN
                                      ASM_REWRITE_TAC[];
                                      FIRST_X_ASSUM (MP_TAC o SPEC `y:int32` o check (fun th ->
                                        is_forall (concl th) && can (find_term ((=) `args_fn:int32->int32`)) (concl th))) THEN
                                      ASM_MESON_TAC[];
                                      UNDISCH_TAC `~((nargs_fn:int32->int32) (x:int32) = word 0)` THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC
                                    ]; ALL_TAC
                                  ] THEN
                                  ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_ARITH_TAC;
                                  ALL_TAC
                                ] THEN
                                DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                                REPEAT CONJ_TAC THENL [
                                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                                  CONJ_TAC THENL [
                                    MATCH_MP_TAC BYTES_LOADED_EQ_SAME_RATIONAL THEN ASM_REWRITE_TAC[];
                                    FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o
                                      check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN
                                    SIMP_TAC[]
                                  ];
                                  REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                                  RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                                  FIRST_ASSUM (fun h ->
                                    if is_eq (concl h) && is_var (rhs (concl h)) && fst (dest_var (rhs (concl h))) = "ps1"
                                    then RULE_ASSUM_TAC (REWRITE_RULE[h]) else fail()) THEN
                                  ASM_REWRITE_TAC[] THEN
                                  REPEAT CONJ_TAC THEN
                                  TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                                  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                  REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_pairs_mem; eq_uf_mem; LET_DEF; LET_END_DEF] THEN
                                  REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
                                ]
                              ];
                              RECURSE_SAME_TAC `ps1:(int32#int32)list` `pkey1:int64->int64` `pgen1:int64->int32` THEN
                              ANTS_TAC THENL [
                                EXPAND_TAC "ps1" THEN REWRITE_TAC[LENGTH_EQ_PUSH_CHILD_PAIRS] THEN
                                CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
                                MATCH_MP_TAC EQ_PUSH_CHILD_PAIRS_IN_BOUNDS THEN
                                EXISTS_TAC `nargv:num` THEN
                                SUBGOAL_THEN `val ((args_fn:int32->int32) (x:int32)) + val ((nargs_fn:int32->int32) x) <= nargv /\
                                              val (args_fn (y:int32)) + val (nargs_fn x) <= nargv` STRIP_ASSUME_TAC THENL [
                                  CONJ_TAC THENL [
                                    FIRST_X_ASSUM (MP_TAC o SPEC `x:int32` o check (fun th ->
                                      is_forall (concl th) && can (find_term ((=) `args_fn:int32->int32`)) (concl th))) THEN
                                    ASM_REWRITE_TAC[];
                                    FIRST_X_ASSUM (MP_TAC o SPEC `y:int32` o check (fun th ->
                                      is_forall (concl th) && can (find_term ((=) `args_fn:int32->int32`)) (concl th))) THEN
                                    ASM_MESON_TAC[]
                                  ]; ALL_TAC
                                ] THEN
                                ASM_REWRITE_TAC[ADD_CLAUSES];
                                IH_ENSURES_TAC
                              ]
                            ]
                          ]
                        ]
                      ]
                    ]
                  ];
                  (* Structural mismatch -> TC_FALSE = 0 *)
                  SUBGOAL_THEN `~((kind_fn:int32->byte) (x:int32) = kind_fn (y:int32)) \/
                                (~(kind_fn x = word 0) /\ ~(kind_fn x = word 8)) \/
                                ~((val_fn:int32->int64) x = val_fn y) \/ ~((nargs_fn:int32->int32) x = nargs_fn y)`
                    (fun th -> REWRITE_TAC[th]) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
                  FIRST_ASSUM (fun th ->
                    if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                      let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                      STRIP_ASSUME_TAC d THEN
                      STRIP_ASSUME_TAC (MP (SPEC `x:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (x:int32) < val (nnodes:int32)`)) THEN
                      STRIP_ASSUME_TAC (MP (SPEC `y:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (y:int32) < val (nnodes:int32)`))
                    else fail()) THEN
                  ABBREV_TAC `pc_sr = pc + 0x0991` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x0a8)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 168 = pc + 2617`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--12) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; WORD_SUBWORD_ZX8; WORD_ZX_8_64_8; EQ_BYTE_HAS_APPLY] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (13--15) THEN
                  ASM_CASES_TAC `(kind_fn:int32->byte) (x:int32) = kind_fn (y:int32)` THENL [
                    POP_ASSUM (ASSUME_TAC o SYM) THEN
                    RESOLVE_RIP_TAC[WORD_SUBWORD_ZX8; WORD_ZX_8_64_8; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (16--17) THEN
                    ASM_CASES_TAC `kind_fn (x:int32) = (word 0:byte)` THENL [
                      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_WORD_SUB_ZX_BYTE_0] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (18--20) THEN
                      ASM_CASES_TAC `(val_fn:int32->int64) (x:int32) = val_fn (y:int32)` THENL [
                        SUBGOAL_THEN `~((nargs_fn:int32->int32) (x:int32) = nargs_fn (y:int32))` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (21--23) THEN
                        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (24--25) THEN
                        ENSURES_FINAL_STATE_TAC THEN
                        REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_SIMP_TAC[];
                        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (21--22) THEN
                        ENSURES_FINAL_STATE_TAC THEN
                        REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_SIMP_TAC[]
                      ];
                      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_WORD_SUB_ZX_BYTE_0] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (18--19) THEN
                      ASM_CASES_TAC `kind_fn (x:int32) = (word 8:byte)` THENL [
                        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_WORD_SUB_ZX_BYTE_8] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (20--22) THEN
                        ASM_CASES_TAC `(val_fn:int32->int64) (x:int32) = val_fn (y:int32)` THENL [
                          SUBGOAL_THEN `~((nargs_fn:int32->int32) (x:int32) = nargs_fn (y:int32))` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (23--25) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (26--27) THEN
                          ENSURES_FINAL_STATE_TAC THEN
                          REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_SIMP_TAC[];
                          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (23--24) THEN
                          ENSURES_FINAL_STATE_TAC THEN
                          REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_SIMP_TAC[]
                        ];
                        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_WORD_SUB_ZX_BYTE_8] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (20--21) THEN
                        ENSURES_FINAL_STATE_TAC THEN
                        REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_SIMP_TAC[]
                      ]
                    ];
                    RESOLVE_RIP_TAC[WORD_SUBWORD_ZX8; WORD_ZX_8_64_8; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (16--17) THEN
                    ENSURES_FINAL_STATE_TAC THEN
                    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_SIMP_TAC[]
                  ]
                ]
              ]
            ]
          ]
        ]
      ]
    ]
  ]);;

let TCALC_X86_EQ_SAME_RATIONAL_CORRECT_RAW = prove
 (`!nsteps pc vm eqv nodes argv bind_p env_p work pairs uf
    nnodes nargv capbind capenv capwork mask cap_uf fuel_en gen bubble_en
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn bind_fn env_fn uf_fn
    pkey_fn pgen_fn fuel a b
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     let df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn in
     val a < val nnodes /\ val b < val nnodes /\
     nargv < 2 EXP 32 /\ 4 * val capwork <= 2 EXP 64 /\ 16 * (val mask + 1) <= 2 EXP 64 /\
     4 * val cap_uf <= 2 EXP 64 /\
     (!u:int32. val u < val nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
     (!j:int32. val j < nargv ==> val (argv_fn j) < val nnodes) /\
     (!i. i < val capbind /\ ~(bind_fn i = word 0) ==> val (bind_fn i) < val nnodes) /\
     (!i. i < val capenv /\ ~(env_fn i = word 0) ==> val (env_fn i) < val nnodes) /\
     (!u:int32. val u < val nnodes ==> val (df u) < val nnodes) /\
     eq_same_nonoverlap pc vm eqv nodes argv bind_p env_p work pairs uf
       nnodes nargv capbind capenv capwork mask cap_uf stackpointer /\
     eq_same_rational_halts nsteps df eqv bubble_en uf cap_uf uf_fn
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       capwork fuel_en mask gen pkey_fn pgen_fn fuel a b
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x0991) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read RSI s = eqv /\ read EDX s = a /\ read ECX s = b /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                (~(eqv = word 0) ==>
                   read (memory :> bytes64 eqv) s = uf /\
                   read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                   read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                   eq_uf_mem uf cap_uf uf_fn s))
           (\s. let res = eq_same_rational_spec nsteps df eqv bubble_en uf cap_uf uf_fn
                            kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                            capwork fuel_en mask gen pkey_fn pgen_fn fuel a b in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND res) /\
                read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND (SND res))) /\
                eq_pairs_mem pairs mask (FST (SND (SND res))) (FST (SND (SND (SND res)))) s)
           (eq_same_write_frame_raw stackpointer vm work pairs capwork mask)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[eq_same_rational_spec; eq_same_rational_halts; eq_same_write_frame_raw; SOME_FLAGS; LET_DEF; LET_END_DEF; FST; SND] THEN
  STRIP_TAC THEN
  ABBREV_TAC `df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn` THEN
  POP_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h) THEN
  ASM_CASES_TAC `val (capwork:int64) < 2` THENL [
    ASM_REWRITE_TAC[FST; SND] THEN
    GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
    GHOST_INTRO_TAC `rcx_v:int64` `read RCX` THEN
    ENSURES_INIT_TAC "s0" THEN
    EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
    EXTRACT_REG32_TAC `read ECX s0` ECX `read RCX s0` THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
    ABBREV_TAC `pc_sr = pc + 0x0991` THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--13) THEN
    RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_2] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (14--23) THEN
    ENSURES_FINAL_STATE_TAC THEN
    RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN
    REWRITE_TAC (stack_frame_rews `112`) THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    REPEAT CONJ_TAC THEN
    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
    STACK_MAYCHANGE_TAC `112`;
    (* capwork >= 2: pairs_begin -> push [a,b] -> LOOP -> EPILOGUE *)
    ASM_REWRITE_TAC[FST; SND] THEN
    ABBREV_TAC `gen1 = eq_pairs_begin_gen gen` THEN
    ABBREV_TAC `pgen0 = eq_pairs_begin_pgen gen mask pgen_fn` THEN
    ABBREV_TAC `lr = eq_same_rational_loop_spec nsteps df eqv bubble_en uf cap_uf uf_fn
                       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                       capwork fuel_en mask gen1 [a, b] pkey_fn pgen0 fuel` THEN
    MAP_EVERY (fun v ->
      FIRST_X_ASSUM (fun h ->
        if is_eq (concl h) && is_var (rhs (concl h)) && fst (dest_var (rhs (concl h))) = v
        then RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h
        else fail())) ["gen1"; "pgen0"; "lr"] THEN
    TRY (FIRST_X_ASSUM (fun h ->
      if is_cond (concl h) && can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_same_rational_loop_halts")) (concl h)
      then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_TAC
      else fail())) THEN
    ENSURES_SEQUENCE_TAC `pc + 0x0b52`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 56) /\
          read RAX s = FST lr /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes32 (word_add vm (word 172))) s = gen1 /\
          read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND lr)) /\
          eq_pairs_mem pairs mask (FST (SND lr)) (FST (SND (SND lr))) s` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc + 0x09d3`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 56) /\
            read RBX s = vm /\ read RBP s = eqv /\
            read R14 s = word (2 * LENGTH [a, b]) /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 172))) s = gen1 /\
            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
            eq_work_pairs_mem work [a, b] s /\
            eq_pairs_mem pairs mask pkey_fn pgen0 s /\
            (~(eqv = word 0) ==>
               read (memory :> bytes64 eqv) s = uf /\
               read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
               read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
               eq_uf_mem uf cap_uf uf_fn s)` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x09c1`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 56) /\
              read RBX s = vm /\ read RBP s = eqv /\
              read R12 s = word_zx a /\ read R13 s = word_zx b /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 172))) s = gen1 /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
              eq_pairs_mem pairs mask pkey_fn pgen0 s /\
              (~(eqv = word 0) ==>
                 read (memory :> bytes64 eqv) s = uf /\
                 read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                 read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                 eq_uf_mem uf cap_uf uf_fn s)` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x0187`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 64) /\
                read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x09c1) /\
                read RDI s = vm /\ read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = word_zx a /\ read R13 s = word_zx b /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                (~(eqv = word 0) ==>
                   read (memory :> bytes64 eqv) s = uf /\
                   read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                   read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                   eq_uf_mem uf cap_uf uf_fn s)` THEN
          CONJ_TAC THENL [
            GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
            GHOST_INTRO_TAC `rcx_v:int64` `read RCX` THEN
            ENSURES_INIT_TAC "s0" THEN
            EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
            EXTRACT_REG32_TAC `read ECX s0` ECX `read RCX s0` THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
            RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
            ABBREV_TAC `pc_sr = pc + 0x0991` THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--13) THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_2] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (14--15) THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
            RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN
            REWRITE_TAC (stack_frame_rews `112`) THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 48 = pc + 2497`] THEN NO_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_pairs_mem; eq_uf_mem; LET_DEF; LET_END_DEF] THEN
                 REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `112`;
            MP_TAC (SPECL [`pc:num`; `vm:int64`; `pairs:int64`; `mask:int64`; `gen:int32`;
                           `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
                           `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x09c1):int64`]
                          TCALC_X86_EQ_PAIRS_BEGIN_CORRECT) THEN
            ANTS_TAC THENL
            [RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
             ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
            DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
              MATCH_MP_TAC BYTES_LOADED_EQ_PAIRS_BEGIN THEN ASM_REWRITE_TAC[];
              REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              NORM_STACK_ASSUMS_TAC THEN
              RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN
              REWRITE_TAC (stack_frame_rews `112`) THEN
              MAP_EVERY (fun v ->
                FIRST_ASSUM (fun h ->
                  if is_eq (concl h) && is_var (rhs (concl h)) && fst (dest_var (rhs (concl h))) = v
                  then RULE_ASSUM_TAC (REWRITE_RULE[h]) else fail())) ["gen1"; "pgen0"] THEN
              ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_uf_mem; LET_DEF; LET_END_DEF] THEN
              REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
            ]
          ];
          (* 0x09c1..0x09d3: store (a, b) into work[0..1], r14 = 2 *)
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SAME_RATIONAL) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          ABBREV_TAC `pc_sr = pc + 0x0991` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_sr + 0x030)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sr" THEN REWRITE_TAC[ARITH_RULE `(pc + 2449) + 48 = pc + 2497`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_SAME_RATIONAL_EXEC (1--4) THEN
          ENSURES_FINAL_STATE_TAC THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; LENGTH; MULT_CLAUSES] THEN
          RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN
          REWRITE_TAC (stack_frame_rews `112`) THEN
          SUBGOAL_THEN `nonoverlapping (work:int64, 4) (word_add work (word 4), 4)` ASSUME_TAC THENL
          [SUBGOAL_THEN `work:int64 = word_add work (word (4 * 0)) /\ word_add work (word 4) = word_add work (word (4 * 1))`
             (fun th -> ONCE_REWRITE_TAC[th]) THENL
           [REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0];
            MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capwork:int64)` THEN ASM_ARITH_TAC]; ALL_TAC] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_sr" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_pairs_mem; eq_uf_mem; LET_DEF; LET_END_DEF] THEN
               REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THENL [
            REWRITE_TAC[eq_work_pairs_mem; LENGTH; REVERSE; APPEND] THEN
            X_GEN_TAC `i:num` THEN REWRITE_TAC[ARITH_RULE `i < SUC 0 <=> i = 0`] THEN DISCH_THEN SUBST1_TAC THEN
            REWRITE_TAC[EL; HD; FST; SND; MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0] THEN
            CONJ_TAC THENL [TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
            SAFE_MONOTONE_MAYCHANGE_TAC
          ]
        ];
        (* Run LOOP *)
        MP_TAC (SPECL [`nsteps:num`; `pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`;
                       `bind_p:int64`; `env_p:int64`; `work:int64`; `pairs:int64`; `uf:int64`;
                       `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `capwork:int64`;
                       `mask:int64`; `cap_uf:int64`; `fuel_en:int32`; `gen1:int32`; `bubble_en:int32`;
                       `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                       `val_fn:int32->int64`; `argv_fn:int32->int32`; `bind_fn:num->int32`; `env_fn:num->int32`; `uf_fn:int32->int32`;
                       `[a:int32, b:int32]`; `pkey_fn:int64->int64`; `pgen0:int64->int32`; `fuel:int64`; `stackpointer:int64`]
                      TCALC_X86_EQ_SAME_RATIONAL_LOOP) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; LENGTH; ALL; FST; SND] THEN ASM_ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN
          REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN
          REWRITE_TAC (stack_frame_rews `112`) THEN
          MAP_EVERY (fun v ->
            FIRST_ASSUM (fun h ->
              if is_eq (concl h) && is_var (rhs (concl h)) && fst (dest_var (rhs (concl h))) = v
              then RULE_ASSUM_TAC (REWRITE_RULE[h]) else fail())) ["df"; "lr"] THEN
          ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          ASM_MESON_TAC[]
        ]
      ];
      (* Epilogue *)
      MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`;
                     `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`;
                     `FST (lr:int64#(int64->int64)#(int64->int32)#int64)`]
                    TCALC_X86_EQ_SAME_RATIONAL_EPILOGUE) THEN
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC BYTES_LOADED_EQ_SAME_RATIONAL THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `read memory s1 = read memory s0`
          (fun th -> ASSUME_TAC th THEN
            PURE_REWRITE_TAC[eq_pairs_mem; READ_COMPONENT_COMPOSE] THEN
            PURE_REWRITE_TAC[th] THEN
            PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM eq_pairs_mem; ETA_AX]) THENL
        [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]]
      ]
    ]
  ]);;

let TCALC_X86_EQ_SAME_RATIONAL_CORRECT = prove
 (`!nsteps pc vm eqv nodes argv bind_p env_p work pairs uf
    nnodes nargv capbind capenv capwork mask cap_uf fuel_en gen bubble_en
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn bind_fn env_fn uf_fn
    pkey_fn pgen_fn fuel a b
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     let df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn in
     val a < val nnodes /\ val b < val nnodes /\
     nargv < 2 EXP 32 /\ 4 * val capwork <= 2 EXP 64 /\ 16 * (val mask + 1) <= 2 EXP 64 /\
     4 * val cap_uf <= 2 EXP 64 /\
     (!u:int32. val u < val nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
     (!j:int32. val j < nargv ==> val (argv_fn j) < val nnodes) /\
     (!i. i < val capbind /\ ~(bind_fn i = word 0) ==> val (bind_fn i) < val nnodes) /\
     (!i. i < val capenv /\ ~(env_fn i = word 0) ==> val (env_fn i) < val nnodes) /\
     (!u:int32. val u < val nnodes ==> val (df u) < val nnodes) /\
     eq_same_nonoverlap pc vm eqv nodes argv bind_p env_p work pairs uf
       nnodes nargv capbind capenv capwork mask cap_uf stackpointer /\
     eq_same_rational_halts nsteps df eqv bubble_en uf cap_uf uf_fn
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       capwork fuel_en mask gen pkey_fn pgen_fn fuel a b
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x0991) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read RSI s = eqv /\ read EDX s = a /\ read ECX s = b /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                (~(eqv = word 0) ==>
                   read (memory :> bytes64 eqv) s = uf /\
                   read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                   read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                   eq_uf_mem uf cap_uf uf_fn s))
           (\s. let res = eq_same_rational_spec nsteps df eqv bubble_en uf cap_uf uf_fn
                            kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                            capwork fuel_en mask gen pkey_fn pgen_fn fuel a b in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND res) /\
                read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND (SND res))) /\
                eq_pairs_mem pairs mask (FST (SND (SND res))) (FST (SND (SND (SND res)))) s)
           (eq_same_write_frame stackpointer vm work pairs capwork mask)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[eq_same_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  MAP_EVERY ENSURES_EXISTING_PRESERVED_TAC [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  MP_TAC (SPECL [`nsteps:num`; `pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`;
                 `bind_p:int64`; `env_p:int64`; `work:int64`; `pairs:int64`; `uf:int64`;
                 `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `capwork:int64`;
                 `mask:int64`; `cap_uf:int64`; `fuel_en:int32`; `gen:int32`; `bubble_en:int32`;
                 `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                 `val_fn:int32->int64`; `argv_fn:int32->int32`; `bind_fn:num->int32`; `env_fn:num->int32`; `uf_fn:int32->int32`;
                 `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`; `a:int32`; `b:int32`;
                 `stackpointer:int64`; `returnaddress:int64`;
                 `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                TCALC_X86_EQ_SAME_RATIONAL_CORRECT_RAW) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
  REPEAT CONJ_TAC THENL [
    SIMP_TAC[];
    REWRITE_TAC[eq_same_write_frame_raw; SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
  ]);;

(* ========================================================================= *)
(* Slice 17: tcalc_x86_eq_separated_rational [0x0e48 .. 0x0ed9) (145 bytes)  *)
(* ========================================================================= *)

let tcalc_x86_eq_separated_rational_mc =
  assert_elf_slice "tcalc_x86_eq_separated_rational_mc" tcalc_x86_core_object 0x0e48
[
  0x53;                                     (* 0x0e48 (+0x000): push   %rbx *)
  0x55;                                     (* 0x0e49 (+0x001): push   %rbp *)
  0x41; 0x54;                               (* 0x0e4a (+0x002): push   %r12 *)
  0x41; 0x55;                               (* 0x0e4c (+0x004): push   %r13 *)
  0x41; 0x56;                               (* 0x0e4e (+0x006): push   %r14 *)
  0x48; 0x89; 0xfb;                         (* 0x0e50 (+0x008): mov    %rdi,%rbx *)
  0x48; 0x89; 0xf5;                         (* 0x0e53 (+0x00b): mov    %rsi,%rbp *)
  0x45; 0x31; 0xe4;                         (* 0x0e56 (+0x00e): xor    %r12d,%r12d *)
  0x4c; 0x8b; 0x6d; 0x20;                   (* 0x0e59 (+0x011): mov    0x20(%rbp),%r13 *)
  0x4d; 0x39; 0xec;                         (* 0x0e5d (+0x015): cmp    %r13,%r12 *)
  0x73; 0x30;                               (* 0x0e60 (+0x018): jae    0xe92 (+0x04a) *)
  0x48; 0x8b; 0x43; 0x40;                   (* 0x0e62 (+0x01a): mov    0x40(%rbx),%rax *)
  0x4c; 0x89; 0xe1;                         (* 0x0e66 (+0x01e): mov    %r12,%rcx *)
  0x48; 0xc1; 0xe1; 0x04;                   (* 0x0e69 (+0x021): shl    $0x4,%rcx *)
  0x83; 0x7c; 0x08; 0x08; 0x00;             (* 0x0e6d (+0x025): cmpl   $0x0,0x8(%rax,%rcx,1) *)
  0x74; 0x19;                               (* 0x0e72 (+0x02a): je     0xe8d (+0x045) *)
  0x8b; 0x14; 0x08;                         (* 0x0e74 (+0x02c): mov    (%rax,%rcx,1),%edx *)
  0x8b; 0x4c; 0x08; 0x04;                   (* 0x0e77 (+0x02f): mov    0x4(%rax,%rcx,1),%ecx *)
  0x48; 0x89; 0xdf;                         (* 0x0e7b (+0x033): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x0e7e (+0x036): mov    %rbp,%rsi *)
  0xe8; 0x0b; 0xfb; 0xff; 0xff;             (* 0x0e81 (+0x039): call   0x0991 (tcalc_x86_eq_same_rational) *)
  0x48; 0x85; 0xc0;                         (* 0x0e86 (+0x03e): test   %rax,%rax *)
  0x78; 0x45;                               (* 0x0e89 (+0x041): js     0xed0 (+0x088) *)
  0x75; 0x41;                               (* 0x0e8b (+0x043): jne    0xece (+0x086) *)
  0x49; 0xff; 0xc4;                         (* 0x0e8d (+0x045): inc    %r12 *)
  0xeb; 0xcb;                               (* 0x0e90 (+0x048): jmp    0xe5d (+0x015) *)
  0x45; 0x31; 0xe4;                         (* 0x0e92 (+0x04a): xor    %r12d,%r12d *)
  0x4c; 0x8b; 0xab; 0x88; 0x00; 0x00; 0x00; (* 0x0e95 (+0x04d): mov    0x88(%rbx),%r13 *)
  0x4d; 0x39; 0xec;                         (* 0x0e9c (+0x054): cmp    %r13,%r12 *)
  0x73; 0x24;                               (* 0x0e9f (+0x057): jae    0xec5 (+0x07d) *)
  0x48; 0x8b; 0x43; 0x38;                   (* 0x0ea1 (+0x059): mov    0x38(%rbx),%rax *)
  0x42; 0x8b; 0x14; 0xe0;                   (* 0x0ea5 (+0x05d): mov    (%rax,%r12,8),%edx *)
  0x42; 0x8b; 0x4c; 0xe0; 0x04;             (* 0x0ea9 (+0x061): mov    0x4(%rax,%r12,8),%ecx *)
  0x48; 0x89; 0xdf;                         (* 0x0eae (+0x066): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x0eb1 (+0x069): mov    %rbp,%rsi *)
  0xe8; 0xd8; 0xfa; 0xff; 0xff;             (* 0x0eb4 (+0x06c): call   0x0991 (tcalc_x86_eq_same_rational) *)
  0x48; 0x85; 0xc0;                         (* 0x0eb9 (+0x071): test   %rax,%rax *)
  0x78; 0x12;                               (* 0x0ebc (+0x074): js     0xed0 (+0x088) *)
  0x75; 0x0e;                               (* 0x0ebe (+0x076): jne    0xece (+0x086) *)
  0x49; 0xff; 0xc4;                         (* 0x0ec0 (+0x078): inc    %r12 *)
  0xeb; 0xd7;                               (* 0x0ec3 (+0x07b): jmp    0xe9c (+0x054) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00; (* 0x0ec5 (+0x07d): mov    $0x1,%rax *)
  0xeb; 0x02;                               (* 0x0ecc (+0x084): jmp    0xed0 (+0x088) *)
  0x31; 0xc0;                               (* 0x0ece (+0x086): xor    %eax,%eax *)
  0x41; 0x5e;                               (* 0x0ed0 (+0x088): pop    %r14 *)
  0x41; 0x5d;                               (* 0x0ed2 (+0x08a): pop    %r13 *)
  0x41; 0x5c;                               (* 0x0ed4 (+0x08c): pop    %r12 *)
  0x5d;                                     (* 0x0ed6 (+0x08e): pop    %rbp *)
  0x5b;                                     (* 0x0ed7 (+0x08f): pop    %rbx *)
  0xc3                                      (* 0x0ed8 (+0x090): ret *)
];;

let TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC = X86_MK_EXEC_RULE tcalc_x86_eq_separated_rational_mc;;
let BYTES_LOADED_EQ_SEPARATED_RATIONAL =
  prove_eq_slice_loaded 0x0e48 tcalc_x86_eq_separated_rational_mc;;

let eq_ds_ro_mem = new_definition
 `eq_ds_ro_mem (ds:int64) (nds:int64) (ds_l:num->int32) (ds_r:num->int32) (ds_live:num->int32) (s:x86state) <=>
    !i:num. i < val nds ==>
      read (memory :> bytes32 (word_add ds (word (16 * i)))) s = ds_l i /\
      read (memory :> bytes32 (word_add ds (word (16 * i + 4)))) s = ds_r i /\
      read (memory :> bytes32 (word_add ds (word (16 * i + 8)))) s = ds_live i`;;

let eq_told_ro_mem = new_definition
 `eq_told_ro_mem (told:int64) (ntold:int64) (told_l:num->int32) (told_r:num->int32) (s:x86state) <=>
    !i:num. i < val ntold ==>
      read (memory :> bytes32 (word_add told (word (8 * i)))) s = told_l i /\
      read (memory :> bytes32 (word_add told (word (8 * i + 4)))) s = told_r i`;;
let () = ro_mem_defs := eq_ds_ro_mem :: eq_told_ro_mem :: !ro_mem_defs;;

let eq_sep_told_spec = new_recursive_definition num_RECURSION
 `(eq_sep_told_spec 0 nsteps df eqv bubble_en uf cap_uf uf_fn
                    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                    capwork fuel_en mask told_l told_r idx gen pkey_fn pgen_fn fuel =
     (word 1:int64, gen, pkey_fn, pgen_fn, fuel)) /\
  (eq_sep_told_spec (SUC rem_n) nsteps df eqv bubble_en uf cap_uf uf_fn
                    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                    capwork fuel_en mask told_l told_r idx gen pkey_fn pgen_fn fuel =
     let r = eq_same_rational_spec nsteps df eqv bubble_en uf cap_uf uf_fn
               kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
               capwork fuel_en mask gen pkey_fn pgen_fn fuel (told_l idx) (told_r idx) in
     let rc = FST r in
     let gen1 = FST (SND r) in
     let pk1 = FST (SND (SND r)) in
     let pg1 = FST (SND (SND (SND r))) in
     let fl1 = SND (SND (SND (SND r))) in
     if ival rc < &0 then (rc, gen1, pk1, pg1, fl1)
     else if ~(rc = word 0) then (word 0:int64, gen1, pk1, pg1, fl1)
     else eq_sep_told_spec rem_n nsteps df eqv bubble_en uf cap_uf uf_fn
            kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
            capwork fuel_en mask told_l told_r (SUC idx) gen1 pk1 pg1 fl1)`;;

let eq_sep_told_halts = new_recursive_definition num_RECURSION
 `(eq_sep_told_halts 0 nsteps df eqv bubble_en uf cap_uf uf_fn
                     kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                     capwork fuel_en mask told_l told_r idx gen pkey_fn pgen_fn fuel <=> T) /\
  (eq_sep_told_halts (SUC rem_n) nsteps df eqv bubble_en uf cap_uf uf_fn
                     kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                     capwork fuel_en mask told_l told_r idx gen pkey_fn pgen_fn fuel <=>
     eq_same_rational_halts nsteps df eqv bubble_en uf cap_uf uf_fn
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       capwork fuel_en mask gen pkey_fn pgen_fn fuel (told_l idx) (told_r idx) /\
     (let r = eq_same_rational_spec nsteps df eqv bubble_en uf cap_uf uf_fn
                kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                capwork fuel_en mask gen pkey_fn pgen_fn fuel (told_l idx) (told_r idx) in
      let rc = FST r in
      if ival rc < &0 \/ ~(rc = word 0) then T
      else eq_sep_told_halts rem_n nsteps df eqv bubble_en uf cap_uf uf_fn
             kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
             capwork fuel_en mask told_l told_r (SUC idx)
             (FST (SND r)) (FST (SND (SND r))) (FST (SND (SND (SND r)))) (SND (SND (SND (SND r))))))`;;

let eq_sep_ds_spec = new_recursive_definition num_RECURSION
 `(eq_sep_ds_spec 0 nsteps df eqv bubble_en uf cap_uf uf_fn
                  kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                  capwork fuel_en mask ds_l ds_r (ds_live:num->int32) told_l told_r ntold
                  idx gen pkey_fn pgen_fn fuel =
     eq_sep_told_spec (val ntold) nsteps df eqv bubble_en uf cap_uf uf_fn
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       capwork fuel_en mask told_l told_r 0 gen pkey_fn pgen_fn fuel) /\
  (eq_sep_ds_spec (SUC rem_n) nsteps df eqv bubble_en uf cap_uf uf_fn
                  kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                  capwork fuel_en mask ds_l ds_r ds_live told_l told_r ntold
                  idx gen pkey_fn pgen_fn fuel =
     if ds_live idx = word 0 then
       eq_sep_ds_spec rem_n nsteps df eqv bubble_en uf cap_uf uf_fn
         kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
         capwork fuel_en mask ds_l ds_r ds_live told_l told_r ntold
         (SUC idx) gen pkey_fn pgen_fn fuel
     else
       let r = eq_same_rational_spec nsteps df eqv bubble_en uf cap_uf uf_fn
                 kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                 capwork fuel_en mask gen pkey_fn pgen_fn fuel (ds_l idx) (ds_r idx) in
       let rc = FST r in
       let gen1 = FST (SND r) in
       let pk1 = FST (SND (SND r)) in
       let pg1 = FST (SND (SND (SND r))) in
       let fl1 = SND (SND (SND (SND r))) in
       if ival rc < &0 then (rc, gen1, pk1, pg1, fl1)
       else if ~(rc = word 0) then (word 0:int64, gen1, pk1, pg1, fl1)
       else eq_sep_ds_spec rem_n nsteps df eqv bubble_en uf cap_uf uf_fn
              kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
              capwork fuel_en mask ds_l ds_r ds_live told_l told_r ntold
              (SUC idx) gen1 pk1 pg1 fl1)`;;

let eq_sep_ds_halts = new_recursive_definition num_RECURSION
 `(eq_sep_ds_halts 0 nsteps df eqv bubble_en uf cap_uf uf_fn
                   kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                   capwork fuel_en mask ds_l ds_r (ds_live:num->int32) told_l told_r ntold
                   idx gen pkey_fn pgen_fn fuel <=>
     eq_sep_told_halts (val ntold) nsteps df eqv bubble_en uf cap_uf uf_fn
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       capwork fuel_en mask told_l told_r 0 gen pkey_fn pgen_fn fuel) /\
  (eq_sep_ds_halts (SUC rem_n) nsteps df eqv bubble_en uf cap_uf uf_fn
                   kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                   capwork fuel_en mask ds_l ds_r ds_live told_l told_r ntold
                   idx gen pkey_fn pgen_fn fuel <=>
     if ds_live idx = word 0 then
       eq_sep_ds_halts rem_n nsteps df eqv bubble_en uf cap_uf uf_fn
         kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
         capwork fuel_en mask ds_l ds_r ds_live told_l told_r ntold
         (SUC idx) gen pkey_fn pgen_fn fuel
     else
       eq_same_rational_halts nsteps df eqv bubble_en uf cap_uf uf_fn
         kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
         capwork fuel_en mask gen pkey_fn pgen_fn fuel (ds_l idx) (ds_r idx) /\
       (let r = eq_same_rational_spec nsteps df eqv bubble_en uf cap_uf uf_fn
                  kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                  capwork fuel_en mask gen pkey_fn pgen_fn fuel (ds_l idx) (ds_r idx) in
        let rc = FST r in
        if ival rc < &0 \/ ~(rc = word 0) then T
        else eq_sep_ds_halts rem_n nsteps df eqv bubble_en uf cap_uf uf_fn
               kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
               capwork fuel_en mask ds_l ds_r ds_live told_l told_r ntold
               (SUC idx) (FST (SND r)) (FST (SND (SND r))) (FST (SND (SND (SND r)))) (SND (SND (SND (SND r))))))`;;

let eq_separated_rational_spec = new_definition
 `eq_separated_rational_spec nsteps df eqv bubble_en uf cap_uf uf_fn
                             kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                             capwork fuel_en mask nds ds_l ds_r ds_live ntold told_l told_r
                             gen pkey_fn pgen_fn fuel =
    eq_sep_ds_spec (val nds) nsteps df eqv bubble_en uf cap_uf uf_fn
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capwork fuel_en mask ds_l ds_r ds_live told_l told_r ntold 0 gen pkey_fn pgen_fn fuel`;;

let eq_separated_rational_halts = new_definition
 `eq_separated_rational_halts nsteps df eqv bubble_en uf cap_uf uf_fn
                              kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                              capwork fuel_en mask nds ds_l ds_r ds_live ntold told_l told_r
                              gen pkey_fn pgen_fn fuel <=>
    eq_sep_ds_halts (val nds) nsteps df eqv bubble_en uf cap_uf uf_fn
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capwork fuel_en mask ds_l ds_r ds_live told_l told_r ntold 0 gen pkey_fn pgen_fn fuel`;;

let eq_sep_write_frame = new_definition
 `eq_sep_write_frame (stackpointer:int64) (vm:int64) (work:int64) (pairs:int64)
                     (capwork:int64) (mask:int64) =
    (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11;
                RBX; RBP; R12; R13; R14; R15] ,,
     MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes (word_sub stackpointer (word 160), 160);
                memory :> bytes (work, 4 * val capwork);
                memory :> bytes (pairs, 16 * (val mask + 1))] ,,
     MAYCHANGE [memory :> bytes64 (word_add vm (word 144))] ,,
     MAYCHANGE [memory :> bytes32 (word_add vm (word 172))] ,,
     MAYCHANGE [events])`;;

let eq_sep_nonoverlap = new_definition
 `eq_sep_nonoverlap (pc:num) (vm:int64) (eqv:int64) (nodes:int64) (argv:int64)
                    (bind_p:int64) (env_p:int64) (work:int64) (pairs:int64) (uf:int64)
                    (ds:int64) (told:int64)
                    (nnodes:int32) (nargv:num) (capbind:int32) (capenv:int32)
                    (capwork:int64) (mask:int64) (cap_uf:int64) (nds:int64) (ntold:int64)
                    (stackpointer:int64) <=>
    let sp_r = (word_sub stackpointer (word 160), 168) in
    let vm_r = (vm, 232) in
    let work_r = (work, 4 * val capwork) in
    let pairs_r = (pairs, 16 * (val mask + 1)) in
    let ds_r = (ds, 16 * val nds) in
    let told_r = (told, 8 * val ntold) in
    eq_same_nonoverlap pc vm eqv nodes argv bind_p env_p work pairs uf
      nnodes nargv capbind capenv capwork mask cap_uf (word_sub stackpointer (word 48)) /\
    nonoverlapping (word pc, 5475) sp_r /\
    nonoverlapping sp_r vm_r /\ nonoverlapping sp_r (eqv, 96) /\
    nonoverlapping sp_r (nodes, 40 * val nnodes) /\ nonoverlapping sp_r (argv, 4 * nargv) /\
    nonoverlapping sp_r (bind_p, 4 * val capbind) /\ nonoverlapping sp_r (env_p, 4 * val capenv) /\
    nonoverlapping sp_r work_r /\ nonoverlapping sp_r pairs_r /\
    nonoverlapping sp_r (uf, 4 * val cap_uf) /\
    nonoverlapping sp_r ds_r /\ nonoverlapping vm_r ds_r /\
    nonoverlapping work_r ds_r /\ nonoverlapping pairs_r ds_r /\
    nonoverlapping sp_r told_r /\ nonoverlapping vm_r told_r /\
    nonoverlapping work_r told_r /\ nonoverlapping pairs_r told_r`;;

let TCALC_X86_EQ_SEPARATED_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x0e48)) tcalc_x86_eq_separated_rational_mc /\
            read RIP s = word (pc + 0x0ed0) /\
            read RSP s = word_sub stackpointer (word 40) /\
            read RAX s = rv /\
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
            read R12 s = r12_0 /\ read R13 s = r13_0 /\ read R14 s = r14_0)
       (MAYCHANGE [RIP; RSP; RBX; RBP; R12; R13; R14] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_sp = pc + 0x0e48` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x088)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN REWRITE_TAC[ARITH_RULE `(pc + 3656) + 136 = pc + 3792`]; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (1--6) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY SAFE_MONOTONE_MAYCHANGE_TAC);;

let TCALC_X86_EQ_SEP_TOLD_LOOP = prove
 (`!rem_n nsteps pc vm eqv nodes argv bind_p env_p work pairs uf ds told
    nnodes nargv capbind capenv capwork mask cap_uf nds ntold fuel_en bubble_en
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn bind_fn env_fn uf_fn
    told_l told_r idx gen pkey_fn pgen_fn fuel stackpointer r15_0.
     let df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn in
     idx + rem_n = val ntold /\ ~(eqv = word 0) /\
     nargv < 2 EXP 32 /\ 4 * val capwork <= 2 EXP 64 /\ 16 * (val mask + 1) <= 2 EXP 64 /\
     4 * val cap_uf <= 2 EXP 64 /\ 8 * val ntold <= 2 EXP 64 /\
     (!i. i < val ntold ==> val (told_l i) < val nnodes /\ val (told_r i) < val nnodes) /\
     (!u:int32. val u < val nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
     (!j:int32. val j < nargv ==> val (argv_fn j) < val nnodes) /\
     (!i. i < val capbind /\ ~(bind_fn i = word 0) ==> val (bind_fn i) < val nnodes) /\
     (!i. i < val capenv /\ ~(env_fn i = word 0) ==> val (env_fn i) < val nnodes) /\
     (!u:int32. val u < val nnodes ==> val (df u) < val nnodes) /\
     eq_sep_nonoverlap pc vm eqv nodes argv bind_p env_p work pairs uf ds told
       nnodes nargv capbind capenv capwork mask cap_uf nds ntold stackpointer /\
     eq_sep_told_halts rem_n nsteps df eqv bubble_en uf cap_uf uf_fn
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       capwork fuel_en mask told_l told_r idx gen pkey_fn pgen_fn fuel
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x0e9c) /\
                read RSP s = word_sub stackpointer (word 40) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = word idx /\ read R13 s = ntold /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 56))) s = told /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes64 eqv) s = uf /\
                read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                eq_uf_mem uf cap_uf uf_fn s /\
                eq_told_ro_mem told ntold told_l told_r s)
           (\s. let res = eq_sep_told_spec rem_n nsteps df eqv bubble_en uf cap_uf uf_fn
                            kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                            capwork fuel_en mask told_l told_r idx gen pkey_fn pgen_fn fuel in
                read RIP s = word (pc + 0x0ed0) /\
                read RSP s = word_sub stackpointer (word 40) /\
                read RAX s = FST res /\ read R15 s = r15_0 /\
                read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND res) /\
                read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND (SND res))) /\
                eq_pairs_mem pairs mask (FST (SND (SND res))) (FST (SND (SND (SND res)))) s)
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R15] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 160), 120);
                       memory :> bytes (work, 4 * val capwork);
                       memory :> bytes (pairs, 16 * (val mask + 1))] ,,
            MAYCHANGE [memory :> bytes64 (word_add vm (word 144))] ,,
            MAYCHANGE [memory :> bytes32 (word_add vm (word 172))] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_sep_told_halts; eq_sep_told_spec; SOME_FLAGS; LET_DEF; LET_END_DEF; FST; SND] THEN
  STRIP_TAC THENL [
    SUBGOAL_THEN `val (word idx:int64) = idx /\ idx = val (ntold:int64)` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC (ISPEC `ntold:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC]; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SEPARATED_RATIONAL) THEN
    ABBREV_TAC `pc_sp = pc + 0x0e48` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x054)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN REWRITE_TAC[ARITH_RULE `(pc + 3656) + 84 = pc + 3740`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN
    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sp" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
    (* Inductive step: idx < val ntold *)
    ABBREV_TAC `df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn` THEN
    ABBREV_TAC `a:int32 = told_l (idx:num)` THEN
    ABBREV_TAC `b:int32 = told_r (idx:num)` THEN
    ABBREV_TAC `sr = eq_same_rational_spec nsteps df eqv bubble_en uf cap_uf uf_fn
                       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                       capwork fuel_en mask gen pkey_fn pgen_fn fuel a b` THEN
    ABBREV_TAC `rc = FST (sr:int64#int32#(int64->int64)#(int64->int32)#int64)` THEN
    ABBREV_TAC `gen1 = FST (SND (sr:int64#int32#(int64->int64)#(int64->int32)#int64))` THEN
    ABBREV_TAC `pk1 = FST (SND (SND (sr:int64#int32#(int64->int64)#(int64->int32)#int64)))` THEN
    ABBREV_TAC `pg1 = FST (SND (SND (SND (sr:int64#int32#(int64->int64)#(int64->int32)#int64))))` THEN
    ABBREV_TAC `fl1 = SND (SND (SND (SND (sr:int64#int32#(int64->int64)#(int64->int32)#int64))))` THEN
    MAP_EVERY (fun v ->
      FIRST_X_ASSUM (fun h ->
        if is_eq (concl h) && is_var (rhs (concl h)) && fst (dest_var (rhs (concl h))) = v
        then RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h
        else fail())) ["df"; "a"; "b"; "sr"; "rc"; "gen1"; "pk1"; "pg1"; "fl1"] THEN
    SUBGOAL_THEN `idx < val (ntold:int64) /\ val (word idx:int64) = idx /\
                  val (a:int32) < val (nnodes:int32) /\ val (b:int32) < val nnodes /\
                  word_add (word idx:int64) (word 1) = word (SUC idx) /\
                  word_add (word_add told (word (8 * idx))) (word 4) = word_add told (word (8 * idx + 4))`
      STRIP_ASSUME_TAC THENL [
      MP_TAC (ISPEC `ntold:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN DISCH_TAC THEN
      SUBGOAL_THEN `idx < val (ntold:int64)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REPEAT CONJ_TAC THEN TRY (ASM_ARITH_TAC THEN NO_TAC) THENL [
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
        EXPAND_DROP_TAC "a" THEN
        FIRST_X_ASSUM (MP_TAC o SPEC `idx:num` o check (fun th -> is_forall (concl th) && can (find_term ((=) `told_l:num->int32`)) (concl th))) THEN
        ASM_SIMP_TAC[];
        EXPAND_DROP_TAC "b" THEN
        FIRST_X_ASSUM (MP_TAC o SPEC `idx:num` o check (fun th -> is_forall (concl th) && can (find_term ((=) `told_l:num->int32`)) (concl th))) THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[ADD1; WORD_ADD];
        REWRITE_TAC[EQ_WORD_ADD_4_MUL_8]
      ]; ALL_TAC
    ] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x0eb9`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 40) /\
          read RBX s = vm /\ read RBP s = eqv /\
          read R12 s = word idx /\ read R13 s = ntold /\ read R15 s = r15_0 /\
          read RAX s = rc /\
          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
          read (memory :> bytes64 (word_add vm (word 56))) s = told /\
          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
          read (memory :> bytes64 (word_add vm (word 144))) s = fl1 /\
          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
          read (memory :> bytes32 (word_add vm (word 172))) s = gen1 /\
          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
          read (memory :> bytes64 eqv) s = uf /\
          read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
          read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
          eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
          eq_pairs_mem pairs mask pk1 pg1 s /\
          eq_uf_mem uf cap_uf uf_fn s /\
          eq_told_ro_mem told ntold told_l told_r s` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc + 0x0991`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 48) /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x0eb9) /\
            read RDI s = vm /\ read RSI s = eqv /\ read EDX s = a /\ read ECX s = b /\
            read RBX s = vm /\ read RBP s = eqv /\
            read R12 s = word idx /\ read R13 s = ntold /\ read R15 s = r15_0 /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 56))) s = told /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
            read (memory :> bytes64 eqv) s = uf /\
            read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
            read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
            eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
            eq_uf_mem uf cap_uf uf_fn s /\
            eq_told_ro_mem told ntold told_l told_r s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SEPARATED_RATIONAL) THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `eq_told_ro_mem`)) (concl th) then
            STRIP_ASSUME_TAC (MP (SPEC `idx:num` (REWRITE_RULE[eq_told_ro_mem] th)) (ASSUME `idx < val (ntold:int64)`))
          else fail()) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[eq_sep_nonoverlap; LET_DEF; LET_END_DEF]) THEN
        ABBREV_TAC `pc_sp = pc + 0x0e48` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x054)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN REWRITE_TAC[ARITH_RULE `(pc + 3656) + 84 = pc + 3740`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (3--8) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `160`)) THEN
        REWRITE_TAC (stack_frame_rews `160`) THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_sp" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_sp" THEN REWRITE_TAC[ARITH_RULE `(pc + 3656) + 113 = pc + 3769`] THEN NO_TAC) THEN
        TRY (PRESERVE_REG32_TAC EDX THEN EXPAND_TAC "a" THEN REFL_TAC) THEN
        TRY (PRESERVE_REG32_TAC ECX THEN EXPAND_TAC "b" THEN REFL_TAC) THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_pairs_mem; eq_uf_mem; eq_told_ro_mem; LET_DEF; LET_END_DEF] THEN
             REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `160`;
        GHOST_INTRO_TAC `r14_v:int64` `read R14` THEN
        MP_TAC (SPECL [`nsteps:num`; `pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`;
                       `bind_p:int64`; `env_p:int64`; `work:int64`; `pairs:int64`; `uf:int64`;
                       `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `capwork:int64`;
                       `mask:int64`; `cap_uf:int64`; `fuel_en:int32`; `gen:int32`; `bubble_en:int32`;
                       `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                       `val_fn:int32->int64`; `argv_fn:int32->int32`; `bind_fn:num->int32`; `env_fn:num->int32`; `uf_fn:int32->int32`;
                       `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`; `a:int32`; `b:int32`;
                       `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x0eb9):int64`;
                       `vm:int64`; `eqv:int64`; `word idx:int64`; `ntold:int64`; `r14_v:int64`; `r15_0:int64`]
                      TCALC_X86_EQ_SAME_RATIONAL_CORRECT) THEN
        ANTS_TAC THENL
        [RULE_ASSUM_TAC (REWRITE_RULE[eq_sep_nonoverlap; LET_DEF; LET_END_DEF]) THEN
         ASM_REWRITE_TAC[LET_DEF; LET_END_DEF]; ALL_TAC] THEN
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[eq_same_write_frame; SOME_FLAGS] THEN
          RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `160`)) THEN
          REWRITE_TAC (stack_frame_rews `160`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN
          REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
          NORM_STACK_ASSUMS_TAC THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_same_write_frame; eq_sep_nonoverlap; eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `160`)) THEN
          REWRITE_TAC (stack_frame_rews `160`) THEN
          MAP_EVERY (fun v ->
            FIRST_ASSUM (fun h ->
              if is_eq (concl h) && is_var (rhs (concl h)) && fst (dest_var (rhs (concl h))) = v
              then RULE_ASSUM_TAC (REWRITE_RULE[h]) else fail())) ["df"; "sr"; "rc"; "gen1"; "pk1"; "pg1"; "fl1"] THEN
          ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_uf_mem; eq_told_ro_mem; LET_DEF; LET_END_DEF] THEN
               REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          ASM_MESON_TAC[]
        ]
      ];
      (* Branch on rc: < 0, != 0, = 0 *)
      ASM_CASES_TAC `ival (rc:int64) < &0` THENL [
        ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SEPARATED_RATIONAL) THEN
        ABBREV_TAC `pc_sp = pc + 0x0e48` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x071)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN REWRITE_TAC[ARITH_RULE `(pc + 3656) + 113 = pc + 3769`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
        ENSURES_FINAL_STATE_TAC THEN
        REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sp" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
        ASM_CASES_TAC `~(rc:int64 = word 0)` THENL [
          ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SEPARATED_RATIONAL) THEN
          ABBREV_TAC `pc_sp = pc + 0x0e48` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x071)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN REWRITE_TAC[ARITH_RULE `(pc + 3656) + 113 = pc + 3769`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC [3] THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC [4] THEN
          ENSURES_FINAL_STATE_TAC THEN
          REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sp" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
          SUBGOAL_THEN `rc:int64 = word 0` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
          TRY (FIRST_X_ASSUM (fun h ->
            if is_cond (concl h) && can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_sep_told_halts")) (concl h)
            then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_TAC
            else fail())) THEN
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x0e9c`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 40) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = word (SUC idx) /\ read R13 s = ntold /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 56))) s = told /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fl1 /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen1 /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes64 eqv) s = uf /\
                read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_pairs_mem pairs mask pk1 pg1 s /\
                eq_uf_mem uf cap_uf uf_fn s /\
                eq_told_ro_mem told ntold told_l told_r s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SEPARATED_RATIONAL) THEN
            ABBREV_TAC `pc_sp = pc + 0x0e48` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x071)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN REWRITE_TAC[ARITH_RULE `(pc + 3656) + 113 = pc + 3769`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC [3] THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (4--5) THEN
            ENSURES_FINAL_STATE_TAC THEN
            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sp" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
            FIRST_X_ASSUM (MP_TAC o SPECL
              [`nsteps:num`; `pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`;
               `bind_p:int64`; `env_p:int64`; `work:int64`; `pairs:int64`; `uf:int64`; `ds:int64`; `told:int64`;
               `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `capwork:int64`;
               `mask:int64`; `cap_uf:int64`; `nds:int64`; `ntold:int64`; `fuel_en:int32`; `bubble_en:int32`;
               `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
               `val_fn:int32->int64`; `argv_fn:int32->int32`; `bind_fn:num->int32`; `env_fn:num->int32`; `uf_fn:int32->int32`;
               `told_l:num->int32`; `told_r:num->int32`; `SUC idx`;
               `gen1:int32`; `pk1:int64->int64`; `pg1:int64->int32`; `fl1:int64`; `stackpointer:int64`; `r15_0:int64`]) THEN
            ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
            ANTS_TAC THENL [ASM_ARITH_TAC; IH_ENSURES_TAC]
          ]
        ]
      ]
    ]
  ]);;

let TCALC_X86_EQ_SEP_DS_LOOP = prove
 (`!rem_n nsteps pc vm eqv nodes argv bind_p env_p work pairs uf ds told
    nnodes nargv capbind capenv capwork mask cap_uf nds ntold fuel_en bubble_en
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn bind_fn env_fn uf_fn
    ds_l ds_r ds_live told_l told_r idx gen pkey_fn pgen_fn fuel stackpointer r15_0.
     let df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn in
     idx + rem_n = val nds /\ ~(eqv = word 0) /\
     nargv < 2 EXP 32 /\ 4 * val capwork <= 2 EXP 64 /\ 16 * (val mask + 1) <= 2 EXP 64 /\
     4 * val cap_uf <= 2 EXP 64 /\ 16 * val nds <= 2 EXP 64 /\ 8 * val ntold <= 2 EXP 64 /\
     (!i. i < val nds /\ ~(ds_live i = word 0) ==> val (ds_l i) < val nnodes /\ val (ds_r i) < val nnodes) /\
     (!i. i < val ntold ==> val (told_l i) < val nnodes /\ val (told_r i) < val nnodes) /\
     (!u:int32. val u < val nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
     (!j:int32. val j < nargv ==> val (argv_fn j) < val nnodes) /\
     (!i. i < val capbind /\ ~(bind_fn i = word 0) ==> val (bind_fn i) < val nnodes) /\
     (!i. i < val capenv /\ ~(env_fn i = word 0) ==> val (env_fn i) < val nnodes) /\
     (!u:int32. val u < val nnodes ==> val (df u) < val nnodes) /\
     eq_sep_nonoverlap pc vm eqv nodes argv bind_p env_p work pairs uf ds told
       nnodes nargv capbind capenv capwork mask cap_uf nds ntold stackpointer /\
     eq_sep_ds_halts rem_n nsteps df eqv bubble_en uf cap_uf uf_fn
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       capwork fuel_en mask ds_l ds_r ds_live told_l told_r ntold idx gen pkey_fn pgen_fn fuel
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x0e5d) /\
                read RSP s = word_sub stackpointer (word 40) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = word idx /\ read R13 s = nds /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 56))) s = told /\
                read (memory :> bytes64 (word_add vm (word 64))) s = ds /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 136))) s = ntold /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes64 eqv) s = uf /\
                read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                eq_uf_mem uf cap_uf uf_fn s /\
                eq_ds_ro_mem ds nds ds_l ds_r ds_live s /\
                eq_told_ro_mem told ntold told_l told_r s)
           (\s. let res = eq_sep_ds_spec rem_n nsteps df eqv bubble_en uf cap_uf uf_fn
                            kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                            capwork fuel_en mask ds_l ds_r ds_live told_l told_r ntold idx gen pkey_fn pgen_fn fuel in
                read RIP s = word (pc + 0x0ed0) /\
                read RSP s = word_sub stackpointer (word 40) /\
                read RAX s = FST res /\ read R15 s = r15_0 /\
                read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND res) /\
                read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND (SND res))) /\
                eq_pairs_mem pairs mask (FST (SND (SND res))) (FST (SND (SND (SND res)))) s)
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R15] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 160), 120);
                       memory :> bytes (work, 4 * val capwork);
                       memory :> bytes (pairs, 16 * (val mask + 1))] ,,
            MAYCHANGE [memory :> bytes64 (word_add vm (word 144))] ,,
            MAYCHANGE [memory :> bytes32 (word_add vm (word 172))] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_sep_ds_halts; eq_sep_ds_spec; SOME_FLAGS; LET_DEF; LET_END_DEF; FST; SND] THEN
  STRIP_TAC THENL [
    (* Base case: transition to .Lsep_told_init -> TOLD_LOOP *)
    SUBGOAL_THEN `val (word idx:int64) = idx /\ idx = val (nds:int64)` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC (ISPEC `nds:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC]; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x0e9c`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 40) /\
          read RBX s = vm /\ read RBP s = eqv /\
          read R12 s = word 0 /\ read R13 s = ntold /\ read R15 s = r15_0 /\
          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
          read (memory :> bytes64 (word_add vm (word 56))) s = told /\
          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
          read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
          read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
          read (memory :> bytes64 eqv) s = uf /\
          read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
          read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
          eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
          eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
          eq_uf_mem uf cap_uf uf_fn s /\
          eq_told_ro_mem told ntold told_l told_r s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SEPARATED_RATIONAL) THEN
      ABBREV_TAC `pc_sp = pc + 0x0e48` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x015)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN REWRITE_TAC[ARITH_RULE `(pc + 3656) + 21 = pc + 3677`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (3--4) THEN
      ENSURES_FINAL_STATE_TAC THEN
      REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sp" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
      MP_TAC (SPECL [`val (ntold:int64)`; `nsteps:num`; `pc:num`; `vm:int64`; `eqv:int64`;
                     `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                     `work:int64`; `pairs:int64`; `uf:int64`; `ds:int64`; `told:int64`;
                     `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                     `capwork:int64`; `mask:int64`; `cap_uf:int64`; `nds:int64`; `ntold:int64`;
                     `fuel_en:int32`; `bubble_en:int32`;
                     `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                     `val_fn:int32->int64`; `argv_fn:int32->int32`; `bind_fn:num->int32`; `env_fn:num->int32`; `uf_fn:int32->int32`;
                     `told_l:num->int32`; `told_r:num->int32`; `0`;
                     `gen:int32`; `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`; `stackpointer:int64`; `r15_0:int64`]
                    TCALC_X86_EQ_SEP_TOLD_LOOP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; ADD_CLAUSES]; ALL_TAC] THEN
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
      ]
    ];
    (* Inductive step: idx < val nds *)
    ABBREV_TAC `df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn` THEN
    POP_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h) THEN
    SUBGOAL_THEN `idx < val (nds:int64) /\ val (word idx:int64) = idx /\
                  word_add (word idx:int64) (word 1) = word (SUC idx) /\
                  word_shl (word idx:int64) 4 = word (16 * idx) /\
                  word_add (word_add ds (word (16 * idx))) (word 4) = word_add ds (word (16 * idx + 4)) /\
                  word_add (word_add ds (word (16 * idx))) (word 8) = word_add ds (word (16 * idx + 8))`
      STRIP_ASSUME_TAC THENL [
      MP_TAC (ISPEC `nds:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN DISCH_TAC THEN
      SUBGOAL_THEN `val (word idx:int64) = idx` ASSUME_TAC THENL
      [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REPEAT CONJ_TAC THEN TRY (ASM_ARITH_TAC THEN NO_TAC) THENL [
        REWRITE_TAC[ADD1; WORD_ADD];
        REWRITE_TAC[EQ_WORD_SHL_4_EQ_16] THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;
        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE
      ]; ALL_TAC
    ] THEN
    ASM_CASES_TAC `ds_live (idx:num) = (word 0:int32)` THENL [
      (* Inactive slot -> inc r12, recurse *)
      TRY (FIRST_X_ASSUM (fun h ->
        if is_cond (concl h) && can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_sep_ds_halts")) (concl h)
        then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_TAC
        else fail())) THEN
      ASM_REWRITE_TAC[] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x0e5d`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 40) /\
            read RBX s = vm /\ read RBP s = eqv /\
            read R12 s = word (SUC idx) /\ read R13 s = nds /\ read R15 s = r15_0 /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 56))) s = told /\
            read (memory :> bytes64 (word_add vm (word 64))) s = ds /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 136))) s = ntold /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
            read (memory :> bytes64 eqv) s = uf /\
            read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
            read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
            eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
            eq_uf_mem uf cap_uf uf_fn s /\
            eq_ds_ro_mem ds nds ds_l ds_r ds_live s /\
            eq_told_ro_mem told ntold told_l told_r s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SEPARATED_RATIONAL) THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `eq_ds_ro_mem`)) (concl th) then
            STRIP_ASSUME_TAC (MP (SPEC `idx:num` (REWRITE_RULE[eq_ds_ro_mem] th)) (ASSUME `idx < val (nds:int64)`))
          else fail()) THEN
        ABBREV_TAC `pc_sp = pc + 0x0e48` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x015)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN REWRITE_TAC[ARITH_RULE `(pc + 3656) + 21 = pc + 3677`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (3--7) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (8--9) THEN
        ENSURES_FINAL_STATE_TAC THEN
        REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sp" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM (MP_TAC o SPECL
          [`nsteps:num`; `pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`;
           `bind_p:int64`; `env_p:int64`; `work:int64`; `pairs:int64`; `uf:int64`; `ds:int64`; `told:int64`;
           `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `capwork:int64`;
           `mask:int64`; `cap_uf:int64`; `nds:int64`; `ntold:int64`; `fuel_en:int32`; `bubble_en:int32`;
           `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
           `val_fn:int32->int64`; `argv_fn:int32->int32`; `bind_fn:num->int32`; `env_fn:num->int32`; `uf_fn:int32->int32`;
           `ds_l:num->int32`; `ds_r:num->int32`; `ds_live:num->int32`; `told_l:num->int32`; `told_r:num->int32`;
           `SUC idx`; `gen:int32`; `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`; `stackpointer:int64`; `r15_0:int64`]) THEN
        ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; IH_ENSURES_TAC]
      ];
      (* Active disequation slot -> call same_rational *)
      TRY (FIRST_X_ASSUM (fun h ->
        if is_cond (concl h) && can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_sep_ds_halts")) (concl h)
        then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC
        else fail())) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `a:int32 = ds_l (idx:num)` THEN
      ABBREV_TAC `b:int32 = ds_r (idx:num)` THEN
      ABBREV_TAC `sr = eq_same_rational_spec nsteps df eqv bubble_en uf cap_uf uf_fn
                         kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                         capwork fuel_en mask gen pkey_fn pgen_fn fuel a b` THEN
      ABBREV_TAC `rc = FST (sr:int64#int32#(int64->int64)#(int64->int32)#int64)` THEN
      ABBREV_TAC `gen1 = FST (SND (sr:int64#int32#(int64->int64)#(int64->int32)#int64))` THEN
      ABBREV_TAC `pk1 = FST (SND (SND (sr:int64#int32#(int64->int64)#(int64->int32)#int64)))` THEN
      ABBREV_TAC `pg1 = FST (SND (SND (SND (sr:int64#int32#(int64->int64)#(int64->int32)#int64))))` THEN
      ABBREV_TAC `fl1 = SND (SND (SND (SND (sr:int64#int32#(int64->int64)#(int64->int32)#int64))))` THEN
      MAP_EVERY (fun v ->
        FIRST_X_ASSUM (fun h ->
          if is_eq (concl h) && is_var (rhs (concl h)) && fst (dest_var (rhs (concl h))) = v
          then RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h
          else fail())) ["a"; "b"; "sr"; "rc"; "gen1"; "pk1"; "pg1"; "fl1"] THEN
      SUBGOAL_THEN `val (a:int32) < val (nnodes:int32) /\ val (b:int32) < val nnodes` STRIP_ASSUME_TAC THENL
      [MAP_EVERY EXPAND_DROP_TAC ["a"; "b"] THEN
       FIRST_X_ASSUM (MATCH_MP_TAC o check (fun th -> is_forall (concl th) && can (find_term ((=) `ds_l:num->int32`)) (concl th))) THEN
       ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x0e86`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 40) /\
            read RBX s = vm /\ read RBP s = eqv /\
            read R12 s = word idx /\ read R13 s = nds /\ read R15 s = r15_0 /\
            read RAX s = rc /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 56))) s = told /\
            read (memory :> bytes64 (word_add vm (word 64))) s = ds /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 136))) s = ntold /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fl1 /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 172))) s = gen1 /\
            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
            read (memory :> bytes64 eqv) s = uf /\
            read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
            read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
            eq_pairs_mem pairs mask pk1 pg1 s /\
            eq_uf_mem uf cap_uf uf_fn s /\
            eq_ds_ro_mem ds nds ds_l ds_r ds_live s /\
            eq_told_ro_mem told ntold told_l told_r s` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x0991`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 48) /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x0e86) /\
              read RDI s = vm /\ read RSI s = eqv /\ read EDX s = a /\ read ECX s = b /\
              read RBX s = vm /\ read RBP s = eqv /\
              read R12 s = word idx /\ read R13 s = nds /\ read R15 s = r15_0 /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 56))) s = told /\
              read (memory :> bytes64 (word_add vm (word 64))) s = ds /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 136))) s = ntold /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              read (memory :> bytes64 eqv) s = uf /\
              read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
              read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
              eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
              eq_uf_mem uf cap_uf uf_fn s /\
              eq_ds_ro_mem ds nds ds_l ds_r ds_live s /\
              eq_told_ro_mem told ntold told_l told_r s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SEPARATED_RATIONAL) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `eq_ds_ro_mem`)) (concl th) then
              STRIP_ASSUME_TAC (MP (SPEC `idx:num` (REWRITE_RULE[eq_ds_ro_mem] th)) (ASSUME `idx < val (nds:int64)`))
            else fail()) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_sep_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          ABBREV_TAC `pc_sp = pc + 0x0e48` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x015)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN REWRITE_TAC[ARITH_RULE `(pc + 3656) + 21 = pc + 3677`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (3--7) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (8--12) THEN
          ENSURES_FINAL_STATE_TAC THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
          RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `160`)) THEN
          REWRITE_TAC (stack_frame_rews `160`) THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_sp" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_sp" THEN REWRITE_TAC[ARITH_RULE `(pc + 3656) + 62 = pc + 3718`] THEN NO_TAC) THEN
          TRY (PRESERVE_REG32_TAC EDX THEN EXPAND_TAC "a" THEN REFL_TAC) THEN
          TRY (PRESERVE_REG32_TAC ECX THEN EXPAND_TAC "b" THEN REFL_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_pairs_mem; eq_uf_mem; eq_ds_ro_mem; eq_told_ro_mem; LET_DEF; LET_END_DEF] THEN
               REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `160`;
          GHOST_INTRO_TAC `r14_v:int64` `read R14` THEN
          MP_TAC (SPECL [`nsteps:num`; `pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`;
                         `bind_p:int64`; `env_p:int64`; `work:int64`; `pairs:int64`; `uf:int64`;
                         `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `capwork:int64`;
                         `mask:int64`; `cap_uf:int64`; `fuel_en:int32`; `gen:int32`; `bubble_en:int32`;
                         `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                         `val_fn:int32->int64`; `argv_fn:int32->int32`; `bind_fn:num->int32`; `env_fn:num->int32`; `uf_fn:int32->int32`;
                         `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`; `a:int32`; `b:int32`;
                         `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x0e86):int64`;
                         `vm:int64`; `eqv:int64`; `word idx:int64`; `nds:int64`; `r14_v:int64`; `r15_0:int64`]
                        TCALC_X86_EQ_SAME_RATIONAL_CORRECT) THEN
          ANTS_TAC THENL
          [RULE_ASSUM_TAC (REWRITE_RULE[eq_sep_nonoverlap; LET_DEF; LET_END_DEF]) THEN
           ASM_REWRITE_TAC[LET_DEF; LET_END_DEF]; ALL_TAC] THEN
          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
            REWRITE_TAC[eq_same_write_frame; SOME_FLAGS] THEN
            RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `160`)) THEN
            REWRITE_TAC (stack_frame_rews `160`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN
            REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
            NORM_STACK_ASSUMS_TAC THEN
            RULE_ASSUM_TAC (REWRITE_RULE[eq_same_write_frame; eq_sep_nonoverlap; eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
            RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `160`)) THEN
            REWRITE_TAC (stack_frame_rews `160`) THEN
            MAP_EVERY (fun v ->
              FIRST_ASSUM (fun h ->
                if is_eq (concl h) && is_var (rhs (concl h)) && fst (dest_var (rhs (concl h))) = v
                then RULE_ASSUM_TAC (REWRITE_RULE[h]) else fail())) ["df"; "sr"; "rc"; "gen1"; "pk1"; "pg1"; "fl1"] THEN
            ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_uf_mem; eq_ds_ro_mem; eq_told_ro_mem; LET_DEF; LET_END_DEF] THEN
                 REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            ASM_MESON_TAC[]
          ]
        ];
        ASM_CASES_TAC `ival (rc:int64) < &0` THENL [
          ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SEPARATED_RATIONAL) THEN
          ABBREV_TAC `pc_sp = pc + 0x0e48` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x03e)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN REWRITE_TAC[ARITH_RULE `(pc + 3656) + 62 = pc + 3718`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
          ENSURES_FINAL_STATE_TAC THEN
          REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sp" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
          ASM_CASES_TAC `~(rc:int64 = word 0)` THENL [
            ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SEPARATED_RATIONAL) THEN
            ABBREV_TAC `pc_sp = pc + 0x0e48` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x03e)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN REWRITE_TAC[ARITH_RULE `(pc + 3656) + 62 = pc + 3718`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC [3] THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC [4] THEN
            ENSURES_FINAL_STATE_TAC THEN
            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sp" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
            SUBGOAL_THEN `rc:int64 = word 0` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
            TRY (FIRST_X_ASSUM (fun h ->
              if is_cond (concl h) && can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_sep_ds_halts")) (concl h)
              then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_TAC
              else fail())) THEN
            ASM_REWRITE_TAC[] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x0e5d`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 40) /\
                  read RBX s = vm /\ read RBP s = eqv /\
                  read R12 s = word (SUC idx) /\ read R13 s = nds /\ read R15 s = r15_0 /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 56))) s = told /\
                  read (memory :> bytes64 (word_add vm (word 64))) s = ds /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 136))) s = ntold /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fl1 /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = gen1 /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  read (memory :> bytes64 eqv) s = uf /\
                  read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                  read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                  eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                  eq_pairs_mem pairs mask pk1 pg1 s /\
                  eq_uf_mem uf cap_uf uf_fn s /\
                  eq_ds_ro_mem ds nds ds_l ds_r ds_live s /\
                  eq_told_ro_mem told ntold told_l told_r s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SEPARATED_RATIONAL) THEN
              ABBREV_TAC `pc_sp = pc + 0x0e48` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x03e)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN REWRITE_TAC[ARITH_RULE `(pc + 3656) + 62 = pc + 3718`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC [3] THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (4--5) THEN
              ENSURES_FINAL_STATE_TAC THEN
              REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_sp" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
              FIRST_X_ASSUM (MP_TAC o SPECL
                [`nsteps:num`; `pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`;
                 `bind_p:int64`; `env_p:int64`; `work:int64`; `pairs:int64`; `uf:int64`; `ds:int64`; `told:int64`;
                 `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `capwork:int64`;
                 `mask:int64`; `cap_uf:int64`; `nds:int64`; `ntold:int64`; `fuel_en:int32`; `bubble_en:int32`;
                 `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                 `val_fn:int32->int64`; `argv_fn:int32->int32`; `bind_fn:num->int32`; `env_fn:num->int32`; `uf_fn:int32->int32`;
                 `ds_l:num->int32`; `ds_r:num->int32`; `ds_live:num->int32`; `told_l:num->int32`; `told_r:num->int32`;
                 `SUC idx`; `gen1:int32`; `pk1:int64->int64`; `pg1:int64->int32`; `fl1:int64`; `stackpointer:int64`; `r15_0:int64`]) THEN
              ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
              ANTS_TAC THENL [ASM_ARITH_TAC; IH_ENSURES_TAC]
            ]
          ]
        ]
      ]
    ]
  ]);;

let TCALC_X86_EQ_SEPARATED_RATIONAL_CORRECT = prove
 (`!nsteps pc vm eqv nodes argv bind_p env_p work pairs uf ds told
    nnodes nargv capbind capenv capwork mask cap_uf nds ntold fuel_en bubble_en
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn bind_fn env_fn uf_fn
    ds_l ds_r ds_live told_l told_r gen pkey_fn pgen_fn fuel
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     let df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn in
     ~(eqv = word 0) /\
     nargv < 2 EXP 32 /\ 4 * val capwork <= 2 EXP 64 /\ 16 * (val mask + 1) <= 2 EXP 64 /\
     4 * val cap_uf <= 2 EXP 64 /\ 16 * val nds <= 2 EXP 64 /\ 8 * val ntold <= 2 EXP 64 /\
     (!i. i < val nds /\ ~(ds_live i = word 0) ==> val (ds_l i) < val nnodes /\ val (ds_r i) < val nnodes) /\
     (!i. i < val ntold ==> val (told_l i) < val nnodes /\ val (told_r i) < val nnodes) /\
     (!u:int32. val u < val nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
     (!j:int32. val j < nargv ==> val (argv_fn j) < val nnodes) /\
     (!i. i < val capbind /\ ~(bind_fn i = word 0) ==> val (bind_fn i) < val nnodes) /\
     (!i. i < val capenv /\ ~(env_fn i = word 0) ==> val (env_fn i) < val nnodes) /\
     (!u:int32. val u < val nnodes ==> val (df u) < val nnodes) /\
     eq_sep_nonoverlap pc vm eqv nodes argv bind_p env_p work pairs uf ds told
       nnodes nargv capbind capenv capwork mask cap_uf nds ntold stackpointer /\
     eq_separated_rational_halts nsteps df eqv bubble_en uf cap_uf uf_fn
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       capwork fuel_en mask nds ds_l ds_r ds_live ntold told_l told_r gen pkey_fn pgen_fn fuel
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x0e48) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read RSI s = eqv /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 56))) s = told /\
                read (memory :> bytes64 (word_add vm (word 64))) s = ds /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 136))) s = ntold /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes64 eqv) s = uf /\
                read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
                read (memory :> bytes64 (word_add eqv (word 32))) s = nds /\
                read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                eq_uf_mem uf cap_uf uf_fn s /\
                eq_ds_ro_mem ds nds ds_l ds_r ds_live s /\
                eq_told_ro_mem told ntold told_l told_r s)
           (\s. let res = eq_separated_rational_spec nsteps df eqv bubble_en uf cap_uf uf_fn
                            kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                            capwork fuel_en mask nds ds_l ds_r ds_live ntold told_l told_r
                            gen pkey_fn pgen_fn fuel in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND res) /\
                read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND (SND res))) /\
                eq_pairs_mem pairs mask (FST (SND (SND res))) (FST (SND (SND (SND res)))) s)
           (eq_sep_write_frame stackpointer vm work pairs capwork mask)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[eq_separated_rational_spec; eq_separated_rational_halts; eq_sep_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF; FST; SND] THEN
  STRIP_TAC THEN
  ABBREV_TAC `df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn` THEN
  POP_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h) THEN
  ABBREV_TAC `res = eq_sep_ds_spec (val (nds:int64)) nsteps df eqv bubble_en uf cap_uf uf_fn
                      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                      capwork fuel_en mask ds_l ds_r ds_live told_l told_r (ntold:int64) 0 gen pkey_fn pgen_fn fuel` THEN
  ENSURES_SEQUENCE_TAC `pc + 0x0ed0`
   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
        read RSP s = word_sub stackpointer (word 40) /\
        read RAX s = FST res /\ read R15 s = r15_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND res) /\
        read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND (SND res))) /\
        eq_pairs_mem pairs mask (FST (SND (SND res))) (FST (SND (SND (SND res)))) s` THEN
  CONJ_TAC THENL [
    ENSURES_SEQUENCE_TAC `pc + 0x0e5d`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 40) /\
          read RBX s = vm /\ read RBP s = eqv /\
          read R12 s = word 0 /\ read R13 s = nds /\ read R15 s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
          read (memory :> bytes64 (word_add vm (word 56))) s = told /\
          read (memory :> bytes64 (word_add vm (word 64))) s = ds /\
          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
          read (memory :> bytes64 (word_add vm (word 136))) s = ntold /\
          read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
          read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
          read (memory :> bytes64 eqv) s = uf /\
          read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
          read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
          eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
          eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
          eq_uf_mem uf cap_uf uf_fn s /\
          eq_ds_ro_mem ds nds ds_l ds_r ds_live s /\
          eq_told_ro_mem told ntold told_l told_r s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_SEPARATED_RATIONAL) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[eq_sep_nonoverlap; LET_DEF; LET_END_DEF]) THEN
      ABBREV_TAC `pc_sp = pc + 0x0e48` THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_SEPARATED_RATIONAL_EXEC (1--9) THEN
      ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `160`)) THEN
      REWRITE_TAC (stack_frame_rews `160`) THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_sp" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_pairs_mem; eq_uf_mem; eq_ds_ro_mem; eq_told_ro_mem; LET_DEF; LET_END_DEF] THEN
           REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      STACK_MAYCHANGE_TAC `160`;
      MP_TAC (SPECL [`val (nds:int64)`; `nsteps:num`; `pc:num`; `vm:int64`; `eqv:int64`;
                     `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                     `work:int64`; `pairs:int64`; `uf:int64`; `ds:int64`; `told:int64`;
                     `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                     `capwork:int64`; `mask:int64`; `cap_uf:int64`; `nds:int64`; `ntold:int64`;
                     `fuel_en:int32`; `bubble_en:int32`;
                     `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                     `val_fn:int32->int64`; `argv_fn:int32->int32`; `bind_fn:num->int32`; `env_fn:num->int32`; `uf_fn:int32->int32`;
                     `ds_l:num->int32`; `ds_r:num->int32`; `ds_live:num->int32`; `told_l:num->int32`; `told_r:num->int32`;
                     `0`; `gen:int32`; `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`; `stackpointer:int64`; `r15_0:int64`]
                    TCALC_X86_EQ_SEP_DS_LOOP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; ADD_CLAUSES]; ALL_TAC] THEN
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN
        REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE[eq_sep_nonoverlap; eq_same_nonoverlap; LET_DEF; LET_END_DEF]) THEN
        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `160`)) THEN
        REWRITE_TAC (stack_frame_rews `160`) THEN
        MAP_EVERY (fun v ->
          FIRST_ASSUM (fun h ->
            if is_eq (concl h) && is_var (rhs (concl h)) && fst (dest_var (rhs (concl h))) = v
            then RULE_ASSUM_TAC (REWRITE_RULE[h]) else fail())) ["df"; "res"] THEN
        ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        ASM_MESON_TAC[]
      ]
    ];
    MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`;
                   `FST (res:int64#int32#(int64->int64)#(int64->int32)#int64)`]
                  TCALC_X86_EQ_SEPARATED_EPILOGUE) THEN
    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC BYTES_LOADED_EQ_SEPARATED_RATIONAL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `read memory s1 = read memory s0`
        (fun th -> ASSUME_TAC th THEN
          PURE_REWRITE_TAC[eq_pairs_mem; READ_COMPONENT_COMPOSE] THEN
          PURE_REWRITE_TAC[th] THEN
          PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM eq_pairs_mem; ETA_AX]) THENL
      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]]
    ]
  ]);;

let () = Printf.printf "[PROVED] eq_same_sep (same_rational 464B + separated_rational 145B + refl)\n%!";;
