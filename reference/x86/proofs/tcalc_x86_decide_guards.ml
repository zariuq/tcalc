(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_decide_guards            *)
(* Target: build/tcalc_x86_core.o, section .text slice [0xcc7 .. 0xcc7+386)  *)
(* Verifies all 7 native guard kinds (EQUAL, NONE, COUNT, ANY, DIFFERENT,    *)
(* LESS, LE) plus NEEDS_HOST (-7) fallback and *out_failed_idx reporting,    *)
(* composing same, possible, head_bucket, guard_count, and eval_arith.       *)
(* ========================================================================= *)

let tcalc_x86_decide_guards_mc =
  assert_elf_slice "tcalc_x86_decide_guards_mc" tcalc_x86_core_object 0xcc7
[
  0x53;                                     (* a64 (+0x0):  push   %rbx               *)
  0x55;                                     (* a65 (+0x1):  push   %rbp               *)
  0x41; 0x54;                               (* a66 (+0x2):  push   %r12               *)
  0x41; 0x55;                               (* a68 (+0x4):  push   %r13               *)
  0x41; 0x56;                               (* a6a (+0x6):  push   %r14               *)
  0x41; 0x57;                               (* a6c (+0x8):  push   %r15               *)
  0x48; 0x83; 0xec; 0x18;                   (* a6e (+0xa):  sub    $0x18,%rsp         *)
  0x48; 0x89; 0xfb;                         (* a72 (+0xe):  mov    %rdi,%rbx          *)
  0x49; 0x89; 0xf4;                         (* a75 (+0x11): mov    %rsi,%r12          *)
  0x49; 0x89; 0xd5;                         (* a78 (+0x14): mov    %rdx,%r13          *)
  0x49; 0x89; 0xce;                         (* a7b (+0x17): mov    %rcx,%r14          *)
  0x4d; 0x31; 0xff;                         (* a7e (+0x1a): xor    %r15,%r15          *)
  0x4d; 0x39; 0xef;                         (* a81 (+0x1d): cmp    %r13,%r15          *)
  0x0f; 0x83; 0x3e; 0x01; 0x00; 0x00;       (* a84 (+0x20): jae    bc8 (+0x164)       *)
  0x4c; 0x89; 0xfd;                         (* a8a (+0x26): mov    %r15,%rbp          *)
  0x48; 0xc1; 0xe5; 0x05;                   (* a8d (+0x29): shl    $0x5,%rbp          *)
  0x4c; 0x01; 0xe5;                         (* a91 (+0x2d): add    %r12,%rbp          *)
  0x8b; 0x45; 0x00;                         (* a94 (+0x30): mov    0x0(%rbp),%eax     *)
  0x83; 0xf8; 0x00;                         (* a97 (+0x33): cmp    $0x0,%eax          *)
  0x74; 0x32;                               (* a9a (+0x36): je     ace (+0x6a)        *)
  0x83; 0xf8; 0x01;                         (* a9c (+0x38): cmp    $0x1,%eax          *)
  0x74; 0x60;                               (* a9f (+0x3b): je     b01 (+0x9d)        *)
  0x83; 0xf8; 0x02;                         (* aa1 (+0x3d): cmp    $0x2,%eax          *)
  0x74; 0x62;                               (* aa4 (+0x40): je     b08 (+0xa4)        *)
  0x83; 0xf8; 0x05;                         (* aa6 (+0x42): cmp    $0x5,%eax          *)
  0x74; 0x65;                               (* aa9 (+0x45): je     b10 (+0xac)        *)
  0x83; 0xf8; 0x06;                         (* aab (+0x47): cmp    $0x6,%eax          *)
  0x74; 0x31;                               (* aae (+0x4a): je     ae1 (+0x7d)        *)
  0x83; 0xf8; 0x07;                         (* ab0 (+0x4c): cmp    $0x7,%eax          *)
  0x0f; 0x84; 0xb4; 0x00; 0x00; 0x00;       (* ab3 (+0x4f): je     b6d (+0x109)       *)
  0x83; 0xf8; 0x08;                         (* ab9 (+0x55): cmp    $0x8,%eax          *)
  0x0f; 0x84; 0xab; 0x00; 0x00; 0x00;       (* abc (+0x58): je     b6d (+0x109)       *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff; (* ac2 (+0x5e): mov    $-7,%rax           *)
  0xe9; 0x01; 0x01; 0x00; 0x00;             (* ac9 (+0x65): jmp    bcf (+0x16b)       *)
  0x48; 0x89; 0xdf;                         (* ace (+0x6a): mov    %rbx,%rdi          *)
  0x8b; 0x75; 0x08;                         (* ad1 (+0x6d): mov    0x8(%rbp),%esi     *)
  0x8b; 0x55; 0x0c;                         (* ad4 (+0x70): mov    0xc(%rbp),%edx     *)
  0xe8; 0xfb; 0xf6; 0xff; 0xff;             (* d3a (+0x73): call   43a <same>         *)
  0xe9; 0xda; 0x00; 0x00; 0x00;             (* adc (+0x78): jmp    bbb (+0x157)       *)
  0x48; 0x89; 0xdf;                         (* ae1 (+0x7d): mov    %rbx,%rdi          *)
  0x8b; 0x75; 0x08;                         (* ae4 (+0x80): mov    0x8(%rbp),%esi     *)
  0x8b; 0x55; 0x0c;                         (* ae7 (+0x83): mov    0xc(%rbp),%edx     *)
  0xe8; 0xb1; 0xfc; 0xff; 0xff;             (* d4d (+0x86): call   a03 <possible>     *)
  0x48; 0x85; 0xc0;                         (* aef (+0x8b): test   %rax,%rax          *)
  0x0f; 0x88; 0xd7; 0x00; 0x00; 0x00;       (* af2 (+0x8e): js     bcf (+0x16b)       *)
  0x48; 0x83; 0xf0; 0x01;                   (* af8 (+0x94): xor    $0x1,%rax          *)
  0xe9; 0xba; 0x00; 0x00; 0x00;             (* afc (+0x98): jmp    bbb (+0x157)       *)
  0x45; 0x31; 0xc9;                         (* b01 (+0x9d): xor    %r9d,%r9d          *)
  0x31; 0xc0;                               (* b04 (+0xa0): xor    %eax,%eax          *)
  0xeb; 0x10;                               (* b06 (+0xa2): jmp    b18 (+0xb4)        *)
  0x4c; 0x8b; 0x4d; 0x10;                   (* b08 (+0xa4): mov    0x10(%rbp),%r9     *)
  0x31; 0xc0;                               (* b0c (+0xa8): xor    %eax,%eax          *)
  0xeb; 0x08;                               (* b0e (+0xaa): jmp    b18 (+0xb4)        *)
  0x45; 0x31; 0xc9;                         (* b10 (+0xac): xor    %r9d,%r9d          *)
  0xb8; 0x01; 0x00; 0x00; 0x00;             (* b13 (+0xaf): mov    $0x1,%eax          *)
  0x83; 0x7d; 0x1c; 0x02;                   (* b18 (+0xb4): cmpl   $0x2,0x1c(%rbp)    *)
  0x74; 0x08;                               (* b1c (+0xb8): je     b26 (+0xc2)        *)
  0x8b; 0x75; 0x18;                         (* b1e (+0xba): mov    0x18(%rbp),%esi    *)
  0x8b; 0x55; 0x1c;                         (* b21 (+0xbd): mov    0x1c(%rbp),%edx    *)
  0xeb; 0x2b;                               (* b24 (+0xc0): jmp    b51 (+0xed)        *)
  0x89; 0x44; 0x24; 0x14;                   (* b26 (+0xc2): mov    %eax,0x14(%rsp)    *)
  0x48; 0x89; 0xdf;                         (* b2a (+0xc6): mov    %rbx,%rdi          *)
  0x8b; 0x75; 0x08;                         (* b2d (+0xc9): mov    0x8(%rbp),%esi     *)
  0x48; 0x8d; 0x54; 0x24; 0x10;             (* b30 (+0xcc): lea    0x10(%rsp),%rdx    *)
  0xe8; 0xfc; 0x01; 0x00; 0x00;             (* b35 (+0xd1): call   d36 <head_bucket>  *)
  0x89; 0xc6;                               (* b3a (+0xd6): mov    %eax,%esi          *)
  0x8b; 0x54; 0x24; 0x10;                   (* b3c (+0xd8): mov    0x10(%rsp),%edx    *)
  0x8b; 0x44; 0x24; 0x14;                   (* b40 (+0xdc): mov    0x14(%rsp),%eax    *)
  0x45; 0x31; 0xc9;                         (* b44 (+0xe0): xor    %r9d,%r9d          *)
  0x83; 0x7d; 0x00; 0x02;                   (* b47 (+0xe3): cmpl   $0x2,0x0(%rbp)     *)
  0x75; 0x04;                               (* b4b (+0xe7): jne    b51 (+0xed)        *)
  0x4c; 0x8b; 0x4d; 0x10;                   (* b4d (+0xe9): mov    0x10(%rbp),%r9     *)
  0x48; 0x83; 0xec; 0x10;                   (* b51 (+0xed): sub    $0x10,%rsp         *)
  0x89; 0x04; 0x24;                         (* b55 (+0xf1): mov    %eax,(%rsp)        *)
  0x48; 0x89; 0xdf;                         (* b58 (+0xf4): mov    %rbx,%rdi          *)
  0x8b; 0x4d; 0x04;                         (* b5b (+0xf7): mov    0x4(%rbp),%ecx     *)
  0x44; 0x8b; 0x45; 0x08;                   (* b5e (+0xfa): mov    0x8(%rbp),%r8d     *)
  0xe8; 0x4e; 0xfd; 0xff; 0xff;             (* b62 (+0xfe): call   8b5 <guard_count>  *)
  0x48; 0x83; 0xc4; 0x10;                   (* b67 (+0x103): add   $0x10,%rsp         *)
  0xeb; 0x4e;                               (* b6b (+0x107): jmp   bbb (+0x157)       *)
  0x48; 0x89; 0xdf;                         (* b6d (+0x109): mov   %rbx,%rdi          *)
  0x8b; 0x75; 0x08;                         (* b70 (+0x10c): mov   0x8(%rbp),%esi     *)
  0x48; 0x8d; 0x14; 0x24;                   (* b73 (+0x10f): lea   (%rsp),%rdx        *)
  0xe8; 0x63; 0xfc; 0xff; 0xff;             (* b77 (+0x113): call  7df <eval_arith>   *)
  0x48; 0x85; 0xc0;                         (* b7c (+0x118): test  %rax,%rax          *)
  0x7e; 0x3a;                               (* b7f (+0x11b): jle   bbb (+0x157)       *)
  0x48; 0x89; 0xdf;                         (* b81 (+0x11d): mov   %rbx,%rdi          *)
  0x8b; 0x75; 0x0c;                         (* b84 (+0x120): mov   0xc(%rbp),%esi     *)
  0x48; 0x8d; 0x54; 0x24; 0x08;             (* b87 (+0x123): lea   0x8(%rsp),%rdx     *)
  0xe8; 0x4e; 0xfc; 0xff; 0xff;             (* b8c (+0x128): call  7df <eval_arith>   *)
  0x48; 0x85; 0xc0;                         (* b91 (+0x12d): test  %rax,%rax          *)
  0x7e; 0x25;                               (* b94 (+0x130): jle   bbb (+0x157)       *)
  0x48; 0x8b; 0x04; 0x24;                   (* b96 (+0x132): mov   (%rsp),%rax        *)
  0x48; 0x8b; 0x4c; 0x24; 0x08;             (* b9a (+0x136): mov   0x8(%rsp),%rcx     *)
  0x83; 0x7d; 0x00; 0x07;                   (* b9f (+0x13b): cmpl  $0x7,0x0(%rbp)     *)
  0x74; 0x0b;                               (* ba3 (+0x13f): je    bb0 (+0x14c)       *)
  0x48; 0x39; 0xc8;                         (* ba5 (+0x141): cmp   %rcx,%rax          *)
  0x0f; 0x9e; 0xc0;                         (* ba8 (+0x144): setle %al                *)
  0x0f; 0xb6; 0xc0;                         (* bab (+0x147): movzbl %al,%eax          *)
  0xeb; 0x0b;                               (* bae (+0x14a): jmp   bbb (+0x157)       *)
  0x48; 0x39; 0xc8;                         (* bb0 (+0x14c): cmp   %rcx,%rax          *)
  0x0f; 0x9c; 0xc0;                         (* bb3 (+0x14f): setl  %al                *)
  0x0f; 0xb6; 0xc0;                         (* bb6 (+0x152): movzbl %al,%eax          *)
  0xeb; 0x00;                               (* bb9 (+0x155): jmp   bbb (+0x157)       *)
  0x48; 0x85; 0xc0;                         (* bbb (+0x157): test  %rax,%rax          *)
  0x7e; 0x0f;                               (* bbe (+0x15a): jle   bcf (+0x16b)       *)
  0x49; 0xff; 0xc7;                         (* bc0 (+0x15c): inc   %r15               *)
  0xe9; 0xb9; 0xfe; 0xff; 0xff;             (* bc3 (+0x15f): jmp   a81 (+0x1d)        *)
  0xb8; 0x01; 0x00; 0x00; 0x00;             (* bc8 (+0x164): mov   $0x1,%eax          *)
  0xeb; 0x08;                               (* bcd (+0x169): jmp   bd7 (+0x173)       *)
  0x4d; 0x85; 0xf6;                         (* bcf (+0x16b): test  %r14,%r14          *)
  0x74; 0x03;                               (* bd2 (+0x16e): je    bd7 (+0x173)       *)
  0x4d; 0x89; 0x3e;                         (* bd4 (+0x170): mov   %r15,(%r14)        *)
  0x48; 0x83; 0xc4; 0x18;                   (* bd7 (+0x173): add   $0x18,%rsp         *)
  0x41; 0x5f;                               (* bdb (+0x177): pop   %r15               *)
  0x41; 0x5e;                               (* bdd (+0x179): pop   %r14               *)
  0x41; 0x5d;                               (* bdf (+0x17b): pop   %r13               *)
  0x41; 0x5c;                               (* be1 (+0x17d): pop   %r12               *)
  0x5d;                                     (* be3 (+0x17f): pop   %rbp               *)
  0x5b;                                     (* be4 (+0x180): pop   %rbx               *)
  0xc3                                      (* be5 (+0x181): ret                      *)
];;

let TCALC_X86_DECIDE_GUARDS_EXEC = X86_MK_EXEC_RULE tcalc_x86_decide_guards_mc;;
let BYTES_LOADED_CORE_DECIDE_GUARDS =
  prove_core_slice_loaded 0xcc7 tcalc_x86_decide_guards_mc;;

let WORD_SUBWORD_0_32 = prove
 (`!w:int64. (word_subword w (0,32):int32) = word_zx w`,
  CONV_TAC WORD_BLAST);;

let MAYCHANGE_BYTES_0 = prove
 (`!a:int64. MAYCHANGE [memory :> bytes (a, 0)] = (=)`,
  GEN_TAC THEN
  SUBGOAL_THEN `!m v. write (bytes (a:int64, 0)) v m = m` ASSUME_TAC THENL
  [REPEAT GEN_TAC THEN
   MP_TAC (AP_THM (AP_THM (ISPEC `a:int64` (CONJUNCT1 ASSIGNS_BYTES)) `m:int64->byte`) `write (bytes (a:int64, 0)) v m`) THEN
   REWRITE_TAC[ASSIGNS_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `extensionally_valid_component (memory:(x86state,int64->byte)component)` MP_TAC THENL
  [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[extensionally_valid_component; MAYCHANGE; SEQ_ID; FUN_EQ_THM; ASSIGNS_THM; WRITE_COMPONENT_COMPOSE] THEN
  ASM_MESON_TAC[]);;

let ASSIGNS_MEM_BYTES_0 = prove
 (`!a:int64. ASSIGNS (memory :> bytes (a, 0)) = (=)`,
  GEN_TAC THEN MP_TAC (SPEC `a:int64` MAYCHANGE_BYTES_0) THEN
  REWRITE_TAC[MAYCHANGE; SEQ_ID]);;

let MAYCHANGE_DROP_BYTES_0 = prove
 (`!(a:int64) c t.
     MAYCHANGE (CONS (memory :> bytes (a, 0)) t) = MAYCHANGE t /\
     MAYCHANGE (CONS c (CONS (memory :> bytes (a, 0)) t)) = MAYCHANGE (CONS c t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE; ASSIGNS_MEM_BYTES_0; SEQ_ID]);;

(* Real 32-byte tr_x86_guard array and heads hash-map memory predicates. *)
let guards_mem = new_definition
 `guards_mem (guards:int64) (nguards:int64)
             (g_kind:num->int32) (g_space:num->int32) (g_a:num->int32) (g_b:num->int32)
             (g_num:num->int64) (g_bk:num->int32) (g_ho:num->int32) (s:x86state) <=>
    (!i. i < val nguards
      ==> let p = word_add guards (word (32 * i)) in
          read (memory :> bytes32 p) s = g_kind i /\
          read (memory :> bytes32 (word_add p (word 4))) s = g_space i /\
          read (memory :> bytes32 (word_add p (word 8))) s = g_a i /\
          read (memory :> bytes32 (word_add p (word 12))) s = g_b i /\
          read (memory :> bytes64 (word_add p (word 16))) s = g_num i /\
          read (memory :> bytes32 (word_add p (word 24))) s = g_bk i /\
          read (memory :> bytes32 (word_add p (word 28))) s = g_ho i)`;;

let heads_map_mem = new_definition
 `heads_map_mem (vm:int64) (heads_key:int64) (heads_val:int64) (heads_cap:int64)
                (hkeys_fn:int64->int64) (hvals_fn:int64->int32) (s:x86state) <=>
    read (memory :> bytes64 (word_add vm (word 192))) s = heads_key /\
    read (memory :> bytes64 (word_add vm (word 200))) s = heads_val /\
    read (memory :> bytes64 (word_add vm (word 208))) s = heads_cap /\
    (!slot:int64. val slot < val heads_cap
      ==> read (memory :> bytes64 (word_add heads_key (word (8 * val slot)))) s = hkeys_fn slot /\
          read (memory :> bytes32 (word_add heads_val (word (4 * val slot)))) s = hvals_fn slot)`;;

let GUARDS_MEM_EQ_MEM = prove
 (`!guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s s'.
     read memory s' = read memory s /\
     guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s
     ==> guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s'`,
  REWRITE_TAC[guards_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HEADS_MAP_MEM_EQ_MEM = prove
 (`!vm heads_key heads_val heads_cap hkeys_fn hvals_fn s s'.
     read memory s' = read memory s /\
     heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s
     ==> heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s'`,
  REWRITE_TAC[heads_map_mem; READ_COMPONENT_COMPOSE] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let GUARDS_MEM_PRESERVED = prove
 (`!guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s s'.
     guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
     (!i. i < val nguards
        ==> let p = word_add guards (word (32 * i)) in
            read (memory :> bytes32 p) s' = read (memory :> bytes32 p) s /\
            read (memory :> bytes32 (word_add p (word 4))) s' = read (memory :> bytes32 (word_add p (word 4))) s /\
            read (memory :> bytes32 (word_add p (word 8))) s' = read (memory :> bytes32 (word_add p (word 8))) s /\
            read (memory :> bytes32 (word_add p (word 12))) s' = read (memory :> bytes32 (word_add p (word 12))) s /\
            read (memory :> bytes64 (word_add p (word 16))) s' = read (memory :> bytes64 (word_add p (word 16))) s /\
            read (memory :> bytes32 (word_add p (word 24))) s' = read (memory :> bytes32 (word_add p (word 24))) s /\
            read (memory :> bytes32 (word_add p (word 28))) s' = read (memory :> bytes32 (word_add p (word 28))) s)
     ==> guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s'`,
  REWRITE_TAC[guards_mem; LET_DEF; LET_END_DEF] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let HEADS_MAP_MEM_PRESERVED = prove
 (`!vm heads_key heads_val heads_cap hkeys_fn hvals_fn s s'.
     heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
     read (memory :> bytes64 (word_add vm (word 192))) s' = read (memory :> bytes64 (word_add vm (word 192))) s /\
     read (memory :> bytes64 (word_add vm (word 200))) s' = read (memory :> bytes64 (word_add vm (word 200))) s /\
     read (memory :> bytes64 (word_add vm (word 208))) s' = read (memory :> bytes64 (word_add vm (word 208))) s /\
     (!slot:int64. val slot < val heads_cap
        ==> read (memory :> bytes64 (word_add heads_key (word (8 * val slot)))) s' =
              read (memory :> bytes64 (word_add heads_key (word (8 * val slot)))) s /\
            read (memory :> bytes32 (word_add heads_val (word (4 * val slot)))) s' =
              read (memory :> bytes32 (word_add heads_val (word (4 * val slot)))) s)
     ==> heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s'`,
  REWRITE_TAC[heads_map_mem] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let VAL_U64MAP_PROBE_LT = prove
 (`!(heads_cap:int64) h i.
     ~(heads_cap = word 0)
     ==> val (u64map_probe_at (word_sub heads_cap (word 1))
                (word_and h (word_sub heads_cap (word 1))) i) < val heads_cap`,
  SUBGOAL_THEN
    `!(heads_cap:int64) i j0.
       ~(heads_cap = word 0) /\ val j0 < val heads_cap
       ==> val (u64map_probe_at (word_sub heads_cap (word 1)) j0 i) < val heads_cap`
    (fun hth ->
      REPEAT STRIP_TAC THEN MATCH_MP_TAC hth THEN ASM_REWRITE_TAC[] THEN
      MP_TAC (ISPECL [`h:int64`; `word_sub heads_cap (word 1):int64`] (CONJUNCT2 VAL_WORD_AND_LE)) THEN
      SUBGOAL_THEN `val (word_sub heads_cap (word 1):int64) = val heads_cap - 1 /\ ~(val heads_cap = 0)`
        STRIP_ASSUME_TAC THENL
      [CONJ_TAC THENL
       [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD_1] THEN COND_CASES_TAC THENL
        [REFL_TAC; UNDISCH_TAC `~(heads_cap:int64 = word 0)` THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_ARITH_TAC];
        ASM_REWRITE_TAC[VAL_EQ_0]];
       ASM_ARITH_TAC]) THEN
  GEN_TAC THEN INDUCT_TAC THENL
  [REWRITE_TAC[u64map_probe_at] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
   REWRITE_TAC[u64map_probe_at] THEN REPEAT STRIP_TAC THEN
   FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
   MP_TAC (ISPECL [`word_add j0 (word 1):int64`; `word_sub heads_cap (word 1):int64`] (CONJUNCT2 VAL_WORD_AND_LE)) THEN
   SUBGOAL_THEN `val (word_sub heads_cap (word 1):int64) = val heads_cap - 1 /\ ~(val heads_cap = 0)`
     STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
    [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD_1] THEN COND_CASES_TAC THENL
     [REFL_TAC; UNDISCH_TAC `~(heads_cap:int64 = word 0)` THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_ARITH_TAC];
     ASM_REWRITE_TAC[VAL_EQ_0]];
    ASM_ARITH_TAC]]);;

let WORD_32_SHL = prove
 (`!i. word_shl (word i:int64) 5 = word (32 * i)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SHL; VAL_WORD; DIMINDEX_64;
                           ARITH_RULE `2 EXP 5 = 32`; ARITH_RULE `a * 32 = 32 * a`] THEN
  CONV_TAC MOD_DOWN_CONV THEN REFL_TAC);;

let IVAL_SUB_LT_EQ = prove
 (`!(a:int64) (b:int64).
     (ival (word_sub a b) < &0 <=> ~(~(ival a - ival b = ival (word_sub a b)))) <=>
     ival a < ival b`,
  REPEAT GEN_TAC THEN
  MP_TAC (ISPEC `a:int64` IVAL_BOUND) THEN
  MP_TAC (ISPEC `b:int64` IVAL_BOUND) THEN
  MP_TAC (ISPEC `word_sub (a:int64) (b:int64)` IVAL_BOUND) THEN
  MP_TAC (ISPECL [`a:int64`; `b:int64`] ICONG_WORD_SUB) THEN
  REWRITE_TAC[int_congruent; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
  DISCH_THEN (X_CHOOSE_TAC `k:int`) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `k:int = &0 \/ k = &1 \/ k = --(&1)` MP_TAC THENL
  [REPEAT (POP_ASSUM MP_TAC) THEN INT_ARITH_TAC;
   DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
   REPEAT (POP_ASSUM MP_TAC) THEN INT_ARITH_TAC]);;

let CMP64_SETL_ZBL = prove
 (`!(hi:(56)word) (a:int64) (b:int64).
     (word_zx (word_zx (word (val (word_join hi
       (if ~(ival (word_sub a b) < &0 <=> ~(ival a - ival b = ival (word_sub a b)))
        then (word 1:byte) else (word 0:byte)):int64) MOD 256):byte):int32):int64) =
     if ival a < ival b then word 1 else word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SETCC_JOIN_ZBL_64] THEN
  SUBGOAL_THEN `~(ival (word_sub (a:int64) (b:int64)) < &0 <=>
                  ~(ival a - ival b = ival (word_sub a b))) <=>
                ival a < ival b` SUBST1_TAC THENL
  [REWRITE_TAC[GSYM IVAL_SUB_LT_EQ] THEN CONV_TAC TAUT; REFL_TAC]);;

let CMP64_SETLE_ZBL = prove
 (`!(hi:(56)word) (a:int64) (b:int64).
     (word_zx (word_zx (word (val (word_join hi
       (if ~(ival (word_sub a b) < &0 <=> ~(ival a - ival b = ival (word_sub a b))) \/
           val (word_sub a b) = 0
        then (word 1:byte) else (word 0:byte)):int64) MOD 256):byte):int32):int64) =
     if ival a <= ival b then word 1 else word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SETCC_JOIN_ZBL_64] THEN
  SUBGOAL_THEN `(~(ival (word_sub (a:int64) (b:int64)) < &0 <=>
                   ~(ival a - ival b = ival (word_sub a b))) \/
                 val (word_sub a b) = 0) <=>
                ival a <= ival b` SUBST1_TAC THENL
  [SUBGOAL_THEN `~(ival (word_sub (a:int64) (b:int64)) < &0 <=>
                   ~(ival a - ival b = ival (word_sub a b))) <=>
                 ival a < ival b` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IVAL_SUB_LT_EQ] THEN CONV_TAC TAUT;
    REWRITE_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; GSYM IVAL_EQ] THEN INT_ARITH_TAC];
   REFL_TAC]);;

(* Helper: single-guard evaluation specification (returns (rc, seengen', seen', pairgen', pkey', pgen', fuel')). *)
let eval_one_guard_spec = new_definition
 `eval_one_guard_spec
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
    deref_d acyc_d same_d watch_d hb_dm
    watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
    fuel_en capwork mask usteps same_steps gc_steps
    (g_kind:int32) (g_space:int32) (g_a:int32) (g_b:int32) (g_num:int64) (g_bk:int32) (g_ho:int32)
    bind_fn env_fn ntrail sep_mark trail_slot trail_old
    seengen seen_fn pairgen pkey_fn pgen_fn fuel =
    let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
    if g_kind = word 0 then
      let sres = same_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                           capbind capenv (deref_d bind_fn env_fn) fuel_en capwork mask pairgen
                           (same_steps g_a g_b) g_a g_b pkey_fn pgen_fn fuel in
      (FST sres, seengen, seen_fn, FST (SND sres), FST (SND (SND sres)),
       FST (SND (SND (SND sres))), SND (SND (SND (SND sres))))
    else if g_kind = word 6 then
      let pres = possible_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                               capbind capenv captrail deref_d acyc_d fuel_en capwork mask
                               watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                               same_d watch_d (usteps g_a g_b) g_a g_b
                               bind_fn env_fn ntrail sep_mark trail_slot trail_old
                               seengen seen_fn pairgen pkey_fn pgen_fn fuel in
      let prc = FST pres in
      let rc = if ival prc < &0 then prc else word_xor prc (word 1) in
      (rc, FST (SND pres), FST (SND (SND pres)), FST (SND (SND (SND pres))),
       FST (SND (SND (SND (SND pres)))), FST (SND (SND (SND (SND (SND pres))))),
       SND (SND (SND (SND (SND (SND pres))))))
    else if g_kind = word 1 \/ g_kind = word 2 \/ g_kind = word 5 then
      let expected = if g_kind = word 2 then g_num else word 0 in
      let is_any = if g_kind = word 5 then word 1 else word 0 in
      let u = deref_at next g_a (deref_d bind_fn env_fn g_a) in
      let ku = kind_fn u in
      let key = tcalc_head_key (head_tag_of_kind ku) (head_val_of_kind ku (val_fn u)) in
      let dyn_bk = if head_is_concrete ku
                   then word_zx (head_bucket_lookup_spec heads_cap key (hb_dm g_a) hkeys_fn hvals_fn):int32
                   else word 0 in
      let dyn_ho = if head_is_concrete ku then word 0 else word 1 in
      let bk_idx = if g_ho = word 2 then dyn_bk else g_bk in
      let ho = if g_ho = word 2 then dyn_ho else g_ho in
      guard_count_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                       capbind capenv captrail deref_d acyc_d same_d watch_d
                       watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                       sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                       fuel_en capwork mask usteps same_steps (gc_steps bk_idx ho g_space g_a)
                       bk_idx ho g_space g_a expected is_any
                       bind_fn env_fn ntrail sep_mark trail_slot trail_old
                       seengen seen_fn pairgen pkey_fn pgen_fn fuel
    else if g_kind = word 7 \/ g_kind = word 8 then
      let eval_t = \t:int32.
        let plus = is_rule_plus kind_fn nargs_fn val_fn plus_sym t in
        let a0 = argv_fn (args_fn t) in
        let a1 = argv_fn (word_add (args_fn t) (word 1)) in
        let ua = deref_at next t (deref_d bind_fn env_fn t) in
        let u0 = deref_at next a0 (deref_d bind_fn env_fn a0) in
        let u1 = deref_at next a1 (deref_d bind_fn env_fn a1) in
        let ok = if plus then kind_fn u0 = word 1 /\ kind_fn u1 = word 1 /\
                              ~i64_add_ovf (val_fn u0) (val_fn u1)
                 else kind_fn ua = word 1 in
        let ovf = (plus /\ kind_fn u0 = word 1 /\ kind_fn u1 = word 1 /\
                   i64_add_ovf (val_fn u0) (val_fn u1)) in
        let rc_t = if ok then word 1 else if ovf then (word 0xffffffffffffffff:int64) else word 0 in
        let v = if plus then word_add (val_fn u0) (val_fn u1) else val_fn ua in
        (ok, rc_t, v) in
      let ea = eval_t g_a in
      let eb = eval_t g_b in
      let rc =
        if ~(FST ea) then FST (SND ea)
        else if ~(FST eb) then FST (SND eb)
        else if g_kind = word 7 then
          if ival (SND (SND ea)) < ival (SND (SND eb)) then word 1 else word 0
        else
          if ival (SND (SND ea)) <= ival (SND (SND eb)) then word 1 else word 0 in
      (rc, seengen, seen_fn, pairgen, pkey_fn, pgen_fn, fuel)
    else
      (word 0xfffffffffffffff9:int64, seengen, seen_fn, pairgen, pkey_fn, pgen_fn, fuel)`;;

(* Loop specification of tcalc_x86_decide_guards from index i for cnt remaining guards.
   Returns (rc, failed_idx_opt_written, failed_idx, seengen', seen', pairgen', pkey', pgen', fuel'). *)
let decide_guards_aux = new_recursive_definition num_RECURSION
 `(decide_guards_aux 0
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
      deref_d acyc_d same_d watch_d hb_dm
      watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
      sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
      fuel_en capwork mask usteps same_steps gc_steps
      g_kind g_space g_a g_b g_num g_bk g_ho
      bind_fn env_fn ntrail sep_mark trail_slot trail_old
      (i:num) (fail0:int64) seengen seen_fn pairgen pkey_fn pgen_fn fuel =
    (word 1:int64, fail0, seengen, seen_fn, pairgen, pkey_fn, pgen_fn, fuel)) /\
  (decide_guards_aux (SUC cnt)
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
      deref_d acyc_d same_d watch_d hb_dm
      watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
      sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
      fuel_en capwork mask usteps same_steps gc_steps
      g_kind g_space g_a g_b g_num g_bk g_ho
      bind_fn env_fn ntrail sep_mark trail_slot trail_old
      i fail0 seengen seen_fn pairgen pkey_fn pgen_fn fuel =
    let r = eval_one_guard_spec
              kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
              capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
              deref_d acyc_d same_d watch_d hb_dm
              watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
              sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
              fuel_en capwork mask usteps same_steps gc_steps
              (g_kind i) (g_space i) (g_a i) (g_b i) (g_num i) (g_bk i) (g_ho i)
              bind_fn env_fn ntrail sep_mark trail_slot trail_old
              seengen seen_fn pairgen pkey_fn pgen_fn fuel in
    let rc = FST r in
    let sg1 = FST (SND r) in
    let sn1 = FST (SND (SND r)) in
    let pg1 = FST (SND (SND (SND r))) in
    let pk1 = FST (SND (SND (SND (SND r)))) in
    let pga1 = FST (SND (SND (SND (SND (SND r))))) in
    let fl1 = SND (SND (SND (SND (SND (SND r))))) in
    if ival rc <= &0 then
      (rc, (word i:int64), sg1, sn1, pg1, pk1, pga1, fl1)
    else
      decide_guards_aux cnt
        kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
        deref_d acyc_d same_d watch_d hb_dm
        watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
        sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
        fuel_en capwork mask usteps same_steps gc_steps
        g_kind g_space g_a g_b g_num g_bk g_ho
        bind_fn env_fn ntrail sep_mark trail_slot trail_old
        (i + 1) fail0 sg1 sn1 pg1 pk1 pga1 fl1)`;;

let decide_guards_spec = new_definition
 `decide_guards_spec
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
    deref_d acyc_d same_d watch_d hb_dm
    watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
    fuel_en capwork mask usteps same_steps gc_steps
    (nguards:int64) g_kind g_space g_a g_b g_num g_bk g_ho
    bind_fn env_fn ntrail sep_mark trail_slot trail_old
    (fail0:int64) seengen seen_fn pairgen pkey_fn pgen_fn fuel =
    decide_guards_aux (val nguards)
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
      deref_d acyc_d same_d watch_d hb_dm
      watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
      sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
      fuel_en capwork mask usteps same_steps gc_steps
      g_kind g_space g_a g_b g_num g_bk g_ho
      bind_fn env_fn ntrail sep_mark trail_slot trail_old
      0 fail0 seengen seen_fn pairgen pkey_fn pgen_fn fuel`;;

(* Halting / bounds predicate for one guard and for the loop. *)
let eval_one_guard_halts = new_definition
 `eval_one_guard_halts
    nnodes nargv nds nws nslots nbuckets
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
    deref_d acyc_d same_d watch_d hb_dm
    watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
    fuel_en capwork mask usteps same_steps gc_steps
    (g_kind:int32) (g_space:int32) (g_a:int32) (g_b:int32) (g_num:int64) (g_bk:int32) (g_ho:int32)
    bind_fn env_fn ntrail sep_mark trail_slot trail_old
    seengen seen_fn pairgen pkey_fn pgen_fn fuel <=>
    let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
    if g_kind = word 0 then
      val g_a < nnodes /\ val g_b < nnodes /\
      (~(word_add pairgen (word 1) = word 0) /\ 2 <= val capwork
       ==> same_halts kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                      capbind capenv (deref_d bind_fn env_fn) fuel_en capwork mask
                      (word_add pairgen (word 1)) (same_steps g_a g_b)
                      [(g_a, g_b)] pkey_fn pgen_fn fuel)
    else if g_kind = word 6 then
      val g_a < nnodes /\ val g_b < nnodes /\
      possible_halts kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                     nnodes nargv capbind capenv captrail deref_d acyc_d fuel_en capwork mask
                     nds nws watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                     same_d watch_d (usteps g_a g_b) g_a g_b
                     bind_fn env_fn ntrail sep_mark trail_slot trail_old
                     seengen seen_fn pairgen pkey_fn pgen_fn fuel
    else if g_kind = word 1 \/ g_kind = word 2 \/ g_kind = word 5 then
      val g_a < nnodes /\
      let expected = if g_kind = word 2 then g_num else word 0 in
      let is_any = if g_kind = word 5 then word 1 else word 0 in
      let u = deref_at next g_a (deref_d bind_fn env_fn g_a) in
      let ku = kind_fn u in
      let key = tcalc_head_key (head_tag_of_kind ku) (head_val_of_kind ku (val_fn u)) in
      let dyn_bk = if head_is_concrete ku
                   then word_zx (head_bucket_lookup_spec heads_cap key (hb_dm g_a) hkeys_fn hvals_fn):int32
                   else word 0 in
      let dyn_ho = if head_is_concrete ku then word 0 else word 1 in
      let bk_idx = if g_ho = word 2 then dyn_bk else g_bk in
      let ho = if g_ho = word 2 then dyn_ho else g_ho in
      (g_ho = word 2 /\ head_is_concrete ku /\ ~(heads_cap = word 0)
       ==> let hm = word_sub heads_cap (word 1) in
           let j0 = word_and (tcalc_u64map_hash key) hm in
           (!k. k < hb_dm g_a
                ==> let slot = u64map_probe_at hm j0 k in
                    ~(hkeys_fn slot = key) /\ ~(hkeys_fn slot = word 0)) /\
           (let last = u64map_probe_at hm j0 (hb_dm g_a) in
            hkeys_fn last = key \/ hkeys_fn last = word 0)) /\
      guard_count_halts nnodes nargv nds nws nslots nbuckets
                        kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                        capbind capenv captrail deref_d acyc_d same_d watch_d
                        watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                        sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                        fuel_en capwork mask usteps same_steps (gc_steps bk_idx ho g_space g_a)
                        bk_idx ho g_space g_a expected is_any
                        bind_fn env_fn ntrail sep_mark trail_slot trail_old
                        seengen seen_fn pairgen pkey_fn pgen_fn fuel
    else if g_kind = word 7 \/ g_kind = word 8 then
      val g_a < nnodes /\ val g_b < nnodes
    else T`;;

let decide_guards_halts_aux = new_recursive_definition num_RECURSION
 `(decide_guards_halts_aux 0
      nnodes nargv nds nws nslots nbuckets
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
      deref_d acyc_d same_d watch_d hb_dm
      watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
      sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
      fuel_en capwork mask usteps same_steps gc_steps
      g_kind g_space g_a g_b g_num g_bk g_ho
      bind_fn env_fn ntrail sep_mark trail_slot trail_old
      (i:num) seengen seen_fn pairgen pkey_fn pgen_fn fuel <=> T) /\
  (decide_guards_halts_aux (SUC cnt)
      nnodes nargv nds nws nslots nbuckets
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
      deref_d acyc_d same_d watch_d hb_dm
      watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
      sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
      fuel_en capwork mask usteps same_steps gc_steps
      g_kind g_space g_a g_b g_num g_bk g_ho
      bind_fn env_fn ntrail sep_mark trail_slot trail_old
      i seengen seen_fn pairgen pkey_fn pgen_fn fuel <=>
    eval_one_guard_halts
      nnodes nargv nds nws nslots nbuckets
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
      deref_d acyc_d same_d watch_d hb_dm
      watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
      sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
      fuel_en capwork mask usteps same_steps gc_steps
      (g_kind i) (g_space i) (g_a i) (g_b i) (g_num i) (g_bk i) (g_ho i)
      bind_fn env_fn ntrail sep_mark trail_slot trail_old
      seengen seen_fn pairgen pkey_fn pgen_fn fuel /\
    let r = eval_one_guard_spec
              kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
              capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
              deref_d acyc_d same_d watch_d hb_dm
              watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
              sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
              fuel_en capwork mask usteps same_steps gc_steps
              (g_kind i) (g_space i) (g_a i) (g_b i) (g_num i) (g_bk i) (g_ho i)
              bind_fn env_fn ntrail sep_mark trail_slot trail_old
              seengen seen_fn pairgen pkey_fn pgen_fn fuel in
    let rc = FST r in
    let sg1 = FST (SND r) in
    let sn1 = FST (SND (SND r)) in
    let pg1 = FST (SND (SND (SND r))) in
    let pk1 = FST (SND (SND (SND (SND r)))) in
    let pga1 = FST (SND (SND (SND (SND (SND r))))) in
    let fl1 = SND (SND (SND (SND (SND (SND r))))) in
    (~(ival rc <= &0)
     ==> decide_guards_halts_aux cnt
           nnodes nargv nds nws nslots nbuckets
           kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
           capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
           deref_d acyc_d same_d watch_d hb_dm
           watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
           sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
           fuel_en capwork mask usteps same_steps gc_steps
           g_kind g_space g_a g_b g_num g_bk g_ho
           bind_fn env_fn ntrail sep_mark trail_slot trail_old
           (i + 1) sg1 sn1 pg1 pk1 pga1 fl1))`;;

let decide_guards_halts = new_definition
 `decide_guards_halts
    nnodes nargv nds nws nslots nbuckets
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
    deref_d acyc_d same_d watch_d hb_dm
    watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
    fuel_en capwork mask usteps same_steps gc_steps
    (nguards:int64) g_kind g_space g_a g_b g_num g_bk g_ho
    bind_fn env_fn ntrail sep_mark trail_slot trail_old
    seengen seen_fn pairgen pkey_fn pgen_fn fuel <=>
    decide_guards_halts_aux (val nguards)
      nnodes nargv nds nws nslots nbuckets
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
      deref_d acyc_d same_d watch_d hb_dm
      watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
      sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
      fuel_en capwork mask usteps same_steps gc_steps
      g_kind g_space g_a g_b g_num g_bk g_ho
      bind_fn env_fn ntrail sep_mark trail_slot trail_old
      0 seengen seen_fn pairgen pkey_fn pgen_fn fuel`;;

(* Nonoverlap bundle for tcalc_x86_decide_guards:
   stack frame below stackpointer is 368 bytes (72 local + 16 arg7 + 8 call + 272 guard_count),
   plus 8 bytes for returnaddress; optional out_failed_idx (8 bytes when non-null). *)
let dg_nonoverlap = new_definition
 `dg_nonoverlap (pc:num) (vm:int64) (nodes:int64) (argv:int64)
                (bind_p:int64) (env_p:int64) (trail:int64)
                (seen:int64) (work:int64) (pairs:int64)
                (ds:int64) (ws:int64) (watched:int64) (watched_env:int64)
                (sl:int64) (bk:int64)
                (heads_key:int64) (heads_val:int64) (heads_cap:int64)
                (guards:int64) (nguards:int64) (out_fail:int64)
                (nnodes:num) (nargv:num) (capbind:int32) (capenv:int32)
                (captrail:int64) (capwork:int64) (mask:int64)
                (nds:num) (nws:num) (nslots:num) (nbuckets:num)
                (stackpointer:int64) <=>
    let sp_frame = (word_sub stackpointer (word 368), 368) in
    let sp_all = (word_sub stackpointer (word 368), 376) in
    let ntrail_slot = (word_add vm (word 112), 8) in
    let fuel_slot = (word_add vm (word 144), 8) in
    let sgen_slot = (word_add vm (word 168), 4) in
    let pgen_slot = (word_add vm (word 172), 4) in
    let sepm_slot = (word_add vm (word 220), 4) in
    let bind_r = (bind_p, 4 * val capbind) in
    let env_r = (env_p, 4 * val capenv) in
    let trail_r = (trail, 8 * val captrail) in
    let seen_r = (seen, 4 * nnodes) in
    let work_r = (work, 4 * val capwork) in
    let pairs_r = (pairs, 16 * (val mask + 1)) in
    let guards_r = (guards, 32 * val nguards) in
    let hk_r = (heads_key, 8 * val heads_cap) in
    let hv_r = (heads_val, 4 * val heads_cap) in
    let code_r = (word pc, 4793) in
    let vm_r = (vm, 232) in
    same_nonoverlap pc vm nodes argv bind_p env_p work pairs
                    nnodes nargv capbind capenv capwork mask
                    (word_sub stackpointer (word 80)) /\
    possible_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                        ds ws watched watched_env nnodes nargv capbind capenv captrail
                        capwork mask nds nws
                        (word_sub stackpointer (word 80)) /\
    gc_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                  ds ws watched watched_env sl bk
                  nnodes nargv capbind capenv captrail capwork mask
                  nds nws nslots nbuckets
                  (word_sub stackpointer (word 96)) /\
    nonoverlapping code_r sp_frame /\ nonoverlapping vm_r sp_frame /\
    nonoverlapping sp_all ntrail_slot /\ nonoverlapping sp_all fuel_slot /\
    nonoverlapping sp_all sgen_slot /\ nonoverlapping sp_all pgen_slot /\
    nonoverlapping sp_all sepm_slot /\
    nonoverlapping sp_all bind_r /\ nonoverlapping sp_all env_r /\
    nonoverlapping sp_all trail_r /\ nonoverlapping sp_all seen_r /\
    nonoverlapping sp_all work_r /\ nonoverlapping sp_all pairs_r /\
    nonoverlapping sp_all (nodes, 40 * nnodes) /\ nonoverlapping sp_all (argv, 4 * nargv) /\
    nonoverlapping sp_all (ds, 16 * nds) /\ nonoverlapping sp_all (ws, 8 * nws) /\
    nonoverlapping sp_all (watched, 4 * val capbind) /\ nonoverlapping sp_all (watched_env, 4 * val capenv) /\
    nonoverlapping sp_all (sl, 40 * nslots) /\ nonoverlapping sp_all (bk, 16 * nbuckets) /\
    nonoverlapping guards_r sp_frame /\ nonoverlapping guards_r ntrail_slot /\
    nonoverlapping guards_r fuel_slot /\ nonoverlapping guards_r sgen_slot /\
    nonoverlapping guards_r pgen_slot /\ nonoverlapping guards_r sepm_slot /\ nonoverlapping guards_r bind_r /\
    nonoverlapping guards_r env_r /\ nonoverlapping guards_r trail_r /\
    nonoverlapping guards_r seen_r /\ nonoverlapping guards_r work_r /\
    nonoverlapping guards_r pairs_r /\
    nonoverlapping hk_r sp_frame /\ nonoverlapping hk_r ntrail_slot /\
    nonoverlapping hk_r fuel_slot /\ nonoverlapping hk_r sgen_slot /\
    nonoverlapping hk_r pgen_slot /\ nonoverlapping hk_r sepm_slot /\ nonoverlapping hk_r bind_r /\
    nonoverlapping hk_r env_r /\ nonoverlapping hk_r trail_r /\
    nonoverlapping hk_r seen_r /\ nonoverlapping hk_r work_r /\
    nonoverlapping hk_r pairs_r /\
    nonoverlapping hv_r sp_frame /\ nonoverlapping hv_r ntrail_slot /\
    nonoverlapping hv_r fuel_slot /\ nonoverlapping hv_r sgen_slot /\
    nonoverlapping hv_r pgen_slot /\ nonoverlapping hv_r sepm_slot /\ nonoverlapping hv_r bind_r /\
    nonoverlapping hv_r env_r /\ nonoverlapping hv_r trail_r /\
    nonoverlapping hv_r seen_r /\ nonoverlapping hv_r work_r /\
    nonoverlapping hv_r pairs_r /\
    (~(out_fail = word 0)
     ==> nonoverlapping (out_fail, 8) code_r /\
         nonoverlapping (out_fail, 8) vm_r /\
         nonoverlapping (out_fail, 8) sp_all /\
         nonoverlapping (out_fail, 8) (nodes, 40 * nnodes) /\
         nonoverlapping (out_fail, 8) (argv, 4 * nargv) /\
         nonoverlapping (out_fail, 8) bind_r /\
         nonoverlapping (out_fail, 8) env_r /\
         nonoverlapping (out_fail, 8) trail_r /\
         nonoverlapping (out_fail, 8) seen_r /\
         nonoverlapping (out_fail, 8) work_r /\
         nonoverlapping (out_fail, 8) pairs_r /\
         nonoverlapping (out_fail, 8) (ds, 16 * nds) /\
         nonoverlapping (out_fail, 8) (ws, 8 * nws) /\
         nonoverlapping (out_fail, 8) (watched, 4 * val capbind) /\
         nonoverlapping (out_fail, 8) (watched_env, 4 * val capenv) /\
         nonoverlapping (out_fail, 8) (sl, 40 * nslots) /\
         nonoverlapping (out_fail, 8) (bk, 16 * nbuckets) /\
         nonoverlapping (out_fail, 8) guards_r /\
         nonoverlapping (out_fail, 8) hk_r /\
         nonoverlapping (out_fail, 8) hv_r)`;;

let DG_NONOVERLAP_SLICE = prove
 (`!(pc:num) (a:int64) n.
     nonoverlapping (word pc:int64, 4793) (a, n)
     ==> nonoverlapping (word (pc + 0xcc7):int64, 386) (a, n)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let UNPACK_DG_NONOVERLAP_TAC : tactic =
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[dg_nonoverlap; LET_DEF; LET_END_DEF] o
    check (fun th -> can (find_term ((=) `dg_nonoverlap`)) (concl th))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[gc_nonoverlap; possible_nonoverlap; unify_nonoverlap; LET_DEF; LET_END_DEF] o
    check (fun th -> can (find_term ((=) `gc_nonoverlap`)) (concl th))) THEN
  TRY (FIRST_ASSUM (fun hnf ->
    if concl hnf = `~(out_fail:int64 = word 0)` then
      EVERY_ASSUM (fun th ->
        if is_imp (concl th) && lhand (concl th) = `~(out_fail:int64 = word 0)`
        then STRIP_ASSUME_TAC (MP th hnf)
        else ALL_TAC)
    else fail())) THEN
  EVERY_ASSUM (fun th ->
    if can (MATCH_MP DG_NONOVERLAP_SLICE) th
    then ASSUME_TAC (MATCH_MP DG_NONOVERLAP_SLICE th)
    else ALL_TAC) THEN
  TRY (FIRST_ASSUM (fun hp ->
    if is_eq (concl hp) && lhs (concl hp) = `pc + 0xcc7`
    then RULE_ASSUM_TAC (fun th -> if concl th = concl hp then th else REWRITE_RULE[hp] th)
    else fail()));;

let DG_SAFE_NONOVERLAPPING_TAC : tactic =
  W (fun (_, w) ->
    if is_comb w && is_const (fst (strip_comb w)) &&
       fst (dest_const (fst (strip_comb w))) = "nonoverlapping"
    then REWRITE_TAC (stack_frame_rews `368`) THEN NONOVERLAPPING_TAC
    else failwith "DG_SAFE_NONOVERLAPPING_TAC");;

let DG_DEREF_NONOVERLAP_TAC : tactic =
  fun (asl, w as gl) ->
    let ui = find_term (fun t ->
      is_comb t && is_comb (rator t) && is_comb (rator (rator t)) &&
      let c = rator (rator (rator t)) in
      is_const c && fst (dest_const c) = "deref_at") w in
    let val_ui = mk_comb (`val:int32->num`, ui) in
    let val_vui = mk_comb (`val:int64->num`, mk_comb (`val_fn:int32->int64`, ui)) in
    let tac =
      if can (find_term ((=) `nodes:int64`)) w then
        let arg = rand (rator ui) in
        let wf = tryfind (fun (_, th) ->
          if is_forall (concl th) && can (find_term ((=) `deref_at`)) (concl th) &&
             can (find_term ((=) `nargv:num`)) (concl th)
          then th else fail()) asl in
        let h = tryfind (fun (_, th) ->
          if concl th = mk_binop `(<):num->num->bool` (mk_comb (`val:int32->num`, arg)) `nnodes:num`
          then th else fail()) asl in
        let bound_th = el 2 (CONJUNCTS (MP (SPEC arg wf) h)) in
        SUBGOAL_THEN (mk_binop `(<=):num->num->bool`
          (mk_binop `(+):num->num->num` (mk_binop `(*):num->num->num` `40` val_ui) `40`)
          (mk_binop `(*):num->num->num` `40` `nnodes:num`)) ASSUME_TAC THENL
        [SUBGOAL_THEN (mk_binop `(<):num->num->bool` val_ui `nnodes:num`) ASSUME_TAC THENL
         [MATCH_MP_TAC bound_th THEN ASM_SIMP_TAC[LE_REFL; LT_IMP_LE]; SAFE_ARITH_TAC];
         ABBREV_TAC (mk_eq (`v_dg_ui:num`, val_ui)) THEN
         REWRITE_TAC (stack_frame_rews `368`) THEN NONOVERLAPPING_TAC]
      else if can (find_term ((=) `bind_p:int64`)) w then
        SUBGOAL_THEN (mk_binop `(<=):num->num->bool`
          (mk_binop `(+):num->num->num` (mk_binop `(*):num->num->num` `4` val_vui) `4`)
          (mk_binop `(*):num->num->num` `4` `val (capbind:int32)`)) ASSUME_TAC THENL
        [SAFE_ARITH_TAC;
         ABBREV_TAC (mk_eq (`v_dg_vui:num`, val_vui)) THEN
         REWRITE_TAC (stack_frame_rews `368`) THEN NONOVERLAPPING_TAC]
      else if can (find_term ((=) `env_p:int64`)) w then
        SUBGOAL_THEN (mk_binop `(<=):num->num->bool`
          (mk_binop `(+):num->num->num` (mk_binop `(*):num->num->num` `4` val_vui) `4`)
          (mk_binop `(*):num->num->num` `4` `val (capenv:int32)`)) ASSUME_TAC THENL
        [SAFE_ARITH_TAC;
         ABBREV_TAC (mk_eq (`v_dg_vui:num`, val_vui)) THEN
         REWRITE_TAC (stack_frame_rews `368`) THEN NONOVERLAPPING_TAC]
      else failwith "DG_DEREF_NONOVERLAP_TAC: unknown base" in
    tac gl;;

let DG_PRESERVE_MEM_EQ_TAC : tactic =
  fun (asl, w as gl) ->
    if is_eq w || is_imp w then failwith "DG_PRESERVE_MEM_EQ_TAC: not mem pred" else
    let sN = rand w in
    let mc_th = tryfind (fun (_, th) ->
      let c = concl th in
      if is_comb c && rand c = sN &&
         can (find_term (fun t -> is_const t && fst (dest_const t) = "MAYCHANGE")) c
      then th else fail()) asl in
    if can (find_term (fun t -> is_const t && fst (dest_const t) = "memory")) (concl mc_th)
    then failwith "DG_PRESERVE_MEM_EQ_TAC: memory modified" else
    let s0 = rand (rator (concl mc_th)) in
    (SUBGOAL_THEN (mk_eq (mk_comb (`read (memory:(x86state,int64->byte)component)`, sN),
                          mk_comb (`read (memory:(x86state,int64->byte)component)`, s0)))
       ASSUME_TAC THENL
     [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
      FIRST [MATCH_MP_TAC VM_DAG_MEM_EQ_MEM; MATCH_MP_TAC TRAIL_MEM_EQ_MEM;
             MATCH_MP_TAC SEEN_MEM_EQ_MEM; MATCH_MP_TAC PAIRS_MEM_EQ_MEM;
             MATCH_MP_TAC SEP_ARRAYS_MEM_EQ_MEM; MATCH_MP_TAC SLOT_MEM_EQ_MEM;
             MATCH_MP_TAC BUCKET_MEM_EQ_MEM; MATCH_MP_TAC GUARDS_MEM_EQ_MEM;
             MATCH_MP_TAC HEADS_MAP_MEM_EQ_MEM] THEN
      EXISTS_TAC s0 THEN ASM_REWRITE_TAC[]]) gl;;

let DG_PRESERVE_MEM_TAC : tactic =
  REWRITE_TAC (stack_frame_rews `368`) THEN
  RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `368`)) THEN
  REPEAT CONJ_TAC THEN
  TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
  TRY (W (fun (_, w) -> if is_eq w then EXPAND_TAC "pc_dg" THEN WORD_PC_TAC THEN NO_TAC else failwith "not eq")) THEN
  TRY (W (fun (_, w) -> if is_eq w then CONV_TAC WORD_RULE THEN NO_TAC else failwith "not eq")) THEN
  TRY (DG_PRESERVE_MEM_EQ_TAC THEN NO_TAC) THEN
  TRY (W (fun (_, w) ->
         if is_eq w && is_comb (lhs w) && is_const (fst (strip_comb (lhs w))) &&
            fst (dest_const (fst (strip_comb (lhs w)))) = "read"
         then PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC
         else failwith "not read")) THEN
  TRY (W (fun (_, w) ->
         if is_imp w && lhand w = `~(out_fail:int64 = word 0)`
         then DISCH_TAC THEN
              EVERY_ASSUM (fun th ->
                if is_imp (concl th) && lhand (concl th) = `~(out_fail:int64 = word 0)`
                then STRIP_ASSUME_TAC (MP th (ASSUME `~(out_fail:int64 = word 0)`))
                else ALL_TAC) THEN
              REWRITE_TAC (GSYM READ_COMPONENT_COMPOSE :: stack_frame_rews `368`) THEN
              RULE_ASSUM_TAC (REWRITE_RULE (GSYM READ_COMPONENT_COMPOSE :: stack_frame_rews `368`)) THEN
              PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC
         else failwith "not out_fail imp")) THEN
  TRY (FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
         check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
       REWRITE_TAC[vm_dag_mem; LET_DEF; LET_END_DEF] THEN
       REPEAT CONJ_TAC THEN
       TRY (ASM_SIMP_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN NO_TAC) THEN
       TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
       TRY (X_GEN_TAC `w_dg:int32` THEN DISCH_TAC THEN
            SUBGOAL_THEN `40 * val (w_dg:int32) + 40 <= 40 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
            REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
       TRY (X_GEN_TAC `k_dg:int64` THEN DISCH_TAC THEN
            SUBGOAL_THEN `4 * val (k_dg:int64) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
            PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
       TRY (X_GEN_TAC `k_dg:int64` THEN DISCH_TAC THEN
            SUBGOAL_THEN `4 * val (k_dg:int64) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
            PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
       TRY (X_GEN_TAC `j_dg:int32` THEN DISCH_TAC THEN
            SUBGOAL_THEN `4 * val (j_dg:int32) + 4 <= 4 * nargv` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
            PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC TRAIL_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
       X_GEN_TAC `j_dg:num` THEN DISCH_TAC THEN
       SUBGOAL_THEN `8 * j_dg + 4 <= 8 * val (captrail:int64) /\ (8 * j_dg + 4) + 4 <= 8 * val (captrail:int64)`
         STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[seen_mem] o
         check (fun th -> can (find_term ((=) `seen_mem`)) (concl th))) THEN
       REWRITE_TAC[seen_mem] THEN X_GEN_TAC `w_dg:int32` THEN DISCH_TAC THEN
       SUBGOAL_THEN `4 * val (w_dg:int32) + 4 <= 4 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
       X_GEN_TAC `psl_dg:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
       SUBGOAL_THEN `16 * val (psl_dg:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
       [UNDISCH_TAC `val (psl_dg:int64) <= val (mask:int64)` THEN ARITH_TAC; ALL_TAC] THEN
       CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (REWRITE_TAC[sep_arrays_mem; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC SEP_ARRAYS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN
       REPEAT CONJ_TAC THEN
       TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
       TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
       TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
       TRY (X_GEN_TAC `j_dg:num` THEN DISCH_TAC THEN
            SUBGOAL_THEN `8 * j_dg + 4 <= 8 * val (captrail:int64) /\ (8 * j_dg + 4) + 4 <= 8 * val (captrail:int64)`
              STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
            CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
       TRY (X_GEN_TAC `v_dg:int32` THEN DISCH_TAC THEN
            SUBGOAL_THEN `4 * val (v_dg:int32) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
            PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
       TRY (X_GEN_TAC `v_dg:int32` THEN DISCH_TAC THEN
            SUBGOAL_THEN `4 * val (v_dg:int32) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
            PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
       TRY (X_GEN_TAC `wi_dg:int32` THEN DISCH_TAC THEN
            SUBGOAL_THEN `8 * val (wi_dg:int32) + 4 <= 8 * nws /\ (8 * val wi_dg + 4) + 4 <= 8 * nws`
              STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
            CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
       TRY (X_GEN_TAC `didx_dg:int32` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
            SUBGOAL_THEN `16 * val (didx_dg:int32) + 16 <= 16 * nds` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
            REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN NO_TAC) THEN
  TRY (REWRITE_TAC[slot_mem; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC SLOT_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
       X_GEN_TAC `sidx_dg:int32` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
       SUBGOAL_THEN `40 * val (sidx_dg:int32) + 40 <= 40 * nslots` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (REWRITE_TAC[bucket_mem; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC BUCKET_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
       X_GEN_TAC `bi_dg:int32` THEN DISCH_TAC THEN
       SUBGOAL_THEN `16 * val (bi_dg:int32) + 16 <= 16 * nbuckets` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (REWRITE_TAC[guards_mem; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC GUARDS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
       X_GEN_TAC `gi_dg:num` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
       SUBGOAL_THEN `32 * gi_dg + 32 <= 32 * val (nguards:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC HEADS_MAP_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN
       REPEAT CONJ_TAC THEN
       TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
       TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
       X_GEN_TAC `hs_dg:int64` THEN DISCH_TAC THEN
       SUBGOAL_THEN `8 * val (hs_dg:int64) + 8 <= 8 * val (heads_cap:int64) /\ 4 * val hs_dg + 4 <= 4 * val heads_cap`
         STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (DISCH_TAC THEN
       EVERY_ASSUM (fun th ->
         if is_imp (concl th) && lhand (concl th) = `~(out_fail:int64 = word 0)`
         then STRIP_ASSUME_TAC (MP th (ASSUME `~(out_fail:int64 = word 0)`))
         else ALL_TAC) THEN
       REWRITE_TAC (stack_frame_rews `368`) THEN
       RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `368`)) THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
  TRY (STACK_MAYCHANGE_TAC `368` THEN NO_TAC) THEN
  TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC);;

let PREP_DG_LOCAL_SLOTS_TAC : tactic =
  SUBGOAL_THEN
    `word_sub (stackpointer:int64) (word 64) = word_add (word_sub stackpointer (word 72)) (word 8) /\
     word_sub (stackpointer:int64) (word 56) = word_add (word_sub stackpointer (word 72)) (word 16) /\
     word_sub (stackpointer:int64) (word 52) = word_add (word_sub stackpointer (word 72)) (word 20)`
    (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL
  [REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE; ALL_TAC];;

let DG_LOCAL_FINISH_TAC : tactic =
  NORM_STACK_ASSUMS_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ESI; EDX; ECX; R8D; READ_COMPONENT_COMPOSE; READ_BOTTOM_32_ZX;
                  bottom_32; bottomhalf; READ_SUBWORD; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32;
                  WORD_XOR_REFL; WORD_ZX_0] THEN
  REWRITE_TAC (stack_frame_rews `368`) THEN
  RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `368`)) THEN
  DG_PRESERVE_MEM_TAC;;

(* Helper sublemma for .Ldg_fail_with_code (0xe32 -> 0xe3a):
   writes *out_fail = word i when out_fail <> 0, preserving all VM state. *)
let TCALC_X86_DECIDE_GUARDS_FAIL_EXIT = prove
 (`!pc out_fail i fail0 rc stackpointer.
     (~(out_fail = word 0)
      ==> nonoverlapping (word pc:int64, 4793) (out_fail, 8) /\
          nonoverlapping (word_sub stackpointer (word 368), 376) (out_fail, 8))
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0xe32) /\
               read RSP s = word_sub stackpointer (word 72) /\
               read RAX s = rc /\
               read R14 s = out_fail /\
               read R15 s = word i /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0))
          (\s. read RIP s = word (pc + 0xe3a) /\
               read RSP s = word_sub stackpointer (word 72) /\
               read RAX s = rc /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = word i))
          (MAYCHANGE [RIP] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8)] ,,
           MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN
  ASM_CASES_TAC `out_fail:int64 = word 0` THENL [
    ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
    ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x16b)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 363 = pc + 3634`]; ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "pc_dg" THEN WORD_PC_TAC;
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `nonoverlapping (word (pc + 0xcc7):int64, 386) (out_fail:int64, 8)` ASSUME_TAC THENL
    [FIRST_X_ASSUM (MP_TAC o check (fun th -> is_imp (concl th) && can (find_term (fun t -> is_const t && fst (dest_const t) = "nonoverlapping")) (concl th))) THEN ASM_REWRITE_TAC[] THEN
     STRIP_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
    ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x16b)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 363 = pc + 3634`]; ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
    X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC [3] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "pc_dg" THEN WORD_PC_TAC
  ]);;

(* Helper: .Ldg_check_res (0xe1e -> 0xe32 if ival rc <= 0 else 0xce4 with R15 = word (i + 1)). *)
let TCALC_X86_DECIDE_GUARDS_CHECK_RES = prove
 (`!pc rc i.
     ensures x86
      (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
           read RIP s = word (pc + 0xe1e) /\
           read RAX s = rc /\
           read R15 s = word i)
      (\s. read RIP s = word (if ival rc <= &0 then pc + 0xe32 else pc + 0xce4) /\
           read RAX s = rc /\
           read R15 s = word (if ival rc <= &0 then i else i + 1))
      (MAYCHANGE [RIP; R15] ,,
       MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ASM_CASES_TAC `ival (rc:int64) <= &0` THENL [
    ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
    ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x157)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 343 = pc + 3614`]; ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0; TEST64_JLE_EQ] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "pc_dg" THEN WORD_PC_TAC;
    ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
    ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x157)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 343 = pc + 3614`]; ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0; TEST64_JLE_EQ] THEN
    X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD] THEN
    EXPAND_TAC "pc_dg" THEN WORD_PC_TAC
  ]);;

(* Resolve constant 32-bit guard-kind comparisons after substituting g_kind i = word k. *)
let DG_RESOLVE_CONST_RIP_TAC : tactic =
  TRY (POP_COND_RIP_TAC THEN
       ASM_SIMP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; WORD_SUB_0; VAL_EQ_0; VAL_EQ] THEN
       TRY (CONV_TAC (LAND_CONV (RAND_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV WORD_REDUCE_CONV))))) THEN
            REWRITE_TAC[]) THEN
       DISCH_TAC);;

(* Single-guard dispatch theorem (0xced -> 0xe32 if rc <= 0 else 0xce4 with R15 = word (i + 1)). *)
let TCALC_X86_DECIDE_ONE_GUARD = prove
 (`!pc vm nodes argv bind_p env_p trail seen work pairs ds ws watched watched_env sl bk
    heads_key heads_val heads_cap guards nguards out_fail
    nnodes nargv capbind capenv captrail capwork mask nds nws nslots nbuckets
    plus_sym kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    hkeys_fn hvals_fn watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
    deref_d acyc_d same_d watch_d hb_dm fuel_en usteps same_steps gc_steps
    g_kind g_space g_a g_b g_num g_bk g_ho
    bind_fn env_fn ntrail sep_mark trail_slot trail_old
    i seengen seen_fn pairgen pkey_fn pgen_fn fuel stackpointer.
     eval_one_guard_halts
       nnodes nargv nds nws nslots nbuckets
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
       deref_d acyc_d same_d watch_d hb_dm
       watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
       sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
       fuel_en capwork mask usteps same_steps gc_steps
       (g_kind i) (g_space i) (g_a i) (g_b i) (g_num i) (g_bk i) (g_ho i)
       bind_fn env_fn ntrail sep_mark trail_slot trail_old
       seengen seen_fn pairgen pkey_fn pgen_fn fuel /\
     vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
               bind_fn env_fn argv_fn (deref_d bind_fn env_fn) /\
     i < val (nguards:int64) /\
     val (sep_mark:int32) = val (ntrail:int64) /\
     val (ntrail:int64) <= val (captrail:int64) /\
     val (captrail:int64) < 2 EXP 32 /\
     val (capbind:int32) < 2 EXP 31 /\ val (capenv:int32) < 2 EXP 31 /\
     (!k:int64. val k < val capbind /\ ~(bind_fn k = word 0) ==> val (bind_fn k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(env_fn k = word 0) ==> val (env_fn k) < nnodes) /\
     nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\ nds < 2 EXP 32 /\ nws < 2 EXP 32 /\
     nslots < 2 EXP 32 /\ nbuckets < 2 EXP 32 /\
     4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
     8 * val captrail < 2 EXP 64 /\ 4 * val capwork <= 2 EXP 64 /\
     16 * (val mask + 1) <= 2 EXP 64 /\
     16 * nds <= 2 EXP 64 /\ 8 * nws <= 2 EXP 64 /\
     40 * nslots <= 2 EXP 64 /\ 16 * nbuckets <= 2 EXP 64 /\
     32 * val nguards <= 2 EXP 64 /\
     8 * val heads_cap <= 2 EXP 64 /\
     ~(word_sub stackpointer (word 56) = word 0) /\
     dg_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                   ds ws watched watched_env sl bk
                   heads_key heads_val heads_cap guards nguards out_fail
                   nnodes nargv capbind capenv captrail capwork mask
                   nds nws nslots nbuckets stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0xced) /\
               read RSP s = word_sub stackpointer (word 72) /\
               read RBX s = vm /\
               read R12 s = guards /\
               read R13 s = nguards /\
               read R14 s = out_fail /\
               read R15 s = word i /\
               read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
               read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
               read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
               read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
               read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               trail_mem trail (val ntrail) trail_slot trail_old s /\
               seen_mem seen nnodes seen_fn s /\
               pairs_mem pairs mask pkey_fn pgen_fn s /\
               sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                              trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s /\
               guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
               heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s)
          (\s. let res = eval_one_guard_spec
                           kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                           capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
                           deref_d acyc_d same_d watch_d hb_dm
                           watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                           sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                           fuel_en capwork mask usteps same_steps gc_steps
                           ((g_kind:num->int32) (i:num)) ((g_space:num->int32) i)
                         ((g_a:num->int32) i) ((g_b:num->int32) i)
                         ((g_num:num->int64) i) ((g_bk:num->int32) i) ((g_ho:num->int32) i)
                           bind_fn env_fn ntrail sep_mark trail_slot trail_old
                           seengen seen_fn pairgen pkey_fn pgen_fn fuel in
               let rc = FST res in
               read RIP s = word (if ival rc <= &0 then pc + 0xe32 else pc + 0xce4) /\
               read RSP s = word_sub stackpointer (word 72) /\
               read RBX s = vm /\
               read R12 s = guards /\
               read R13 s = nguards /\
               read R14 s = out_fail /\
               read R15 s = word (if ival rc <= &0 then i else i + 1) /\
               read RAX s = rc /\
               read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
               read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
               read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
               read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND (SND (SND (SND res))))) /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 168))) s = FST (SND res) /\
               read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND (SND (SND res))) /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
               read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               trail_mem trail (val ntrail) trail_slot trail_old s /\
               seen_mem seen nnodes (FST (SND (SND res))) s /\
               pairs_mem pairs mask (FST (SND (SND (SND (SND res)))))
                                    (FST (SND (SND (SND (SND (SND res)))))) s /\
               sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                              trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s /\
               guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
               heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s)
          (MAYCHANGE [RSP; RIP; RAX; RBX; RBP; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R15] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes (word_sub stackpointer (word 368), 320);
                      memory :> bytes (word_add vm (word 112), 8);
                      memory :> bytes (word_add vm (word 144), 8);
                      memory :> bytes (word_add vm (word 168), 4);
                      memory :> bytes (word_add vm (word 172), 4);
                      memory :> bytes (word_add vm (word 220), 4);
                      memory :> bytes (bind_p, 4 * val capbind);
                      memory :> bytes (env_p, 4 * val capenv);
                      memory :> bytes (trail, 8 * val captrail);
                      memory :> bytes (seen, 4 * nnodes);
                      memory :> bytes (work, 4 * val capwork);
                      memory :> bytes (pairs, 16 * (val mask + 1))] ,,
           MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  STRIP_TAC THEN
  ABBREV_TAC `og_res = eval_one_guard_spec
                         kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                         capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
                         deref_d acyc_d same_d watch_d hb_dm
                         watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                         sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                         fuel_en capwork mask usteps same_steps gc_steps
                         ((g_kind:num->int32) (i:num)) ((g_space:num->int32) i)
                         ((g_a:num->int32) i) ((g_b:num->int32) i)
                         ((g_num:num->int64) i) ((g_bk:num->int32) i) ((g_ho:num->int32) i)
                         bind_fn env_fn ntrail sep_mark trail_slot trail_old
                         seengen seen_fn pairgen pkey_fn pgen_fn fuel` THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  (* Helper to finish from pc + 0xe1e via TCALC_X86_DECIDE_GUARDS_CHECK_RES *)
  let finish_check_res_tac rc_tm =
    MP_TAC (SPECL [`pc:num`; rc_tm; `i:num`] TCALC_X86_DECIDE_GUARDS_CHECK_RES) THEN
    REWRITE_TAC[SOME_FLAGS] THEN
    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `read memory s1 = read memory s0` ASSUME_TAC THENL
      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (FIRST [MATCH_MP_TAC VM_DAG_MEM_EQ_MEM; MATCH_MP_TAC TRAIL_MEM_EQ_MEM;
                  MATCH_MP_TAC SEEN_MEM_EQ_MEM; MATCH_MP_TAC PAIRS_MEM_EQ_MEM;
                  MATCH_MP_TAC SEP_ARRAYS_MEM_EQ_MEM; MATCH_MP_TAC SLOT_MEM_EQ_MEM;
                  MATCH_MP_TAC BUCKET_MEM_EQ_MEM; MATCH_MP_TAC GUARDS_MEM_EQ_MEM;
                  MATCH_MP_TAC HEADS_MAP_MEM_EQ_MEM] THEN
           EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC)
    ] in
  let setup_rbp_tac =
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
    UNPACK_DG_NONOVERLAP_TAC THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[guards_mem; LET_DEF; LET_END_DEF] o
      check (fun th -> can (find_term ((=) `guards_mem`)) (concl th))) THEN
    FIRST_ASSUM (fun th ->
      if is_forall (concl th) && can (find_term ((=) `g_kind:num->int32`)) (concl th)
      then STRIP_ASSUME_TAC (MP (SPEC `i:num` th) (ASSUME `i < val (nguards:int64)`))
      else fail()) THEN
    ABBREV_TAC `gp:int64 = word_add guards (word (32 * i))` THEN
    ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x26)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 38 = pc + 3309`]; ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (1--3) THEN
    SUBGOAL_THEN `read RBP s3 = gp`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RBP s3` then h else th)) THENL
    [UNABBREV_TAC "gp" THEN ASM_REWRITE_TAC[WORD_32_SHL] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC [4] in
  let bbb_pred rc_tm sg_tm sn_tm pg_tm pk_tm pga_tm fl_tm =
    subst [rc_tm,`rc__:int64`; sg_tm,`sg__:int32`; sn_tm,`sn__:int32->int32`;
           pg_tm,`pg__:int32`; pk_tm,`pk__:int64->int64`; pga_tm,`pga__:int64->int32`;
           fl_tm,`fl__:int64`]
      `\s. read RSP s = word_sub stackpointer (word 72) /\
           read RBX s = vm /\
           read R12 s = guards /\
           read R13 s = nguards /\
           read R14 s = out_fail /\
           read R15 s = word i /\
           read RAX s = (rc__:int64) /\
           read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
           read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
           read (memory :> bytes64 (word_add vm (word 48))) s = work /\
           read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
           read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
           read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
           read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
           read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
           read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
           read (memory :> bytes64 (word_add vm (word 144))) s = (fl__:int64) /\
           read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
           read (memory :> bytes32 (word_add vm (word 168))) s = (sg__:int32) /\
           read (memory :> bytes32 (word_add vm (word 172))) s = (pg__:int32) /\
           read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
           read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
           read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
           vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                      kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
           trail_mem trail (val ntrail) trail_slot trail_old s /\
           seen_mem seen nnodes (sn__:int32->int32) s /\
           pairs_mem pairs mask (pk__:int64->int64) (pga__:int64->int32) s /\
           sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                          trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
           slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
           bucket_mem bk nbuckets bk_first s /\
           guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
           heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s` in
  (* Case 1: G_EQUAL (0) *)
  ASM_CASES_TAC `(g_kind:num->int32) i = word 0` THENL [
    ABBREV_TAC `sres = same_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                 capbind capenv (deref_d bind_fn env_fn) fuel_en capwork mask pairgen
                                 (same_steps (g_a (i:num)) (g_b i)) (g_a i) (g_b i) pkey_fn pgen_fn fuel` THEN
    ABBREV_TUPLE_TAC "sres" ["s_rc"; "s_pgen"; "s_pkey"; "s_pgarr"; "s_fuel"] THEN
    SUBGOAL_THEN `og_res = ((s_rc:int64), (seengen:int32), (seen_fn:int32->int32), (s_pgen:int32), (s_pkey:int64->int64), (s_pgarr:int64->int32), (s_fuel:int64))`
      (fun h -> REWRITE_TAC[h; FST; SND]) THENL
    [UNABBREV_TAC "og_res" THEN ONCE_REWRITE_TAC[eval_one_guard_spec] THEN
     PURE_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN
     PURE_ASM_REWRITE_TAC[COND_CLAUSES; REFL_CLAUSE] THEN REFL_TAC; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 0xe1e`
      (bbb_pred `s_rc:int64` `seengen:int32` `seen_fn:int32->int32` `s_pgen:int32`
                `s_pkey:int64->int64` `s_pgarr:int64->int32` `s_fuel:int64`) THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc + 0xd3f`
        (bbb_pred `s_rc:int64` `seengen:int32` `seen_fn:int32->int32` `s_pgen:int32`
                  `s_pkey:int64->int64` `s_pgarr:int64->int32` `s_fuel:int64`) THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x43a`
         `\s. read RSP s = word_sub stackpointer (word 80) /\
              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0xd3f) /\
              read RDI s = vm /\ read ESI s = g_a i /\ read EDX s = g_b i /\
              read RBX s = vm /\ read R12 s = guards /\ read R13 s = nguards /\
              read R14 s = out_fail /\ read R15 s = word i /\
              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
              read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
              read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
              read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
              read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
              read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
              trail_mem trail (val ntrail) trail_slot trail_old s /\
              seen_mem seen nnodes seen_fn s /\
              pairs_mem pairs mask pkey_fn pgen_fn s /\
              sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                             trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
              slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
              bucket_mem bk nbuckets bk_first s /\
              guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
              heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s` THEN
        CONJ_TAC THENL [
          setup_rbp_tac THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (5--6) THEN
          DG_RESOLVE_CONST_RIP_TAC THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (7--9) THEN
          X86_STEP_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXEC 10 THEN
          DG_LOCAL_FINISH_TAC;
          MP_TAC (SPECL
            [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
             `work:int64`; `pairs:int64`; `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`;
             `capwork:int64`; `mask:int64`; `kind_fn:int32->byte`; `flags_fn:int32->byte`;
             `nargs_fn:int32->int32`; `args_fn:int32->int32`; `val_fn:int32->int64`;
             `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
             `(deref_d:(int64->int32)->(int64->int32)->int32->num) bind_fn env_fn`;
             `(g_a:num->int32) i`; `(g_b:num->int32) i`; `fuel_en:int32`; `pairgen:int32`;
             `(same_steps:int32->int32->num) ((g_a:num->int32) i) ((g_b:num->int32) i)`;
             `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`;
             `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0xd3f):int64`]
            TCALC_X86_SAME_CORRECT) THEN
          REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
          ANTS_TAC THENL [
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[dg_nonoverlap; LET_DEF; LET_END_DEF] o
              check (fun th -> can (find_term ((=) `dg_nonoverlap`)) (concl th))) THEN
            FIRST_ASSUM (MP_TAC o REWRITE_RULE[eval_one_guard_halts; LET_DEF; LET_END_DEF] o
              check (fun th -> can (find_term ((=) `eval_one_guard_halts`)) (concl th))) THEN
            ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
            REPEAT CONJ_TAC THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN SAFE_ARITH_TAC;
            DISCH_THEN (fun th -> ASSUM_LIST (fun asl ->
              let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
              MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE abbs th)))) THEN
            UNPACK_DG_NONOVERLAP_TAC THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
              SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word 64) =
                            word_sub stackpointer (word 144)` SUBST1_TAC THENL
              [CONV_TAC WORD_RULE; REWRITE_TAC (stack_frame_rews `368`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC];
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word 64) =
                            word_sub stackpointer (word 144)` (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL
              [CONV_TAC WORD_RULE; ALL_TAC] THEN
              ASM_REWRITE_TAC[] THEN DG_PRESERVE_MEM_TAC
            ]
          ]
        ];
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
        ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x78)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 120 = pc + 3391`]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC [1] THEN
        DG_LOCAL_FINISH_TAC
      ];
      finish_check_res_tac `s_rc:int64`
    ];
    (* Case 2: G_DIFFERENT (6) *)
    ASM_CASES_TAC `(g_kind:num->int32) i = word 6` THENL [
      ABBREV_TAC `pres = possible_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                       capbind capenv captrail deref_d acyc_d fuel_en capwork mask
                                       watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                                       same_d watch_d (usteps (g_a (i:num)) (g_b i)) (g_a i) (g_b i)
                                       bind_fn env_fn ntrail sep_mark trail_slot trail_old
                                       seengen seen_fn pairgen pkey_fn pgen_fn fuel` THEN
      ABBREV_TUPLE_TAC "pres" ["prc"; "p_sgen"; "p_seen"; "p_pgen"; "p_pkey"; "p_pgarr"; "p_fuel"] THEN
      SUBGOAL_THEN `og_res = ((if ival (prc:int64) < &0 then prc else word_xor prc (word 1)),
                              (p_sgen:int32), (p_seen:int32->int32), (p_pgen:int32), (p_pkey:int64->int64), (p_pgarr:int64->int32), (p_fuel:int64))`
        (fun h -> REWRITE_TAC[h; FST; SND]) THENL
      [UNABBREV_TAC "og_res" THEN ONCE_REWRITE_TAC[eval_one_guard_spec] THEN
       PURE_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN
       PURE_ASM_REWRITE_TAC[COND_CLAUSES; REFL_CLAUSE] THEN REFL_TAC; ALL_TAC] THEN
      ENSURES_SEQUENCE_TAC `pc + 0xd52`
        (bbb_pred `prc:int64` `p_sgen:int32` `p_seen:int32->int32`
                  `p_pgen:int32` `p_pkey:int64->int64` `p_pgarr:int64->int32` `p_fuel:int64`) THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0xa03`
         `\s. read RSP s = word_sub stackpointer (word 80) /\
              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0xd52) /\
              read RDI s = vm /\ read ESI s = g_a i /\ read EDX s = g_b i /\
              read RBX s = vm /\ read R12 s = guards /\ read R13 s = nguards /\
              read R14 s = out_fail /\ read R15 s = word i /\
              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
              read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
              read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
              read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
              read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
              read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
              trail_mem trail (val ntrail) trail_slot trail_old s /\
              seen_mem seen nnodes seen_fn s /\
              pairs_mem pairs mask pkey_fn pgen_fn s /\
              sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                             trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
              slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
              bucket_mem bk nbuckets bk_first s /\
              guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
              heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s` THEN
        CONJ_TAC THENL [
          setup_rbp_tac THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (5--6) THEN
          DG_RESOLVE_CONST_RIP_TAC THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (7--8) THEN
          DG_RESOLVE_CONST_RIP_TAC THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (9--10) THEN
          DG_RESOLVE_CONST_RIP_TAC THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (11--12) THEN
          DG_RESOLVE_CONST_RIP_TAC THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (13--14) THEN
          DG_RESOLVE_CONST_RIP_TAC THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (15--17) THEN
          X86_STEP_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXEC 18 THEN
          DG_LOCAL_FINISH_TAC;
          MP_TAC (SPECL
            [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
             `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
             `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`;
             `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
             `capwork:int64`; `mask:int64`; `nds:num`; `nws:num`;
             `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
             `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
             `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
             `ws_diseq:int32->int32`; `ws_next:int32->int32`;
             `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
             `deref_d:(int64->int32)->(int64->int32)->int32->num`;
             `acyc_d:(int64->int32)->(int64->int32)->num->num`;
             `same_d:(int64->int32)->(int64->int32)->int32->int32->num`;
             `watch_d:(int64->int32)->(int64->int32)->num->num`;
             `fuel_en:int32`; `(usteps:int32->int32->num) ((g_a:num->int32) i) ((g_b:num->int32) i)`;
             `(g_a:num->int32) i`; `(g_b:num->int32) i`;
             `bind_fn:int64->int32`; `env_fn:int64->int32`; `ntrail:int64`; `sep_mark:int32`; `trail_slot:num->int32`; `trail_old:num->int32`;
             `seengen:int32`; `seen_fn:int32->int32`; `pairgen:int32`;
             `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`;
             `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0xd52):int64`]
            TCALC_X86_POSSIBLE_CORRECT) THEN
          REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
          ANTS_TAC THENL [
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[dg_nonoverlap; LET_DEF; LET_END_DEF] o
              check (fun th -> can (find_term ((=) `dg_nonoverlap`)) (concl th))) THEN
            FIRST_ASSUM (MP_TAC o REWRITE_RULE[eval_one_guard_halts; LET_DEF; LET_END_DEF] o
              check (fun th -> can (find_term ((=) `eval_one_guard_halts`)) (concl th))) THEN
            ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
            REPEAT CONJ_TAC THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN SAFE_ARITH_TAC;
            DISCH_THEN (fun th -> ASSUM_LIST (fun asl ->
              let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
              MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE abbs th)))) THEN
            UNPACK_DG_NONOVERLAP_TAC THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
              SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word 176) =
                            word_sub stackpointer (word 256)` SUBST1_TAC THENL
              [CONV_TAC WORD_RULE; REWRITE_TAC (stack_frame_rews `368`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC];
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word 176) =
                            word_sub stackpointer (word 256)` (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL
              [CONV_TAC WORD_RULE; ALL_TAC] THEN
              ASM_REWRITE_TAC[] THEN DG_PRESERVE_MEM_TAC
            ]
          ]
        ];
        (* At pc + 0xd52: js 0xe32 else xor $1, %rax; jmp 0xe1e *)
        ASM_CASES_TAC `ival (prc:int64) < &0` THENL [
          SUBGOAL_THEN `ival (prc:int64) <= &0` ASSUME_TAC THENL [UNDISCH_TAC `ival (prc:int64) < &0` THEN INT_ARITH_TAC; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
          ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x8b)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 139 = pc + 3410`]; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
          DG_LOCAL_FINISH_TAC;
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0xe1e`
            (bbb_pred `word_xor (prc:int64) (word 1)` `p_sgen:int32` `p_seen:int32->int32`
                      `p_pgen:int32` `p_pkey:int64->int64` `p_pgarr:int64->int32` `p_fuel:int64`) THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
            ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x8b)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 139 = pc + 3410`]; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
            X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (3--4) THEN
            DG_LOCAL_FINISH_TAC;
            finish_check_res_tac `word_xor (prc:int64) (word 1)`
          ]
        ]
      ];
      (* Case 3: G_NONE (1), G_COUNT (2), G_ANY (5) *)
      ASM_CASES_TAC `(g_kind:num->int32) i = word 1 \/ g_kind i = word 2 \/ g_kind i = word 5` THENL [
        ABBREV_TAC `expected_g:int64 = if (g_kind:num->int32) i = word 2 then g_num i else word 0` THEN
        ABBREV_TAC `is_any_g:int32 = if (g_kind:num->int32) i = word 5 then word 1 else word 0` THEN
        ABBREV_TAC `u_g:int32 = deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) ((g_a:num->int32) (i:num)) ((deref_d:(int64->int32)->(int64->int32)->int32->num) bind_fn env_fn (g_a i))` THEN
        ABBREV_TAC `ku_g:byte = (kind_fn:int32->byte) u_g` THEN
        ABBREV_TAC `key_g:int64 = tcalc_head_key (head_tag_of_kind ku_g) (head_val_of_kind ku_g ((val_fn:int32->int64) u_g))` THEN
        ABBREV_TAC `dyn_bk:int32 = if head_is_concrete ku_g then word_zx (head_bucket_lookup_spec heads_cap key_g ((hb_dm:int32->num) ((g_a:num->int32) (i:num))) hkeys_fn hvals_fn):int32 else word 0` THEN
        ABBREV_TAC `dyn_ho:int32 = if head_is_concrete ku_g then word 0 else word 1` THEN
        ABBREV_TAC `bk_idx_g:int32 = if (g_ho:num->int32) i = word 2 then dyn_bk else g_bk i` THEN
        ABBREV_TAC `ho_g:int32 = if (g_ho:num->int32) i = word 2 then dyn_ho else g_ho i` THEN
        ABBREV_TAC `gcres = guard_count_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                             capbind capenv captrail deref_d acyc_d same_d watch_d
                                             watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                                             sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                                             fuel_en capwork mask usteps same_steps (gc_steps bk_idx_g ho_g (g_space (i:num)) (g_a i))
                                             bk_idx_g ho_g (g_space i) (g_a i) expected_g is_any_g
                                             bind_fn env_fn ntrail sep_mark trail_slot trail_old
                                             seengen seen_fn pairgen pkey_fn pgen_fn fuel` THEN
        ABBREV_TUPLE_TAC "gcres" ["g_rc"; "g_sgen"; "g_seen"; "g_pgen"; "g_pkey"; "g_pgarr"; "g_fuel"] THEN
        SUBGOAL_THEN `(og_res:int64#int32#(int32->int32)#int32#(int64->int64)#(int64->int32)#int64) = gcres` (fun h -> REWRITE_TAC[h] THEN ASM_REWRITE_TAC[FST; SND]) THENL
        [UNABBREV_TAC "og_res" THEN ONCE_REWRITE_TAC[eval_one_guard_spec] THEN
         PURE_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN
         PURE_ASM_REWRITE_TAC[COND_CLAUSES; REFL_CLAUSE] THEN
         MAP_EVERY (TRY o UNABBREV_TAC) ["gcres"; "bk_idx_g"; "ho_g"; "dyn_bk"; "dyn_ho"; "key_g"; "ku_g"; "u_g"; "expected_g"; "is_any_g"] THEN
         REFL_TAC; ALL_TAC] THEN
        (* Sequence 3A: reach .Ldg_call_count (pc + 0xd7b) with R9 = expected_g, RAX = word_zx is_any_g *)
        ENSURES_SEQUENCE_TAC `pc + 0xe1e`
          (bbb_pred `g_rc:int64` `g_sgen:int32` `g_seen:int32->int32`
                    `g_pgen:int32` `g_pkey:int64->int64` `g_pgarr:int64->int32` `g_fuel:int64`) THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0xdb4`
           `\s. read RSP s = word_sub stackpointer (word 72) /\
                read RBX s = vm /\ read RBP s = word_add guards (word (32 * i)) /\
                read R12 s = guards /\ read R13 s = nguards /\
                read R14 s = out_fail /\ read R15 s = word i /\
                read RAX s = word_zx (is_any_g:int32) /\
                read RSI s = word_zx (bk_idx_g:int32) /\
                read RDX s = word_zx (ho_g:int32) /\
                read R9 s = expected_g /\
                read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
                read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                           kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                trail_mem trail (val ntrail) trail_slot trail_old s /\
                seen_mem seen nnodes seen_fn s /\
                pairs_mem pairs mask pkey_fn pgen_fn s /\
                sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                               trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                bucket_mem bk nbuckets bk_first s /\
                guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s` THEN
          CONJ_TAC THENL [
            ENSURES_SEQUENCE_TAC `pc + 0xd7b`
             `\s. read RSP s = word_sub stackpointer (word 72) /\
                  read RBX s = vm /\ read RBP s = word_add guards (word (32 * i)) /\
                  read R12 s = guards /\ read R13 s = nguards /\
                  read R14 s = out_fail /\ read R15 s = word i /\
                  read RAX s = word_zx (is_any_g:int32) /\
                  read R9 s = expected_g /\
                  read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                  read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
                  read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                  read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                  read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                             kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                  trail_mem trail (val ntrail) trail_slot trail_old s /\
                  seen_mem seen nnodes seen_fn s /\
                  pairs_mem pairs mask pkey_fn pgen_fn s /\
                  sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                 trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                  slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                  bucket_mem bk nbuckets bk_first s /\
                  guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                  heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s` THEN
            CONJ_TAC THENL [
              (* Dispatch 1 (NONE), 2 (COUNT), 5 (ANY) -> 0xd7b *)
              ASM_CASES_TAC `(g_kind:num->int32) i = word 1` THENL [
                SUBGOAL_THEN `expected_g:int64 = word 0 /\ is_any_g:int32 = word 0` STRIP_ASSUME_TAC THENL
                [MAP_EVERY EXPAND_TAC ["expected_g"; "is_any_g"] THEN REWRITE_TAC[ASSUME `(g_kind:num->int32) i = word 1`] THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[]; ALL_TAC] THEN
                setup_rbp_tac THEN
                X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (5--6) THEN
                DG_RESOLVE_CONST_RIP_TAC THEN
                X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (7--8) THEN
                DG_RESOLVE_CONST_RIP_TAC THEN
                X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (9--11) THEN
                DG_LOCAL_FINISH_TAC;
                ASM_CASES_TAC `(g_kind:num->int32) i = word 2` THENL [
                  SUBGOAL_THEN `expected_g:int64 = (g_num:num->int64) i /\ is_any_g:int32 = word 0` STRIP_ASSUME_TAC THENL
                  [MAP_EVERY EXPAND_TAC ["expected_g"; "is_any_g"] THEN REWRITE_TAC[ASSUME `(g_kind:num->int32) i = word 2`] THEN CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[]; ALL_TAC] THEN
                  setup_rbp_tac THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (5--6) THEN
                  DG_RESOLVE_CONST_RIP_TAC THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (7--8) THEN
                  DG_RESOLVE_CONST_RIP_TAC THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (9--10) THEN
                  DG_RESOLVE_CONST_RIP_TAC THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (11--13) THEN
                  DG_LOCAL_FINISH_TAC;
                  SUBGOAL_THEN `(g_kind:num->int32) i = word 5 /\ expected_g:int64 = word 0 /\ is_any_g:int32 = word 1` STRIP_ASSUME_TAC THENL
                  [CONJ_TAC THENL
                   [UNDISCH_TAC `(g_kind:num->int32) i = word 1 \/ g_kind i = word 2 \/ g_kind i = word 5` THEN ASM_SIMP_TAC[];
                    MAP_EVERY EXPAND_TAC ["expected_g"; "is_any_g"] THEN
                    SUBGOAL_THEN `(g_kind:num->int32) i = word 5` SUBST1_TAC THENL
                    [UNDISCH_TAC `(g_kind:num->int32) i = word 1 \/ g_kind i = word 2 \/ g_kind i = word 5` THEN ASM_SIMP_TAC[];
                     CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[]]]; ALL_TAC] THEN
                  setup_rbp_tac THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (5--6) THEN
                  DG_RESOLVE_CONST_RIP_TAC THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (7--8) THEN
                  DG_RESOLVE_CONST_RIP_TAC THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (9--10) THEN
                  DG_RESOLVE_CONST_RIP_TAC THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (11--12) THEN
                  DG_RESOLVE_CONST_RIP_TAC THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (13--14) THEN
                  DG_LOCAL_FINISH_TAC
                ]
              ];
              (* At pc + 0xd7b: static bucket vs dynamic head_bucket call -> pc + 0xdb4 *)
              ASM_CASES_TAC `(g_ho:num->int32) i = word 2` THENL [
                (* Dynamic head_bucket call: b18 -> b26 -> CALL head_bucket -> b3a -> b51 *)
                SUBGOAL_THEN `bk_idx_g:int32 = dyn_bk /\ ho_g:int32 = dyn_ho` STRIP_ASSUME_TAC THENL
                [MAP_EVERY EXPAND_TAC ["bk_idx_g"; "ho_g"] THEN REWRITE_TAC[ASSUME `(g_ho:num->int32) i = word 2`]; ALL_TAC] THEN
                ENSURES_SEQUENCE_TAC `pc + 0xd9d`
                 `\s. read RSP s = word_sub stackpointer (word 72) /\
                      read RBX s = vm /\ read RBP s = word_add guards (word (32 * i)) /\
                      read R12 s = guards /\ read R13 s = nguards /\
                      read R14 s = out_fail /\ read R15 s = word i /\
                      read RAX s = (if head_is_concrete ku_g
                                    then head_bucket_lookup_spec heads_cap key_g (hb_dm (g_a i)) hkeys_fn hvals_fn
                                    else word 0) /\
                      read (memory :> bytes32 (word_sub stackpointer (word 56))) s = dyn_ho /\
                      read (memory :> bytes32 (word_sub stackpointer (word 52))) s = is_any_g /\
                      read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                      read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                      read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                      read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                      read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                      read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                      read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
                      read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                      read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                      read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                      read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                      read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                      read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                      read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                      read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                      read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                      vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                 kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                      trail_mem trail (val ntrail) trail_slot trail_old s /\
                      seen_mem seen nnodes seen_fn s /\
                      pairs_mem pairs mask pkey_fn pgen_fn s /\
                      sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                     trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                      slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                      bucket_mem bk nbuckets bk_first s /\
                      guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                      heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s` THEN
                CONJ_TAC THENL [
                  ENSURES_SEQUENCE_TAC `pc + 0xf99`
                   `\s. read RSP s = word_sub stackpointer (word 80) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0xd9d) /\
                        read RBX s = vm /\ read RBP s = word_add guards (word (32 * i)) /\
                        read RDI s = vm /\ read ESI s = g_a i /\
                        read RDX s = word_sub stackpointer (word 56) /\
                        read R12 s = guards /\ read R13 s = nguards /\
                        read R14 s = out_fail /\ read R15 s = word i /\
                        read (memory :> bytes32 (word_sub stackpointer (word 52))) s = is_any_g /\
                        read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                        read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                        read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
                        read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                        read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                        read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                        read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                        read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                   kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                        trail_mem trail (val ntrail) trail_slot trail_old s /\
                        seen_mem seen nnodes seen_fn s /\
                        pairs_mem pairs mask pkey_fn pgen_fn s /\
                        sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                       trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                        slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                        bucket_mem bk nbuckets bk_first s /\
                        guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                        heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
                    UNPACK_DG_NONOVERLAP_TAC THEN
                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[guards_mem; LET_DEF; LET_END_DEF] o
                      check (fun th -> can (find_term ((=) `guards_mem`)) (concl th))) THEN
                    FIRST_ASSUM (fun th ->
                      if is_forall (concl th) && can (find_term ((=) `g_ho:num->int32`)) (concl th)
                      then STRIP_ASSUME_TAC (MP (SPEC `i:num` th) (ASSUME `i < val (nguards:int64)`))
                      else fail()) THEN
                    ABBREV_TAC `gp:int64 = word_add guards (word (32 * i))` THEN
                    SUBGOAL_THEN `nonoverlapping (word_sub (stackpointer:int64) (word 368), 368) (gp:int64, 32)` ASSUME_TAC THENL
                    [EXPAND_TAC "gp" THEN MATCH_MP_TAC NONOVERLAPPING_SUBRANGE_ELEM THEN
                     EXISTS_TAC `val (nguards:int64)` THEN
                     REPEAT CONJ_TAC THENL
                     [NONOVERLAPPING_TAC; SAFE_ARITH_TAC; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
                     ALL_TAC] THEN
                    ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0xb4)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 180 = pc + 3451`]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (3--6) THEN
                    X86_STEP_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXEC 7 THEN
                    DG_LOCAL_FINISH_TAC;
                    (* Compositional CALL to TCALC_X86_HEAD_BUCKET_CORRECT *)
                    SUBGOAL_THEN `~(word_sub (stackpointer:int64) (word 56) = word 0)` ASSUME_TAC THENL
                    [(* Non-null stack local address &is_var at stackpointer - 56. *)
                     ASM_REWRITE_TAC[]; ALL_TAC] THEN
                    MP_TAC (SPECL
                      [`pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
                       `capbind:int32`; `capenv:int32`; `kind_fn:int32->byte`; `val_fn:int32->int64`;
                       `bind_fn:int64->int32`; `env_fn:int64->int32`;
                       `(g_a:num->int32) i`; `(deref_d:(int64->int32)->(int64->int32)->int32->num) bind_fn env_fn ((g_a:num->int32) i)`;
                       `word_sub (stackpointer:int64) (word 56)`;
                       `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
                       `(hb_dm:int32->num) ((g_a:num->int32) i)`; `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
                       `vm:int64`; `word_add guards (word (32 * i)):int64`;
                       `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0xd9d):int64`]
                      TCALC_X86_HEAD_BUCKET_CORRECT) THEN
                    REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                    ANTS_TAC THENL [
                      UNPACK_DG_NONOVERLAP_TAC THEN
                      SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word 32) =
                                    word_sub stackpointer (word 112)` (fun h -> REWRITE_TAC[h]) THENL
                      [CONV_TAC WORD_RULE; ALL_TAC] THEN
                      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF] o
                        check (fun th -> can (find_term ((=) `vm_dag_wf`)) (concl th))) THEN
                      FIRST_ASSUM (fun th ->
                        if can (find_term ((=) `eval_one_guard_halts`)) (concl th)
                        then
                          let th1 = REWRITE_RULE[eval_one_guard_halts; LET_DEF; LET_END_DEF;
                                                 ASSUME `~((g_kind:num->int32) i = word 0)`;
                                                 ASSUME `~((g_kind:num->int32) i = word 6)`;
                                                 ASSUME `(g_kind:num->int32) i = word 1 \/ g_kind i = word 2 \/ g_kind i = word 5`;
                                                 ASSUME `(g_ho:num->int32) i = word 2`] th in
                          ASSUM_LIST (fun asl ->
                            let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
                            STRIP_ASSUME_TAC (REWRITE_RULE abbs th1))
                        else fail()) THEN
                      ASM_REWRITE_TAC[] THEN
                      SUBGOAL_THEN `val (u_g:int32) < nnodes /\ 40 * val u_g + 40 <= 40 * nnodes` STRIP_ASSUME_TAC THENL
                      [EXPAND_TAC "u_g" THEN
                       SUBGOAL_THEN `val (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv)
                                                   ((g_a:num->int32) i)
                                                   ((deref_d:(int64->int32)->(int64->int32)->int32->num) bind_fn env_fn (g_a i))) < nnodes`
                         MP_TAC THENL [ASM_SIMP_TAC[LE_REFL]; ARITH_TAC]; ALL_TAC] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
                      TRY (EXPAND_TAC "u_g" THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                      TRY (DG_SAFE_NONOVERLAPPING_TAC THEN NO_TAC) THEN
                      TRY (X_GEN_TAC `i':num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
                           TRY (DISCH_THEN STRIP_ASSUME_TAC THEN DG_DEREF_NONOVERLAP_TAC THEN NO_TAC) THEN
                           TRY (DG_DEREF_NONOVERLAP_TAC THEN NO_TAC) THEN NO_TAC) THEN
                      TRY (STRIP_TAC THEN X_GEN_TAC `i':num` THEN DISCH_TAC THEN
                           SUBGOAL_THEN `val (u64map_probe_at (word_sub heads_cap (word 1))
                                           (word_and (tcalc_u64map_hash key_g) (word_sub heads_cap (word 1))) i') < val (heads_cap:int64)`
                             ASSUME_TAC THENL [MATCH_MP_TAC VAL_U64MAP_PROBE_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                           CONJ_TAC THEN
                           (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
                            MATCH_MP_TAC NONOVERLAPPING_SUBRANGE_ELEM THEN EXISTS_TAC `val (heads_cap:int64)` THEN
                            REPEAT CONJ_TAC THENL
                            [REWRITE_TAC (stack_frame_rews `368`) THEN NONOVERLAPPING_TAC;
                             ARITH_TAC;
                             UNDISCH_TAC `8 * val (heads_cap:int64) <= 2 EXP 64` THEN ARITH_TAC;
                             ASM_REWRITE_TAC[]]) THEN NO_TAC);
                      DISCH_THEN (fun th ->
                        ASSUM_LIST (fun asl ->
                          let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
                          MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE abbs th)))) THEN
                      UNPACK_DG_NONOVERLAP_TAC THEN
                      REPEAT CONJ_TAC THENL [
                        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                        REPEAT CONJ_TAC THENL [
                          FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem] o
                            check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN SIMP_TAC[];
                          MATCH_MP_TAC VM_DAG_MEM_IMP_DEREF_CHAIN THEN
                          MAP_EVERY EXISTS_TAC [`argv:int64`; `nnodes:num`; `nargv:num`; `flags_fn:int32->byte`;
                                                `nargs_fn:int32->int32`; `args_fn:int32->int32`; `argv_fn:int32->int32`] THEN
                          ASM_REWRITE_TAC[ETA_AX] THEN
                          FIRST_ASSUM (MP_TAC o REWRITE_RULE[eval_one_guard_halts; LET_DEF; LET_END_DEF] o
                            check (fun th -> can (find_term ((=) `eval_one_guard_halts`)) (concl th))) THEN
                          ASM_REWRITE_TAC[] THEN SIMP_TAC[];
                          FIRST_ASSUM (MP_TAC o REWRITE_RULE[eval_one_guard_halts; LET_DEF; LET_END_DEF] o
                            check (fun th -> can (find_term ((=) `eval_one_guard_halts`)) (concl th))) THEN
                          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
                          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                            check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF; ETA_AX] o
                            check (fun th -> can (find_term ((=) `vm_dag_wf`)) (concl th))) THEN
                          SUBGOAL_THEN `val (u_g:int32) < nnodes` ASSUME_TAC THENL
                          [EXPAND_TAC "u_g" THEN ASM_SIMP_TAC[LE_REFL]; ASM_SIMP_TAC[]];
                          FIRST_ASSUM (MP_TAC o REWRITE_RULE[heads_map_mem] o
                            check (fun th -> can (find_term ((=) `heads_map_mem`)) (concl th))) THEN SIMP_TAC[];
                          FIRST_ASSUM (MP_TAC o REWRITE_RULE[heads_map_mem] o
                            check (fun th -> can (find_term ((=) `heads_map_mem`)) (concl th))) THEN SIMP_TAC[];
                          FIRST_ASSUM (MP_TAC o REWRITE_RULE[heads_map_mem] o
                            check (fun th -> can (find_term ((=) `heads_map_mem`)) (concl th))) THEN SIMP_TAC[];
                          STRIP_TAC THEN X_GEN_TAC `i':num` THEN DISCH_TAC THEN
                          FIRST_ASSUM (MP_TAC o REWRITE_RULE[heads_map_mem] o
                            check (fun th -> can (find_term ((=) `heads_map_mem`)) (concl th))) THEN
                          SUBGOAL_THEN `val (u64map_probe_at (word_sub heads_cap (word 1))
                                          (word_and (tcalc_u64map_hash key_g) (word_sub heads_cap (word 1))) i') < val (heads_cap:int64)`
                            ASSUME_TAC THENL [MATCH_MP_TAC VAL_U64MAP_PROBE_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                          ASM_SIMP_TAC[]
                        ];
                        SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word 32) =
                                      word_sub stackpointer (word 112)` SUBST1_TAC THENL
                        [CONV_TAC WORD_RULE; ASM_REWRITE_TAC[] THEN REWRITE_TAC (stack_frame_rews `368`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC];
                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                        ASM_REWRITE_TAC[] THEN
                        SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word 32) =
                                      word_sub stackpointer (word 112)` (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL
                        [CONV_TAC WORD_RULE; ALL_TAC] THEN
                        DG_PRESERVE_MEM_TAC
                      ]
                    ]
                  ];
                  (* b3a -> b51: move bucket_idx/head_open/is_any/expected into regs *)
                  ASM_CASES_TAC `(g_kind:num->int32) i = word 2` THENL [
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[guards_mem; LET_DEF; LET_END_DEF] o
                      check (fun th -> can (find_term ((=) `guards_mem`)) (concl th))) THEN
                    FIRST_ASSUM (fun th ->
                      if is_forall (concl th) && can (find_term ((=) `g_kind:num->int32`)) (concl th)
                      then STRIP_ASSUME_TAC (MP (SPEC `i:num` th) (ASSUME `i < val (nguards:int64)`))
                      else fail()) THEN
                    ABBREV_TAC `gp:int64 = word_add guards (word (32 * i))` THEN
                    ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0xd6)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 214 = pc + 3485`]; ALL_TAC] THEN
                    PREP_DG_LOCAL_SLOTS_TAC THEN
                    X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (1--6) THEN
                    DG_RESOLVE_CONST_RIP_TAC THEN
                    X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC [7] THEN
                    NORM_STACK_ASSUMS_TAC THEN
                    ENSURES_FINAL_STATE_TAC THEN
                    TRY (UNABBREV_TAC "expected_g") THEN
                    ASM_REWRITE_TAC[WORD_ZX_0; WORD_SUBWORD_ZX32; WORD_SUBWORD_0_32; WORD_ZX_32_64_32] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (FIRST_X_ASSUM (fun th ->
                           if is_eq (concl th) && rhs (concl th) = `dyn_bk:int32` &&
                              can (find_term ((=) `head_is_concrete`)) (lhs (concl th))
                           then SUBST1_TAC (SYM th) else fail()) THEN
                         COND_CASES_TAC THEN
                         REWRITE_TAC[WORD_ZX_0; WORD_SUBWORD_ZX32; WORD_SUBWORD_0_32; WORD_ZX_32_64_32] THEN NO_TAC) THEN
                    DG_PRESERVE_MEM_TAC;
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[guards_mem; LET_DEF; LET_END_DEF] o
                      check (fun th -> can (find_term ((=) `guards_mem`)) (concl th))) THEN
                    FIRST_ASSUM (fun th ->
                      if is_forall (concl th) && can (find_term ((=) `g_kind:num->int32`)) (concl th)
                      then STRIP_ASSUME_TAC (MP (SPEC `i:num` th) (ASSUME `i < val (nguards:int64)`))
                      else fail()) THEN
                    ABBREV_TAC `gp:int64 = word_add guards (word (32 * i))` THEN
                    ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0xd6)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 214 = pc + 3485`]; ALL_TAC] THEN
                    PREP_DG_LOCAL_SLOTS_TAC THEN
                    X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (1--6) THEN
                    DG_RESOLVE_CONST_RIP_TAC THEN
                    NORM_STACK_ASSUMS_TAC THEN
                    ENSURES_FINAL_STATE_TAC THEN
                    TRY (UNABBREV_TAC "expected_g") THEN
                    ASM_REWRITE_TAC[WORD_ZX_0; WORD_SUBWORD_ZX32; WORD_SUBWORD_0_32; WORD_ZX_32_64_32] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (FIRST_X_ASSUM (fun th ->
                           if is_eq (concl th) && rhs (concl th) = `dyn_bk:int32` &&
                              can (find_term ((=) `head_is_concrete`)) (lhs (concl th))
                           then SUBST1_TAC (SYM th) else fail()) THEN
                         COND_CASES_TAC THEN
                         REWRITE_TAC[WORD_ZX_0; WORD_SUBWORD_ZX32; WORD_SUBWORD_0_32; WORD_ZX_32_64_32] THEN NO_TAC) THEN
                    DG_PRESERVE_MEM_TAC
                  ]
                ];
                (* Static bucket: b18 -> b1e..b24 -> b51 *)
                SUBGOAL_THEN `bk_idx_g:int32 = (g_bk:num->int32) i /\ ho_g:int32 = (g_ho:num->int32) i` STRIP_ASSUME_TAC THENL
                [MAP_EVERY EXPAND_TAC ["bk_idx_g"; "ho_g"] THEN REWRITE_TAC[ASSUME `~((g_ho:num->int32) i = word 2)`]; ALL_TAC] THEN
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[guards_mem; LET_DEF; LET_END_DEF] o
                  check (fun th -> can (find_term ((=) `guards_mem`)) (concl th))) THEN
                FIRST_ASSUM (fun th ->
                  if is_forall (concl th) && can (find_term ((=) `g_ho:num->int32`)) (concl th)
                  then STRIP_ASSUME_TAC (MP (SPEC `i:num` th) (ASSUME `i < val (nguards:int64)`))
                  else fail()) THEN
                ABBREV_TAC `gp:int64 = word_add guards (word (32 * i))` THEN
                ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0xb4)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 180 = pc + 3451`]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (3--5) THEN
                DG_LOCAL_FINISH_TAC
              ]
            ];
            (* At pc + 0xdb4: sub $16,%rsp; push is_any; CALL guard_count; add $16,%rsp; jmp 0xe1e *)
            ENSURES_SEQUENCE_TAC `pc + 0xdca`
             `\s. read RSP s = word_sub stackpointer (word 88) /\
                  read RBX s = vm /\ read R12 s = guards /\ read R13 s = nguards /\
                  read R14 s = out_fail /\ read R15 s = word i /\
                  read RAX s = FST gcres /\
                  read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                  read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
                  read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND (SND (SND (SND gcres))))) /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 168))) s = FST (SND gcres) /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND (SND (SND gcres))) /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                  read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                  read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                             kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                  trail_mem trail (val ntrail) trail_slot trail_old s /\
                  seen_mem seen nnodes (FST (SND (SND gcres))) s /\
                  pairs_mem pairs mask (FST (SND (SND (SND (SND gcres)))))
                                       (FST (SND (SND (SND (SND (SND gcres)))))) s /\
                  sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                 trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                  slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                  bucket_mem bk nbuckets bk_first s /\
                  guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                  heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s` THEN
            CONJ_TAC THENL [
              ENSURES_SEQUENCE_TAC `pc + 0xb18`
               `\s. read RSP s = word_sub stackpointer (word 96) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0xdca) /\
                    read (memory :> bytes32 (word_add (word_sub stackpointer (word 96)) (word 8))) s = is_any_g /\
                    read RDI s = vm /\ read RSI s = word_zx (bk_idx_g:int32) /\
                    read EDX s = ho_g /\ read ECX s = g_space i /\
                    read R8D s = g_a i /\ read R9 s = expected_g /\
                    read RBX s = vm /\ read R12 s = guards /\ read R13 s = nguards /\
                    read R14 s = out_fail /\ read R15 s = word i /\
                    read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                    read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                    read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                    read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
                    read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                    read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                    read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                    read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                    vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                               kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                    trail_mem trail (val ntrail) trail_slot trail_old s /\
                    seen_mem seen nnodes seen_fn s /\
                    pairs_mem pairs mask pkey_fn pgen_fn s /\
                    sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                   trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                    slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                    bucket_mem bk nbuckets bk_first s /\
                    guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                    heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
                UNPACK_DG_NONOVERLAP_TAC THEN
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[guards_mem; LET_DEF; LET_END_DEF] o
                  check (fun th -> can (find_term ((=) `guards_mem`)) (concl th))) THEN
                FIRST_ASSUM (fun th ->
                  if is_forall (concl th) && can (find_term ((=) `g_space:num->int32`)) (concl th)
                  then STRIP_ASSUME_TAC (MP (SPEC `i:num` th) (ASSUME `i < val (nguards:int64)`))
                  else fail()) THEN
                ABBREV_TAC `gp:int64 = word_add guards (word (32 * i))` THEN
                SUBGOAL_THEN `nonoverlapping (word_sub (stackpointer:int64) (word 368), 368) (gp:int64, 32)` ASSUME_TAC THENL
                [EXPAND_TAC "gp" THEN MATCH_MP_TAC NONOVERLAPPING_SUBRANGE_ELEM THEN
                 EXISTS_TAC `val (nguards:int64)` THEN
                 REPEAT CONJ_TAC THENL
                 [NONOVERLAPPING_TAC; SAFE_ARITH_TAC; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
                 ALL_TAC] THEN
                ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0xed)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 237 = pc + 3508`]; ALL_TAC] THEN
                X86_STEP_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXEC 1 THEN
                X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (2--5) THEN
                X86_STEP_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXEC 6 THEN
                SUBGOAL_THEN `word_add (word_sub (stackpointer:int64) (word 96)) (word 8) =
                              word_sub stackpointer (word 88)` SUBST1_TAC THENL
                [CONV_TAC WORD_RULE; DG_LOCAL_FINISH_TAC];
                (* Compositional CALL to TCALC_X86_GUARD_COUNT_CORRECT *)
                MP_TAC (SPECL
                  [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                   `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
                   `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
                   `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
                   `capwork:int64`; `mask:int64`; `nds:num`; `nws:num`;
                   `nslots:num`; `nbuckets:num`;
                   `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                   `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                   `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                   `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                   `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                   `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
                   `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`;
                   `deref_d:(int64->int32)->(int64->int32)->int32->num`;
                   `acyc_d:(int64->int32)->(int64->int32)->num->num`;
                   `same_d:(int64->int32)->(int64->int32)->int32->int32->num`;
                   `watch_d:(int64->int32)->(int64->int32)->num->num`;
                   `fuel_en:int32`; `usteps:int32->int32->num`; `same_steps:int32->int32->num`;
                   `(gc_steps:int32->int32->int32->int32->num) bk_idx_g ho_g ((g_space:num->int32) i) ((g_a:num->int32) i)`;
                   `bk_idx_g:int32`; `ho_g:int32`; `(g_space:num->int32) i`; `(g_a:num->int32) i`;
                   `expected_g:int64`; `is_any_g:int32`;
                   `bind_fn:int64->int32`; `env_fn:int64->int32`; `ntrail:int64`; `sep_mark:int32`; `trail_slot:num->int32`; `trail_old:num->int32`;
                   `seengen:int32`; `seen_fn:int32->int32`; `pairgen:int32`;
                   `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`;
                   `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0xdca):int64`]
                  TCALC_X86_GUARD_COUNT_CORRECT) THEN
                REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                ANTS_TAC THENL [
                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[dg_nonoverlap; LET_DEF; LET_END_DEF] o
                    check (fun th -> can (find_term ((=) `dg_nonoverlap`)) (concl th))) THEN
                  FIRST_ASSUM (MP_TAC o REWRITE_RULE[eval_one_guard_halts; LET_DEF; LET_END_DEF] o
                    check (fun th -> can (find_term ((=) `eval_one_guard_halts`)) (concl th))) THEN
                  ASM_REWRITE_TAC[] THEN SIMP_TAC[];
                  DISCH_THEN (fun th -> ASSUM_LIST (fun asl ->
                    let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
                    MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE abbs th)))) THEN
                  UNPACK_DG_NONOVERLAP_TAC THEN
                  REPEAT CONJ_TAC THENL [
                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                    SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 96)) (word 272) =
                                  word_sub stackpointer (word 368)` SUBST1_TAC THENL
                    [CONV_TAC WORD_RULE; REWRITE_TAC (stack_frame_rews `368`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC];
                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                    SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 96)) (word 272) =
                                  word_sub stackpointer (word 368)` (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL
                    [CONV_TAC WORD_RULE; ALL_TAC] THEN
                    ASM_REWRITE_TAC[] THEN DG_PRESERVE_MEM_TAC
                  ]
                ]
              ];
              (* add $16, %rsp; jmp 0xe1e *)
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
              ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x103)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 259 = pc + 3530`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXEC (1--2) THEN
              ASSUM_LIST (fun asl ->
                let abbs = filter (fun a ->
                  is_eq (concl a) && is_var (rhs (concl a)) &&
                  can (find_term (fun t -> is_var t && fst (dest_var t) = "gcres")) (lhs (concl a))) asl in
                RULE_ASSUM_TAC (fun th ->
                  if mem th abbs then th else REWRITE_RULE abbs th)) THEN
              DG_LOCAL_FINISH_TAC
            ]
          ];
          finish_check_res_tac `g_rc:int64`
        ];
        (* Case 4: G_LESS (7) or G_LE (8) *)
        ASM_CASES_TAC `(g_kind:num->int32) i = word 7 \/ g_kind i = word 8` THENL [
          (* Abbreviate arithmetic eval results for g_a i and g_b i *)
          ABBREV_TAC `next_dg = deref_next kind_fn val_fn bind_fn env_fn capbind capenv` THEN
          ABBREV_TAC `plus_a = is_rule_plus kind_fn nargs_fn val_fn plus_sym ((g_a:num->int32) (i:num))` THEN
          ABBREV_TAC `plus_b = is_rule_plus kind_fn nargs_fn val_fn plus_sym ((g_b:num->int32) (i:num))` THEN
          ABBREV_TAC `(ok_a:bool) = (if plus_a
                             then (kind_fn:int32->byte) (deref_at next_dg ((argv_fn:int32->int32) ((args_fn:int32->int32) ((g_a:num->int32) (i:num)))) ((deref_d:(int64->int32)->(int64->int32)->int32->num) bind_fn env_fn (argv_fn (args_fn (g_a i))))) = word 1 /\
                                  kind_fn (deref_at next_dg (argv_fn (word_add (args_fn (g_a i)) (word 1))) (deref_d bind_fn env_fn (argv_fn (word_add (args_fn (g_a i)) (word 1))))) = word 1 /\
                                  ~i64_add_ovf ((val_fn:int32->int64) (deref_at next_dg (argv_fn (args_fn (g_a i))) (deref_d bind_fn env_fn (argv_fn (args_fn (g_a i))))))
                                               (val_fn (deref_at next_dg (argv_fn (word_add (args_fn (g_a i)) (word 1))) (deref_d bind_fn env_fn (argv_fn (word_add (args_fn (g_a i)) (word 1))))))
                             else kind_fn (deref_at next_dg (g_a i) (deref_d bind_fn env_fn (g_a i))) = word 1)` THEN
          ABBREV_TAC `(ovf_a:bool) = (plus_a /\
                              (kind_fn:int32->byte) (deref_at next_dg ((argv_fn:int32->int32) ((args_fn:int32->int32) ((g_a:num->int32) (i:num)))) ((deref_d:(int64->int32)->(int64->int32)->int32->num) bind_fn env_fn (argv_fn (args_fn (g_a i))))) = word 1 /\
                              kind_fn (deref_at next_dg (argv_fn (word_add (args_fn (g_a i)) (word 1))) (deref_d bind_fn env_fn (argv_fn (word_add (args_fn (g_a i)) (word 1))))) = word 1 /\
                              i64_add_ovf ((val_fn:int32->int64) (deref_at next_dg (argv_fn (args_fn (g_a i))) (deref_d bind_fn env_fn (argv_fn (args_fn (g_a i))))))
                                          (val_fn (deref_at next_dg (argv_fn (word_add (args_fn (g_a i)) (word 1))) (deref_d bind_fn env_fn (argv_fn (word_add (args_fn (g_a i)) (word 1)))))))` THEN
          ABBREV_TAC `rc_a:int64 = if ok_a then word 1 else if ovf_a then word 0xffffffffffffffff else word 0` THEN
          ABBREV_TAC `va:int64 = if plus_a
                                 then word_add ((val_fn:int32->int64) (deref_at next_dg ((argv_fn:int32->int32) ((args_fn:int32->int32) ((g_a:num->int32) (i:num)))) ((deref_d:(int64->int32)->(int64->int32)->int32->num) bind_fn env_fn (argv_fn (args_fn (g_a i))))))
                                               (val_fn (deref_at next_dg (argv_fn (word_add (args_fn (g_a i)) (word 1))) (deref_d bind_fn env_fn (argv_fn (word_add (args_fn (g_a i)) (word 1))))))
                                 else val_fn (deref_at next_dg (g_a i) (deref_d bind_fn env_fn (g_a i)))` THEN
          ABBREV_TAC `(ok_b:bool) = (if plus_b
                             then (kind_fn:int32->byte) (deref_at next_dg ((argv_fn:int32->int32) ((args_fn:int32->int32) ((g_b:num->int32) (i:num)))) ((deref_d:(int64->int32)->(int64->int32)->int32->num) bind_fn env_fn (argv_fn (args_fn (g_b i))))) = word 1 /\
                                  kind_fn (deref_at next_dg (argv_fn (word_add (args_fn (g_b i)) (word 1))) (deref_d bind_fn env_fn (argv_fn (word_add (args_fn (g_b i)) (word 1))))) = word 1 /\
                                  ~i64_add_ovf ((val_fn:int32->int64) (deref_at next_dg (argv_fn (args_fn (g_b i))) (deref_d bind_fn env_fn (argv_fn (args_fn (g_b i))))))
                                               (val_fn (deref_at next_dg (argv_fn (word_add (args_fn (g_b i)) (word 1))) (deref_d bind_fn env_fn (argv_fn (word_add (args_fn (g_b i)) (word 1))))))
                             else kind_fn (deref_at next_dg (g_b i) (deref_d bind_fn env_fn (g_b i))) = word 1)` THEN
          ABBREV_TAC `(ovf_b:bool) = (plus_b /\
                              (kind_fn:int32->byte) (deref_at next_dg ((argv_fn:int32->int32) ((args_fn:int32->int32) ((g_b:num->int32) (i:num)))) ((deref_d:(int64->int32)->(int64->int32)->int32->num) bind_fn env_fn (argv_fn (args_fn (g_b i))))) = word 1 /\
                              kind_fn (deref_at next_dg (argv_fn (word_add (args_fn (g_b i)) (word 1))) (deref_d bind_fn env_fn (argv_fn (word_add (args_fn (g_b i)) (word 1))))) = word 1 /\
                              i64_add_ovf ((val_fn:int32->int64) (deref_at next_dg (argv_fn (args_fn (g_b i))) (deref_d bind_fn env_fn (argv_fn (args_fn (g_b i))))))
                                          (val_fn (deref_at next_dg (argv_fn (word_add (args_fn (g_b i)) (word 1))) (deref_d bind_fn env_fn (argv_fn (word_add (args_fn (g_b i)) (word 1)))))))` THEN
          ABBREV_TAC `rc_b:int64 = if ok_b then word 1 else if ovf_b then word 0xffffffffffffffff else word 0` THEN
          ABBREV_TAC `vb:int64 = if plus_b
                                 then word_add ((val_fn:int32->int64) (deref_at next_dg ((argv_fn:int32->int32) ((args_fn:int32->int32) ((g_b:num->int32) (i:num)))) ((deref_d:(int64->int32)->(int64->int32)->int32->num) bind_fn env_fn (argv_fn (args_fn (g_b i))))))
                                               (val_fn (deref_at next_dg (argv_fn (word_add (args_fn (g_b i)) (word 1))) (deref_d bind_fn env_fn (argv_fn (word_add (args_fn (g_b i)) (word 1))))))
                                 else val_fn (deref_at next_dg (g_b i) (deref_d bind_fn env_fn (g_b i)))` THEN
          ABBREV_TAC `arith_rc:int64 =
            if ~ok_a then rc_a
            else if ~ok_b then rc_b
            else if (g_kind:num->int32) (i:num) = word 7 then
              if ival (va:int64) < ival (vb:int64) then word 1 else word 0
            else
              if ival (va:int64) <= ival (vb:int64) then word 1 else word 0` THEN
          SUBGOAL_THEN `og_res = ((arith_rc:int64), (seengen:int32), (seen_fn:int32->int32), (pairgen:int32), (pkey_fn:int64->int64), (pgen_fn:int64->int32), (fuel:int64))`
            (fun h -> REWRITE_TAC[h; FST; SND]) THENL
          [UNABBREV_TAC "og_res" THEN ONCE_REWRITE_TAC[eval_one_guard_spec] THEN
           PURE_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN
           PURE_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN
           PURE_ASM_REWRITE_TAC[COND_CLAUSES; REFL_CLAUSE; FST; SND] THEN
           MAP_EVERY (TRY o UNABBREV_TAC) ["arith_rc"; "rc_a"; "ovf_a"; "ok_a"; "va"; "rc_b"; "ovf_b"; "ok_b"; "vb"; "plus_a"; "plus_b"; "next_dg"] THEN
           REFL_TAC; ALL_TAC] THEN
          ENSURES_SEQUENCE_TAC `pc + 0xe1e`
            (bbb_pred `arith_rc:int64` `seengen:int32` `seen_fn:int32->int32`
                      `pairgen:int32` `pkey_fn:int64->int64` `pgen_fn:int64->int32` `fuel:int64`) THEN
          CONJ_TAC THENL [
            (* Step 4A: reach pc + 0xddf after CALL eval_arith(vm, g_a i, sp-72) *)
            GHOST_INTRO_TAC `va0:int64` `read (memory :> bytes64 (word_sub stackpointer (word 72)))` THEN
            GHOST_INTRO_TAC `vb0:int64` `read (memory :> bytes64 (word_sub stackpointer (word 64)))` THEN
            ENSURES_SEQUENCE_TAC `pc + 0xddf`
             `\s. read RSP s = word_sub stackpointer (word 72) /\
                  read RBX s = vm /\ read RBP s = word_add guards (word (32 * i)) /\
                  read R12 s = guards /\ read R13 s = nguards /\
                  read R14 s = out_fail /\ read R15 s = word i /\
                  read RAX s = rc_a /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = (if ok_a then va else va0) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = vb0 /\
                  read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                  read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
                  read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                  read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                  read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                             kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                  trail_mem trail (val ntrail) trail_slot trail_old s /\
                  seen_mem seen nnodes seen_fn s /\
                  pairs_mem pairs mask pkey_fn pgen_fn s /\
                  sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                 trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                  slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                  bucket_mem bk nbuckets bk_first s /\
                  guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                  heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s` THEN
            CONJ_TAC THENL [
              ENSURES_SEQUENCE_TAC `pc + 0xa42`
               `\s. read RSP s = word_sub stackpointer (word 80) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0xddf) /\
                    read RDI s = vm /\ read ESI s = g_a i /\
                    read RDX s = word_sub stackpointer (word 72) /\
                    read RBX s = vm /\ read RBP s = word_add guards (word (32 * i)) /\
                    read R12 s = guards /\ read R13 s = nguards /\
                    read R14 s = out_fail /\ read R15 s = word i /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = va0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 64))) s = vb0 /\
                    read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                    read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                    read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                    read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
                    read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                    read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                    read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                    read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                    vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                               kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                    trail_mem trail (val ntrail) trail_slot trail_old s /\
                    seen_mem seen nnodes seen_fn s /\
                    pairs_mem pairs mask pkey_fn pgen_fn s /\
                    sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                   trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                    slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                    bucket_mem bk nbuckets bk_first s /\
                    guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                    heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s` THEN
              CONJ_TAC THENL [
                ASM_CASES_TAC `(g_kind:num->int32) i = word 7` THENL [
                  setup_rbp_tac THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (5--6) THEN
                  DG_RESOLVE_CONST_RIP_TAC THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (7--8) THEN
                  DG_RESOLVE_CONST_RIP_TAC THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (9--10) THEN
                  DG_RESOLVE_CONST_RIP_TAC THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (11--12) THEN
                  DG_RESOLVE_CONST_RIP_TAC THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (13--14) THEN
                  DG_RESOLVE_CONST_RIP_TAC THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (15--16) THEN
                  DG_RESOLVE_CONST_RIP_TAC THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (17--19) THEN
                  X86_STEP_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXEC 20 THEN
                  DG_LOCAL_FINISH_TAC;
                  SUBGOAL_THEN `(g_kind:num->int32) i = word 8` ASSUME_TAC THENL
                  [UNDISCH_TAC `(g_kind:num->int32) i = word 7 \/ g_kind i = word 8` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
                  setup_rbp_tac THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (5--6) THEN
                  DG_RESOLVE_CONST_RIP_TAC THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (7--8) THEN
                  DG_RESOLVE_CONST_RIP_TAC THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (9--10) THEN
                  DG_RESOLVE_CONST_RIP_TAC THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (11--12) THEN
                  DG_RESOLVE_CONST_RIP_TAC THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (13--14) THEN
                  DG_RESOLVE_CONST_RIP_TAC THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (15--16) THEN
                  DG_RESOLVE_CONST_RIP_TAC THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (17--18) THEN
                  DG_RESOLVE_CONST_RIP_TAC THEN
                  X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (19--21) THEN
                  X86_STEP_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXEC 22 THEN
                  DG_LOCAL_FINISH_TAC
                ];
                (* Compositional CALL to TCALC_X86_EVAL_ARITH_CORRECT for g_a i *)
                MP_TAC (SPECL
                  [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                   `capbind:int32`; `capenv:int32`; `plus_sym:int32`;
                   `kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                   `val_fn:int32->int64`; `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                   `(g_a:num->int32) i`;
                   `(deref_d:(int64->int32)->(int64->int32)->int32->num) bind_fn env_fn ((g_a:num->int32) i)`;
                   `(deref_d:(int64->int32)->(int64->int32)->int32->num) bind_fn env_fn ((argv_fn:int32->int32) ((args_fn:int32->int32) ((g_a:num->int32) i)))`;
                   `(deref_d:(int64->int32)->(int64->int32)->int32->num) bind_fn env_fn ((argv_fn:int32->int32) (word_add ((args_fn:int32->int32) ((g_a:num->int32) i)) (word 1)))`;
                   `word_sub (stackpointer:int64) (word 72)`; `va0:int64`;
                   `vm:int64`; `guards:int64`; `nguards:int64`;
                   `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0xddf):int64`]
                  TCALC_X86_EVAL_ARITH_CORRECT) THEN
                REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                ANTS_TAC THENL [
                  MAP_EVERY (TRY o UNABBREV_TAC) ["next_dg"; "plus_a"] THEN
                  UNPACK_DG_NONOVERLAP_TAC THEN
                  SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word 48) =
                                word_sub stackpointer (word 128)` (fun h -> REWRITE_TAC[h]) THENL
                  [CONV_TAC WORD_RULE; ALL_TAC] THEN
                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF; ETA_AX] o
                    check (fun th -> can (find_term ((=) `vm_dag_wf`)) (concl th))) THEN
                  FIRST_ASSUM (fun th ->
                    if can (find_term ((=) `eval_one_guard_halts`)) (concl th)
                    then STRIP_ASSUME_TAC (REWRITE_RULE[eval_one_guard_halts; LET_DEF; LET_END_DEF;
                                                        ASSUME `~((g_kind:num->int32) i = word 0)`;
                                                        ASSUME `~((g_kind:num->int32) i = word 6)`;
                                                        ASSUME `~((g_kind:num->int32) i = word 1 \/ g_kind i = word 2 \/ g_kind i = word 5)`;
                                                        ASSUME `(g_kind:num->int32) i = word 7 \/ g_kind i = word 8`] th)
                    else fail()) THEN
                  ASM_REWRITE_TAC[] THEN
                  SUBGOAL_THEN `40 * val ((g_a:num->int32) i) + 40 <= 40 * nnodes` ASSUME_TAC THENL
                  [SAFE_ARITH_TAC; ALL_TAC] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  TRY (DG_SAFE_NONOVERLAPPING_TAC THEN NO_TAC) THEN
                  TRY (DISCH_TAC THEN
                       TRY (SUBGOAL_THEN `val ((args_fn:int32->int32) ((g_a:num->int32) i)) + 2 <= nargv /\
                                          4 * val (args_fn (g_a i)) + 8 <= 4 * nargv /\
                                          val ((argv_fn:int32->int32) (args_fn (g_a i))) < nnodes /\
                                          val (argv_fn (word_add (args_fn (g_a i)) (word 1))) < nnodes`
                              STRIP_ASSUME_TAC THENL
                            [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[is_rule_plus] o
                               check (fun th -> not (is_neg (concl th)) && can (find_term ((=) `is_rule_plus`)) (concl th))) THEN
                             SUBGOAL_THEN `val ((args_fn:int32->int32) ((g_a:num->int32) i)) + val ((nargs_fn:int32->int32) (g_a i)) <= nargv /\
                                           (!k. k < val (nargs_fn (g_a i)) ==> val ((argv_fn:int32->int32) (word_add (args_fn (g_a i)) (word k))) < nnodes)`
                               MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
                             ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32; ARITH_RULE `2 MOD 2 EXP 32 = 2`] THEN
                             STRIP_TAC THEN
                             REPEAT CONJ_TAC THENL
                             [SAFE_ARITH_TAC; SAFE_ARITH_TAC;
                              FIRST_X_ASSUM (MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[WORD_ADD_0; ARITH_RULE `0 < 2`];
                              FIRST_X_ASSUM (MP_TAC o SPEC `1`) THEN ASM_REWRITE_TAC[ARITH_RULE `1 < 2`]]; ALL_TAC]) THEN
                       REPEAT CONJ_TAC THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
                       TRY (DG_SAFE_NONOVERLAPPING_TAC THEN NO_TAC) THEN
                       TRY (DG_DEREF_NONOVERLAP_TAC THEN NO_TAC) THEN
                       TRY (X_GEN_TAC `i':num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
                            TRY (DISCH_THEN STRIP_ASSUME_TAC THEN DG_DEREF_NONOVERLAP_TAC THEN NO_TAC) THEN
                            TRY (DG_DEREF_NONOVERLAP_TAC THEN NO_TAC) THEN NO_TAC));
                  DISCH_THEN (fun th ->
                    ASSUM_LIST (fun asl ->
                      let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
                      MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE abbs th)))) THEN
                  UNPACK_DG_NONOVERLAP_TAC THEN
                  REPEAT CONJ_TAC THENL [
                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
                    MAP_EVERY (TRY o UNABBREV_TAC) ["next_dg"; "plus_a"] THEN
                    ASM_REWRITE_TAC[] THEN
                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                      check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                    FIRST_ASSUM (MP_TAC o REWRITE_RULE[eval_one_guard_halts; LET_DEF; LET_END_DEF] o
                      check (fun th -> can (find_term ((=) `eval_one_guard_halts`)) (concl th))) THEN
                    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
                    REPEAT CONJ_TAC THEN
                    TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
                    TRY (DISCH_TAC THEN
                         FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF; ETA_AX] o
                           check (fun th -> can (find_term ((=) `vm_dag_wf`)) (concl th))) THEN
                         DISCH_THEN STRIP_ASSUME_TAC THEN
                         TRY (SUBGOAL_THEN `val ((args_fn:int32->int32) ((g_a:num->int32) i)) + 2 <= nargv /\
                                            val (args_fn (g_a i)) < nargv /\
                                            val ((argv_fn:int32->int32) (args_fn (g_a i))) < nnodes /\
                                            val (argv_fn (word_add (args_fn (g_a i)) (word 1))) < nnodes`
                                STRIP_ASSUME_TAC THENL
                              [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[is_rule_plus] o
                                 check (fun th -> not (is_neg (concl th)) && can (find_term ((=) `is_rule_plus`)) (concl th))) THEN
                               SUBGOAL_THEN `val ((args_fn:int32->int32) ((g_a:num->int32) i)) + val ((nargs_fn:int32->int32) (g_a i)) <= nargv /\
                                             (!k. k < val (nargs_fn (g_a i)) ==> val ((argv_fn:int32->int32) (word_add (args_fn (g_a i)) (word k))) < nnodes)`
                                 MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
                               ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32; ARITH_RULE `2 MOD 2 EXP 32 = 2`] THEN
                               STRIP_TAC THEN REPEAT CONJ_TAC THENL
                               [SAFE_ARITH_TAC; SAFE_ARITH_TAC;
                                FIRST_X_ASSUM (MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[WORD_ADD_0; ARITH_RULE `0 < 2`];
                                FIRST_X_ASSUM (MP_TAC o SPEC `1`) THEN ASM_REWRITE_TAC[ARITH_RULE `1 < 2`]]; ALL_TAC]) THEN
                         TRY (SUBGOAL_THEN `val (word_add ((args_fn:int32->int32) ((g_a:num->int32) i)) (word 1):int32) =
                                            val (args_fn (g_a i)) + 1` ASSUME_TAC THENL
                              [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_32] THEN
                               MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC]) THEN
                         REPEAT CONJ_TAC THEN
                         TRY (MATCH_MP_TAC VM_DAG_MEM_IMP_DEREF_CHAIN THEN
                              MAP_EVERY EXISTS_TAC [`argv:int64`; `nnodes:num`; `nargv:num`; `flags_fn:int32->byte`;
                                                    `nargs_fn:int32->int32`; `args_fn:int32->int32`; `argv_fn:int32->int32`] THEN
                              ASM_SIMP_TAC[ETA_AX] THEN NO_TAC) THEN
                         TRY (SUBGOAL_THEN `word_add (word_add (argv:int64) (word (4 * val ((args_fn:int32->int32) ((g_a:num->int32) i))))) (word 4) =
                                            word_add argv (word (4 * val (word_add (args_fn (g_a i)) (word 1))))`
                                SUBST1_TAC THENL
                              [ASM_REWRITE_TAC[WORD_4_MUL_ADD; MULT_CLAUSES];
                               FIRST_ASSUM (fun th ->
                                 if is_forall (concl th) && can (find_term ((=) `argv_fn:int32->int32`)) (concl th)
                                 then MATCH_MP_TAC (SPEC `word_add ((args_fn:int32->int32) ((g_a:num->int32) i)) (word 1):int32` th)
                                 else fail()) THEN SAFE_ARITH_TAC] THEN NO_TAC) THEN
                         ASM_SIMP_TAC[LE_REFL; WORD_4_MUL_ADD; WORD_ADD_ASSOC]);
                    SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word 48) =
                                  word_sub stackpointer (word 128)` SUBST1_TAC THENL
                    [CONV_TAC WORD_RULE; REWRITE_TAC (stack_frame_rews `368`) THEN TRY COND_CASES_TAC THEN SAFE_SUBSUMED_MAYCHANGE_TAC];
                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                    SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word 48) =
                                  word_sub stackpointer (word 128)` (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL
                    [CONV_TAC WORD_RULE; ALL_TAC] THEN
                    ASM_REWRITE_TAC[] THEN DG_PRESERVE_MEM_TAC
                  ]
                ]
              ];
              (* Branch on ok_a at pc + 0xddf *)
              ASM_CASES_TAC `ok_a:bool` THENL [
                (* ok_a = T: call eval_arith(vm, g_b i, sp-64) -> pc + 0xdf4 *)
                SUBGOAL_THEN `rc_a:int64 = word 1` ASSUME_TAC THENL
                [UNABBREV_TAC "rc_a" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                ENSURES_SEQUENCE_TAC `pc + 0xdf4`
                 `\s. read RSP s = word_sub stackpointer (word 72) /\
                      read RBX s = vm /\ read RBP s = word_add guards (word (32 * i)) /\
                      read R12 s = guards /\ read R13 s = nguards /\
                      read R14 s = out_fail /\ read R15 s = word i /\
                      read RAX s = rc_b /\
                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = va /\
                      read (memory :> bytes64 (word_sub stackpointer (word 64))) s = (if ok_b then vb else vb0) /\
                      read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                      read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                      read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                      read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                      read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                      read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                      read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
                      read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                      read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                      read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                      read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                      read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                      read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                      read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                      read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                      read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                      vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                 kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                      trail_mem trail (val ntrail) trail_slot trail_old s /\
                      seen_mem seen nnodes seen_fn s /\
                      pairs_mem pairs mask pkey_fn pgen_fn s /\
                      sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                     trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                      slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                      bucket_mem bk nbuckets bk_first s /\
                      guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                      heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s` THEN
                CONJ_TAC THENL [
                  ENSURES_SEQUENCE_TAC `pc + 0xa42`
                   `\s. read RSP s = word_sub stackpointer (word 80) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0xdf4) /\
                        read RDI s = vm /\ read ESI s = g_b i /\
                        read RDX s = word_sub stackpointer (word 64) /\
                        read RBX s = vm /\ read RBP s = word_add guards (word (32 * i)) /\
                        read R12 s = guards /\ read R13 s = nguards /\
                        read R14 s = out_fail /\ read R15 s = word i /\
                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = va /\
                        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = vb0 /\
                        read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                        read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                        read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
                        read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                        read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                        read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                        read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                        read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                   kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                        trail_mem trail (val ntrail) trail_slot trail_old s /\
                        seen_mem seen nnodes seen_fn s /\
                        pairs_mem pairs mask pkey_fn pgen_fn s /\
                        sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                       trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                        slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                        bucket_mem bk nbuckets bk_first s /\
                        guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                        heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
                    UNPACK_DG_NONOVERLAP_TAC THEN
                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[guards_mem; LET_DEF; LET_END_DEF] o
                      check (fun th -> can (find_term ((=) `guards_mem`)) (concl th))) THEN
                    FIRST_ASSUM (fun th ->
                      if is_forall (concl th) && can (find_term ((=) `g_b:num->int32`)) (concl th)
                      then STRIP_ASSUME_TAC (MP (SPEC `i:num` th) (ASSUME `i < val (nguards:int64)`))
                      else fail()) THEN
                    ABBREV_TAC `gp:int64 = word_add guards (word (32 * i))` THEN
                    ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x118)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 280 = pc + 3551`]; ALL_TAC] THEN
                    SUBGOAL_THEN `~(ival (word 1:int64) <= &0)` ASSUME_TAC THENL
                    [REWRITE_TAC[ival; VAL_WORD_1; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0; TEST64_JLE_EQ] THEN
                    X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (3--5) THEN
                    X86_STEP_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXEC 6 THEN
                    DG_LOCAL_FINISH_TAC;
                    (* Compositional CALL to TCALC_X86_EVAL_ARITH_CORRECT for g_b i *)
                    MP_TAC (SPECL
                      [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                       `capbind:int32`; `capenv:int32`; `plus_sym:int32`;
                       `kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                       `val_fn:int32->int64`; `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                       `(g_b:num->int32) i`;
                       `(deref_d:(int64->int32)->(int64->int32)->int32->num) bind_fn env_fn ((g_b:num->int32) i)`;
                       `(deref_d:(int64->int32)->(int64->int32)->int32->num) bind_fn env_fn ((argv_fn:int32->int32) ((args_fn:int32->int32) ((g_b:num->int32) i)))`;
                       `(deref_d:(int64->int32)->(int64->int32)->int32->num) bind_fn env_fn ((argv_fn:int32->int32) (word_add ((args_fn:int32->int32) ((g_b:num->int32) i)) (word 1)))`;
                       `word_sub (stackpointer:int64) (word 64)`; `vb0:int64`;
                       `vm:int64`; `guards:int64`; `nguards:int64`;
                       `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0xdf4):int64`]
                      TCALC_X86_EVAL_ARITH_CORRECT) THEN
                    REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                    ANTS_TAC THENL [
                      MAP_EVERY (TRY o UNABBREV_TAC) ["next_dg"; "plus_b"] THEN
                      UNPACK_DG_NONOVERLAP_TAC THEN
                      SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word 48) =
                                    word_sub stackpointer (word 128)` (fun h -> REWRITE_TAC[h]) THENL
                      [CONV_TAC WORD_RULE; ALL_TAC] THEN
                      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF; ETA_AX] o
                        check (fun th -> can (find_term ((=) `vm_dag_wf`)) (concl th))) THEN
                      FIRST_ASSUM (fun th ->
                        if can (find_term ((=) `eval_one_guard_halts`)) (concl th)
                        then STRIP_ASSUME_TAC (REWRITE_RULE[eval_one_guard_halts; LET_DEF; LET_END_DEF;
                                                            ASSUME `~((g_kind:num->int32) i = word 0)`;
                                                            ASSUME `~((g_kind:num->int32) i = word 6)`;
                                                            ASSUME `~((g_kind:num->int32) i = word 1 \/ g_kind i = word 2 \/ g_kind i = word 5)`;
                                                            ASSUME `(g_kind:num->int32) i = word 7 \/ g_kind i = word 8`] th)
                        else fail()) THEN
                      ASM_REWRITE_TAC[] THEN
                      SUBGOAL_THEN `40 * val ((g_b:num->int32) i) + 40 <= 40 * nnodes` ASSUME_TAC THENL
                      [SAFE_ARITH_TAC; ALL_TAC] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
                      TRY (DG_SAFE_NONOVERLAPPING_TAC THEN NO_TAC) THEN
                      TRY (DISCH_TAC THEN
                           TRY (SUBGOAL_THEN `val ((args_fn:int32->int32) ((g_b:num->int32) i)) + 2 <= nargv /\
                                              4 * val (args_fn (g_b i)) + 8 <= 4 * nargv /\
                                              val ((argv_fn:int32->int32) (args_fn (g_b i))) < nnodes /\
                                              val (argv_fn (word_add (args_fn (g_b i)) (word 1))) < nnodes`
                                  STRIP_ASSUME_TAC THENL
                                [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[is_rule_plus] o
                                   check (fun th -> not (is_neg (concl th)) && can (find_term ((=) `is_rule_plus`)) (concl th))) THEN
                                 SUBGOAL_THEN `val ((args_fn:int32->int32) ((g_b:num->int32) i)) + val ((nargs_fn:int32->int32) (g_b i)) <= nargv /\
                                               (!k. k < val (nargs_fn (g_b i)) ==> val ((argv_fn:int32->int32) (word_add (args_fn (g_b i)) (word k))) < nnodes)`
                                   MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
                                 ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32; ARITH_RULE `2 MOD 2 EXP 32 = 2`] THEN
                                 STRIP_TAC THEN
                                 REPEAT CONJ_TAC THENL
                                 [SAFE_ARITH_TAC; SAFE_ARITH_TAC;
                                  FIRST_X_ASSUM (MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[WORD_ADD_0; ARITH_RULE `0 < 2`];
                                  FIRST_X_ASSUM (MP_TAC o SPEC `1`) THEN ASM_REWRITE_TAC[ARITH_RULE `1 < 2`]]; ALL_TAC]) THEN
                           REPEAT CONJ_TAC THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
                           TRY (DG_SAFE_NONOVERLAPPING_TAC THEN NO_TAC) THEN
                           TRY (DG_DEREF_NONOVERLAP_TAC THEN NO_TAC) THEN
                           TRY (X_GEN_TAC `i':num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
                                TRY (DISCH_THEN STRIP_ASSUME_TAC THEN DG_DEREF_NONOVERLAP_TAC THEN NO_TAC) THEN
                                TRY (DG_DEREF_NONOVERLAP_TAC THEN NO_TAC) THEN NO_TAC));
                      DISCH_THEN (fun th ->
                        ASSUM_LIST (fun asl ->
                          let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
                          MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE abbs th)))) THEN
                      UNPACK_DG_NONOVERLAP_TAC THEN
                      REPEAT CONJ_TAC THENL [
                        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
                        MAP_EVERY (TRY o UNABBREV_TAC) ["next_dg"; "plus_b"] THEN
                        ASM_REWRITE_TAC[] THEN
                        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                          check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                        FIRST_ASSUM (MP_TAC o REWRITE_RULE[eval_one_guard_halts; LET_DEF; LET_END_DEF] o
                          check (fun th -> can (find_term ((=) `eval_one_guard_halts`)) (concl th))) THEN
                        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
                        REPEAT CONJ_TAC THEN
                        TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
                        TRY (DISCH_TAC THEN
                             FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF; ETA_AX] o
                               check (fun th -> can (find_term ((=) `vm_dag_wf`)) (concl th))) THEN
                             DISCH_THEN STRIP_ASSUME_TAC THEN
                             TRY (SUBGOAL_THEN `val ((args_fn:int32->int32) ((g_b:num->int32) i)) + 2 <= nargv /\
                                                val (args_fn (g_b i)) < nargv /\
                                                val ((argv_fn:int32->int32) (args_fn (g_b i))) < nnodes /\
                                                val (argv_fn (word_add (args_fn (g_b i)) (word 1))) < nnodes`
                                    STRIP_ASSUME_TAC THENL
                                  [FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[is_rule_plus] o
                                     check (fun th -> not (is_neg (concl th)) && can (find_term ((=) `is_rule_plus`)) (concl th))) THEN
                                   SUBGOAL_THEN `val ((args_fn:int32->int32) ((g_b:num->int32) i)) + val ((nargs_fn:int32->int32) (g_b i)) <= nargv /\
                                                 (!k. k < val (nargs_fn (g_b i)) ==> val ((argv_fn:int32->int32) (word_add (args_fn (g_b i)) (word k))) < nnodes)`
                                     MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
                                   ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32; ARITH_RULE `2 MOD 2 EXP 32 = 2`] THEN
                                   STRIP_TAC THEN REPEAT CONJ_TAC THENL
                                   [SAFE_ARITH_TAC; SAFE_ARITH_TAC;
                                    FIRST_X_ASSUM (MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[WORD_ADD_0; ARITH_RULE `0 < 2`];
                                    FIRST_X_ASSUM (MP_TAC o SPEC `1`) THEN ASM_REWRITE_TAC[ARITH_RULE `1 < 2`]]; ALL_TAC]) THEN
                             TRY (SUBGOAL_THEN `val (word_add ((args_fn:int32->int32) ((g_b:num->int32) i)) (word 1):int32) =
                                                val (args_fn (g_b i)) + 1` ASSUME_TAC THENL
                                  [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_32] THEN
                                   MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC]) THEN
                             REPEAT CONJ_TAC THEN
                             TRY (MATCH_MP_TAC VM_DAG_MEM_IMP_DEREF_CHAIN THEN
                                  MAP_EVERY EXISTS_TAC [`argv:int64`; `nnodes:num`; `nargv:num`; `flags_fn:int32->byte`;
                                                        `nargs_fn:int32->int32`; `args_fn:int32->int32`; `argv_fn:int32->int32`] THEN
                                  ASM_SIMP_TAC[ETA_AX] THEN NO_TAC) THEN
                             TRY (SUBGOAL_THEN `word_add (word_add (argv:int64) (word (4 * val ((args_fn:int32->int32) ((g_b:num->int32) i))))) (word 4) =
                                                word_add argv (word (4 * val (word_add (args_fn (g_b i)) (word 1))))`
                                    SUBST1_TAC THENL
                                  [ASM_REWRITE_TAC[WORD_4_MUL_ADD; MULT_CLAUSES];
                                   FIRST_ASSUM (fun th ->
                                     if is_forall (concl th) && can (find_term ((=) `argv_fn:int32->int32`)) (concl th)
                                     then MATCH_MP_TAC (SPEC `word_add ((args_fn:int32->int32) ((g_b:num->int32) i)) (word 1):int32` th)
                                     else fail()) THEN SAFE_ARITH_TAC] THEN NO_TAC) THEN
                             ASM_SIMP_TAC[LE_REFL; WORD_4_MUL_ADD; WORD_ADD_ASSOC]);
                        SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word 48) =
                                      word_sub stackpointer (word 128)` SUBST1_TAC THENL
                        [CONV_TAC WORD_RULE; REWRITE_TAC (stack_frame_rews `368`) THEN TRY COND_CASES_TAC THEN SAFE_SUBSUMED_MAYCHANGE_TAC];
                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                        SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word 48) =
                                      word_sub stackpointer (word 128)` (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL
                        [CONV_TAC WORD_RULE; ALL_TAC] THEN
                        ASM_REWRITE_TAC[] THEN DG_PRESERVE_MEM_TAC
                      ]
                    ]
                  ];
                  (* At pc + 0xdf4: branch on ok_b, then setl (kind=7) vs setle (kind=8) *)
                  ASM_CASES_TAC `ok_b:bool` THENL [
                    SUBGOAL_THEN `rc_b:int64 = word 1` ASSUME_TAC THENL
                    [UNABBREV_TAC "rc_b" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                    SUBGOAL_THEN `~(ival (word 1:int64) <= &0)` ASSUME_TAC THENL
                    [REWRITE_TAC[ival; VAL_WORD_1; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC; ALL_TAC] THEN
                    ASM_CASES_TAC `(g_kind:num->int32) i = word 7` THENL [
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
                      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[guards_mem; LET_DEF; LET_END_DEF] o
                        check (fun th -> can (find_term ((=) `guards_mem`)) (concl th))) THEN
                      FIRST_ASSUM (fun th ->
                        if is_forall (concl th) && can (find_term ((=) `g_kind:num->int32`)) (concl th)
                        then STRIP_ASSUME_TAC (MP (SPEC `i:num` th) (ASSUME `i < val (nguards:int64)`))
                        else fail()) THEN
                      ABBREV_TAC `gp:int64 = word_add guards (word (32 * i))` THEN
                      ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x12d)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 301 = pc + 3572`]; ALL_TAC] THEN
                      PREP_DG_LOCAL_SLOTS_TAC THEN
                      X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0; TEST64_JLE_EQ] THEN
                      X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (3--6) THEN
                      DG_RESOLVE_CONST_RIP_TAC THEN
                      X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (7--10) THEN
                      NORM_STACK_ASSUMS_TAC THEN
                      ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "arith_rc" THEN
                      ASM_REWRITE_TAC[CMP64_SETL_ZBL] THEN DG_PRESERVE_MEM_TAC;
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
                      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[guards_mem; LET_DEF; LET_END_DEF] o
                        check (fun th -> can (find_term ((=) `guards_mem`)) (concl th))) THEN
                      FIRST_ASSUM (fun th ->
                        if is_forall (concl th) && can (find_term ((=) `g_kind:num->int32`)) (concl th)
                        then STRIP_ASSUME_TAC (MP (SPEC `i:num` th) (ASSUME `i < val (nguards:int64)`))
                        else fail()) THEN
                      ABBREV_TAC `gp:int64 = word_add guards (word (32 * i))` THEN
                      ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x12d)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 301 = pc + 3572`]; ALL_TAC] THEN
                      PREP_DG_LOCAL_SLOTS_TAC THEN
                      X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0; TEST64_JLE_EQ] THEN
                      X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (3--6) THEN
                      DG_RESOLVE_CONST_RIP_TAC THEN
                      X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (7--10) THEN
                      NORM_STACK_ASSUMS_TAC THEN
                      ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "arith_rc" THEN
                      ASM_REWRITE_TAC[CMP64_SETLE_ZBL] THEN DG_PRESERVE_MEM_TAC
                    ];
                    (* ok_b = F -> jle bbb directly with RAX = rc_b (0 or -1) *)
                    SUBGOAL_THEN `ival (rc_b:int64) <= &0` ASSUME_TAC THENL
                    [UNABBREV_TAC "rc_b" THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
                     REWRITE_TAC[ival; VAL_WORD; VAL_WORD_0; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC; ALL_TAC] THEN
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
                    ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x12d)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 301 = pc + 3572`]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0; TEST64_JLE_EQ] THEN
                    ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "arith_rc" THEN
                    ASM_REWRITE_TAC[] THEN DG_PRESERVE_MEM_TAC
                  ]
                ];
                (* ok_a = F -> jle bbb directly with RAX = rc_a (0 or -1) *)
                SUBGOAL_THEN `ival (rc_a:int64) <= &0` ASSUME_TAC THENL
                [UNABBREV_TAC "rc_a" THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
                 REWRITE_TAC[ival; VAL_WORD; VAL_WORD_0; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC; ALL_TAC] THEN
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
                ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x118)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 280 = pc + 3551`]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0; TEST64_JLE_EQ] THEN
                ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "arith_rc" THEN
                ASM_REWRITE_TAC[] THEN DG_PRESERVE_MEM_TAC
              ]
            ];
            finish_check_res_tac `arith_rc:int64`
          ];
          (* Case 5: Other guard kind -> return -7 directly to pc + 0xe32 *)
          RULE_ASSUM_TAC (REWRITE_RULE[DE_MORGAN_THM]) THEN
          SUBGOAL_THEN `ival (word 0xfffffffffffffff9:int64) <= &0` ASSUME_TAC THENL
          [REWRITE_TAC[ival; VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC; ALL_TAC] THEN
          SUBGOAL_THEN `og_res = ((word 0xfffffffffffffff9:int64), (seengen:int32), (seen_fn:int32->int32), (pairgen:int32), (pkey_fn:int64->int64), (pgen_fn:int64->int32), (fuel:int64))`
            (fun h -> REWRITE_TAC[h; FST; SND]) THENL
          [UNABBREV_TAC "og_res" THEN ONCE_REWRITE_TAC[eval_one_guard_spec] THEN
           REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[FST; SND]; ALL_TAC] THEN
          ASM_REWRITE_TAC[FST; SND] THEN
          setup_rbp_tac THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (5--6) THEN
          DG_RESOLVE_CONST_RIP_TAC THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (7--8) THEN
          DG_RESOLVE_CONST_RIP_TAC THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (9--10) THEN
          DG_RESOLVE_CONST_RIP_TAC THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (11--12) THEN
          DG_RESOLVE_CONST_RIP_TAC THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (13--14) THEN
          DG_RESOLVE_CONST_RIP_TAC THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (15--16) THEN
          DG_RESOLVE_CONST_RIP_TAC THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (17--18) THEN
          DG_RESOLVE_CONST_RIP_TAC THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (19--20) THEN
          DG_LOCAL_FINISH_TAC
        ]
      ]
    ]
  ]);;

(* Main loop theorem for .Ldg_loop (0xce4 -> 0xe3a). *)
let TCALC_X86_DECIDE_GUARDS_LOOP = prove
 (`!cnt pc vm nodes argv bind_p env_p trail seen work pairs ds ws watched watched_env sl bk
    heads_key heads_val heads_cap guards nguards out_fail
    nnodes nargv capbind capenv captrail capwork mask nds nws nslots nbuckets
    plus_sym kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    hkeys_fn hvals_fn watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
    deref_d acyc_d same_d watch_d hb_dm fuel_en usteps same_steps gc_steps
    g_kind g_space g_a g_b g_num g_bk g_ho
    bind_fn env_fn ntrail sep_mark trail_slot trail_old
    i fail0 seengen seen_fn pairgen pkey_fn pgen_fn fuel stackpointer.
     i + cnt = val (nguards:int64) /\
     decide_guards_halts_aux cnt
       nnodes nargv nds nws nslots nbuckets
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
       deref_d acyc_d same_d watch_d hb_dm
       watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
       sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
       fuel_en capwork mask usteps same_steps gc_steps
       g_kind g_space g_a g_b g_num g_bk g_ho
       bind_fn env_fn ntrail sep_mark trail_slot trail_old
       i seengen seen_fn pairgen pkey_fn pgen_fn fuel /\
     vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
               bind_fn env_fn argv_fn (deref_d bind_fn env_fn) /\
     val (sep_mark:int32) = val (ntrail:int64) /\
     val (ntrail:int64) <= val (captrail:int64) /\
     val (captrail:int64) < 2 EXP 32 /\
     val (capbind:int32) < 2 EXP 31 /\ val (capenv:int32) < 2 EXP 31 /\
     (!k:int64. val k < val capbind /\ ~(bind_fn k = word 0) ==> val (bind_fn k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(env_fn k = word 0) ==> val (env_fn k) < nnodes) /\
     nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\ nds < 2 EXP 32 /\ nws < 2 EXP 32 /\
     nslots < 2 EXP 32 /\ nbuckets < 2 EXP 32 /\
     4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
     8 * val captrail < 2 EXP 64 /\ 4 * val capwork <= 2 EXP 64 /\
     16 * (val mask + 1) <= 2 EXP 64 /\
     16 * nds <= 2 EXP 64 /\ 8 * nws <= 2 EXP 64 /\
     40 * nslots <= 2 EXP 64 /\ 16 * nbuckets <= 2 EXP 64 /\
     32 * val nguards <= 2 EXP 64 /\
     8 * val heads_cap <= 2 EXP 64 /\
     ~(word_sub stackpointer (word 56) = word 0) /\
     dg_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                   ds ws watched watched_env sl bk
                   heads_key heads_val heads_cap guards nguards out_fail
                   nnodes nargv capbind capenv captrail capwork mask
                   nds nws nslots nbuckets stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0xce4) /\
               read RSP s = word_sub stackpointer (word 72) /\
               read RBX s = vm /\
               read R12 s = guards /\
               read R13 s = nguards /\
               read R14 s = out_fail /\
               read R15 s = word i /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
               read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
               read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
               read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
               read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
               read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               trail_mem trail (val ntrail) trail_slot trail_old s /\
               seen_mem seen nnodes seen_fn s /\
               pairs_mem pairs mask pkey_fn pgen_fn s /\
               sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                              trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s /\
               guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
               heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s)
          (\s. let res = decide_guards_aux cnt
                           kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                           capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
                           deref_d acyc_d same_d watch_d hb_dm
                           watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                           sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                           fuel_en capwork mask usteps same_steps gc_steps
                           g_kind g_space g_a g_b g_num g_bk g_ho
                           bind_fn env_fn ntrail sep_mark trail_slot trail_old
                           i fail0 seengen seen_fn pairgen pkey_fn pgen_fn fuel in
               read RIP s = word (pc + 0xe3a) /\
               read RSP s = word_sub stackpointer (word 72) /\
               read RAX s = FST res /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = FST (SND res)) /\
               read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
               read (memory :> bytes32 (word_add vm (word 168))) s = FST (SND (SND res)) /\
               read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND (SND (SND (SND res)))) /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND (SND (SND (SND (SND res)))))) /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               trail_mem trail (val ntrail) trail_slot trail_old s /\
               seen_mem seen nnodes (FST (SND (SND (SND res)))) s /\
               pairs_mem pairs mask (FST (SND (SND (SND (SND (SND res))))))
                                    (FST (SND (SND (SND (SND (SND (SND res))))))) s /\
               sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                              trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s /\
               guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
               heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s)
          (MAYCHANGE [RSP; RIP; RAX; RBX; RBP; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R15] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes (word_sub stackpointer (word 368), 320);
                      memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8);
                      memory :> bytes (word_add vm (word 112), 8);
                      memory :> bytes (word_add vm (word 144), 8);
                      memory :> bytes (word_add vm (word 168), 4);
                      memory :> bytes (word_add vm (word 172), 4);
                      memory :> bytes (word_add vm (word 220), 4);
                      memory :> bytes (bind_p, 4 * val capbind);
                      memory :> bytes (env_p, 4 * val capenv);
                      memory :> bytes (trail, 8 * val captrail);
                      memory :> bytes (seen, 4 * nnodes);
                      memory :> bytes (work, 4 * val capwork);
                      memory :> bytes (pairs, 16 * (val mask + 1))] ,,
           MAYCHANGE [events])`,
  INDUCT_TAC THENL [
    (* Base case: cnt = 0 (i = val nguards) -> return 1 *)
    REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; decide_guards_aux; LET_DEF; LET_END_DEF; ADD_0; FST; SND] THEN
    STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
    ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x1d)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 29 = pc + 3300`]; ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (1--2) THEN
    SUBGOAL_THEN `val (word i:int64) = val (nguards:int64)` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[WORD_VAL]; ALL_TAC] THEN
    RESOLVE_RIP_TAC[WORD_VAL; CMP64_CF_EQ; LE_REFL] THEN
    X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (3--4) THEN
    DG_LOCAL_FINISH_TAC;
    (* Step case: cnt = SUC cnt' (i < val nguards) *)
    REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; decide_guards_aux; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
    SUBGOAL_THEN `i < val (nguards:int64) /\ i < 2 EXP 64` STRIP_ASSUME_TAC THENL
    [MP_TAC (ISPEC `nguards:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `r = eval_one_guard_spec
                      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                      capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
                      deref_d acyc_d same_d watch_d hb_dm
                      watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                      sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                      fuel_en capwork mask usteps same_steps gc_steps
                      ((g_kind:num->int32) (i:num)) ((g_space:num->int32) i) ((g_a:num->int32) i)
                      ((g_b:num->int32) i) ((g_num:num->int64) i) ((g_bk:num->int32) i) ((g_ho:num->int32) i)
                      bind_fn env_fn ntrail sep_mark trail_slot trail_old
                      seengen seen_fn pairgen pkey_fn pgen_fn fuel` THEN
    ABBREV_TUPLE_TAC "r" ["rc"; "r_sgen"; "r_seen"; "r_pgen"; "r_pkey"; "r_pgarr"; "r_fuel"] THEN
    (* Sequence 1: cmp; jae (not taken) -> pc + 0xced *)
    ENSURES_SEQUENCE_TAC `pc + 0xced`
     `\s. read RSP s = word_sub stackpointer (word 72) /\
          read RBX s = vm /\ read R12 s = guards /\ read R13 s = nguards /\
          read R14 s = out_fail /\ read R15 s = word i /\
          (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
          read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
          read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
          read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
          read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
          read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
          read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
          read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
          read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
          read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
          read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
          read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
          vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                     kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
          trail_mem trail (val ntrail) trail_slot trail_old s /\
          seen_mem seen nnodes seen_fn s /\
          pairs_mem pairs mask pkey_fn pgen_fn s /\
          sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                         trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
          slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
          bucket_mem bk nbuckets bk_first s /\
          guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
          heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
      ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x1d)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 29 = pc + 3300`]; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (1--2) THEN
      SUBGOAL_THEN `val (word i:int64) = i` ASSUME_TAC THENL
      [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
      DG_LOCAL_FINISH_TAC;
      (* Sequence 2: apply TCALC_X86_DECIDE_ONE_GUARD *)
      ENSURES_SEQUENCE_TAC `if ival (rc:int64) <= &0 then pc + 0xe32 else pc + 0xce4`
       `\s. read RSP s = word_sub stackpointer (word 72) /\
            read RBX s = vm /\ read R12 s = guards /\ read R13 s = nguards /\
            read R14 s = out_fail /\ read R15 s = word (if ival rc <= &0 then i else i + 1) /\
            read RAX s = rc /\
            (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
            read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
            read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
            read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
            read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 144))) s = r_fuel /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 168))) s = r_sgen /\
            read (memory :> bytes32 (word_add vm (word 172))) s = r_pgen /\
            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
            read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
            read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
            vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                       kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
            trail_mem trail (val ntrail) trail_slot trail_old s /\
            seen_mem seen nnodes r_seen s /\
            pairs_mem pairs mask r_pkey r_pgarr s /\
            sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                           trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
            slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
            bucket_mem bk nbuckets bk_first s /\
            guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
            heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s` THEN
      CONJ_TAC THENL [
        MP_TAC (SPECL
          [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
           `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
           `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
           `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
           `guards:int64`; `nguards:int64`; `out_fail:int64`;
           `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
           `capwork:int64`; `mask:int64`; `nds:num`; `nws:num`;
           `nslots:num`; `nbuckets:num`;
           `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
           `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
           `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
           `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
           `ws_diseq:int32->int32`; `ws_next:int32->int32`;
           `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
           `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
           `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`;
           `deref_d:(int64->int32)->(int64->int32)->int32->num`;
           `acyc_d:(int64->int32)->(int64->int32)->num->num`;
           `same_d:(int64->int32)->(int64->int32)->int32->int32->num`;
           `watch_d:(int64->int32)->(int64->int32)->num->num`;
           `hb_dm:int32->num`; `fuel_en:int32`;
           `usteps:int32->int32->num`; `same_steps:int32->int32->num`;
           `gc_steps:int32->int32->int32->int32->num`;
           `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
           `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
           `bind_fn:int64->int32`; `env_fn:int64->int32`; `ntrail:int64`; `sep_mark:int32`; `trail_slot:num->int32`; `trail_old:num->int32`;
           `i:num`; `seengen:int32`; `seen_fn:int32->int32`; `pairgen:int32`;
           `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`; `stackpointer:int64`]
          TCALC_X86_DECIDE_ONE_GUARD) THEN
        REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
        ANTS_TAC THENL [
          FIRST_ASSUM (MP_TAC o REWRITE_RULE[decide_guards_halts_aux; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `decide_guards_halts_aux`)) (concl th))) THEN
          ASM_REWRITE_TAC[] THEN SIMP_TAC[];
          DISCH_THEN (fun th -> ASSUM_LIST (fun asl ->
            let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
            MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE abbs th)))) THEN
          UNPACK_DG_NONOVERLAP_TAC THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
            REWRITE_TAC (stack_frame_rews `368`) THEN TRY COND_CASES_TAC THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
            ASM_REWRITE_TAC[] THEN DG_PRESERVE_MEM_TAC
          ]
        ];
        (* Branch on ival rc <= &0 *)
        ASM_CASES_TAC `ival (rc:int64) <= &0` THENL [
          ASM_REWRITE_TAC[FST; SND] THEN
          MP_TAC (SPECL [`pc:num`; `out_fail:int64`; `i:num`; `fail0:int64`; `rc:int64`; `stackpointer:int64`]
                        TCALC_X86_DECIDE_GUARDS_FAIL_EXIT) THEN
          REWRITE_TAC[SOME_FLAGS] THEN
          ANTS_TAC THENL [
            UNPACK_DG_NONOVERLAP_TAC THEN DISCH_TAC THEN
            FIRST_X_ASSUM (fun th ->
              if is_imp (concl th) && can (find_term ((=) `out_fail:int64`)) (concl th) &&
                 can (find_term (fun t -> is_const t && fst (dest_const t) = "nonoverlapping")) (concl th)
              then STRIP_ASSUME_TAC (MP th (ASSUME `~(out_fail:int64 = word 0)`))
              else fail()) THEN
            CONJ_TAC THEN NONOVERLAPPING_TAC;
            DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
            UNPACK_DG_NONOVERLAP_TAC THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
              REWRITE_TAC (stack_frame_rews `368`) THEN TRY COND_CASES_TAC THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              ASM_CASES_TAC `out_fail:int64 = word 0` THENL [
                ASM_REWRITE_TAC[] THEN
                RULE_ASSUM_TAC (fun th ->
                  if concl th = `out_fail:int64 = word 0` then th
                  else REWRITE_RULE[ASSUME `out_fail:int64 = word 0`; MAYCHANGE_BYTES_0; SEQ_ID] th) THEN
                SUBGOAL_THEN `read (memory:(x86state,int64->byte)component) s1 = read memory s0` ASSUME_TAC THENL
                [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
                TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (FIRST [MATCH_MP_TAC VM_DAG_MEM_EQ_MEM; MATCH_MP_TAC TRAIL_MEM_EQ_MEM;
                            MATCH_MP_TAC SEEN_MEM_EQ_MEM; MATCH_MP_TAC PAIRS_MEM_EQ_MEM;
                            MATCH_MP_TAC SEP_ARRAYS_MEM_EQ_MEM; MATCH_MP_TAC SLOT_MEM_EQ_MEM;
                            MATCH_MP_TAC BUCKET_MEM_EQ_MEM; MATCH_MP_TAC GUARDS_MEM_EQ_MEM;
                            MATCH_MP_TAC HEADS_MAP_MEM_EQ_MEM] THEN
                     EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC);
                SUBGOAL_THEN `nonoverlapping (out_fail:int64, 8) (word pc:int64, 4793) /\
                              nonoverlapping (out_fail:int64, 8) (vm:int64, 232) /\
                              nonoverlapping (out_fail:int64, 8) (word_sub (stackpointer:int64) (word 368), 376) /\
                              nonoverlapping (out_fail:int64, 8) (nodes:int64, 40 * nnodes) /\
                              nonoverlapping (out_fail:int64, 8) (argv:int64, 4 * nargv) /\
                              nonoverlapping (out_fail:int64, 8) (bind_p:int64, 4 * val (capbind:int32)) /\
                              nonoverlapping (out_fail:int64, 8) (env_p:int64, 4 * val (capenv:int32)) /\
                              nonoverlapping (out_fail:int64, 8) (trail:int64, 8 * val (captrail:int64)) /\
                              nonoverlapping (out_fail:int64, 8) (seen:int64, 4 * nnodes) /\
                              nonoverlapping (out_fail:int64, 8) (work:int64, 4 * val (capwork:int64)) /\
                              nonoverlapping (out_fail:int64, 8) (pairs:int64, 16 * (val (mask:int64) + 1)) /\
                              nonoverlapping (out_fail:int64, 8) (ds:int64, 16 * nds) /\
                              nonoverlapping (out_fail:int64, 8) (ws:int64, 8 * nws) /\
                              nonoverlapping (out_fail:int64, 8) (watched:int64, 4 * val (capbind:int32)) /\
                              nonoverlapping (out_fail:int64, 8) (watched_env:int64, 4 * val (capenv:int32)) /\
                              nonoverlapping (out_fail:int64, 8) (sl:int64, 40 * nslots) /\
                              nonoverlapping (out_fail:int64, 8) (bk:int64, 16 * nbuckets) /\
                              nonoverlapping (out_fail:int64, 8) (guards:int64, 32 * val (nguards:int64)) /\
                              nonoverlapping (out_fail:int64, 8) (heads_key:int64, 8 * val (heads_cap:int64)) /\
                              nonoverlapping (out_fail:int64, 8) (heads_val:int64, 4 * val (heads_cap:int64))`
                  STRIP_ASSUME_TAC THENL
                [FIRST_X_ASSUM (MP_TAC o check (fun th -> is_imp (concl th) && can (find_term ((=) `out_fail:int64`)) (concl th) && can (find_term (fun t -> is_const t && fst (dest_const t) = "nonoverlapping")) (concl th))) THEN
                 ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
                RULE_ASSUM_TAC (fun th -> if concl th = `~(out_fail:int64 = word 0)` then th else REWRITE_RULE[ASSUME `~(out_fail:int64 = word 0)`] th) THEN
                ASM_REWRITE_TAC[] THEN DG_PRESERVE_MEM_TAC
              ]
            ]
          ];
          (* rc > 0 -> apply IH at cnt, i + 1 *)
          ASM_REWRITE_TAC[] THEN
          FIRST_X_ASSUM (MP_TAC o SPECL
            [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
             `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
             `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
             `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
             `guards:int64`; `nguards:int64`; `out_fail:int64`;
             `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
             `capwork:int64`; `mask:int64`; `nds:num`; `nws:num`;
             `nslots:num`; `nbuckets:num`;
             `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
             `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
             `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
             `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
             `ws_diseq:int32->int32`; `ws_next:int32->int32`;
             `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
             `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
             `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`;
             `deref_d:(int64->int32)->(int64->int32)->int32->num`;
             `acyc_d:(int64->int32)->(int64->int32)->num->num`;
             `same_d:(int64->int32)->(int64->int32)->int32->int32->num`;
             `watch_d:(int64->int32)->(int64->int32)->num->num`;
             `hb_dm:int32->num`; `fuel_en:int32`;
             `usteps:int32->int32->num`; `same_steps:int32->int32->num`;
             `gc_steps:int32->int32->int32->int32->num`;
             `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
             `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
             `bind_fn:int64->int32`; `env_fn:int64->int32`; `ntrail:int64`; `sep_mark:int32`; `trail_slot:num->int32`; `trail_old:num->int32`;
             `i + 1`; `fail0:int64`;
             `r_sgen:int32`; `r_seen:int32->int32`; `r_pgen:int32`;
             `r_pkey:int64->int64`; `r_pgarr:int64->int32`;
             `r_fuel:int64`; `stackpointer:int64`]) THEN
          ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
          ANTS_TAC THENL [
            CONJ_TAC THENL [
              SAFE_ARITH_TAC;
              FIRST_ASSUM (MP_TAC o REWRITE_RULE[decide_guards_halts_aux; LET_DEF; LET_END_DEF] o
                check (fun th -> can (find_term ((=) `decide_guards_halts_aux`)) (concl th))) THEN
              ASM_REWRITE_TAC[] THEN SIMP_TAC[]
            ];
            DISCH_THEN (fun th ->
              MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th) THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
              ])
          ]
        ]
      ]
    ]
  ]);;

(* Main Theorem: Full machine-code correctness of tcalc_x86_decide_guards at pc + 0xcc7. *)
let TCALC_X86_DECIDE_GUARDS_CORRECT = prove
 (`!pc vm nodes argv bind_p env_p trail seen work pairs ds ws watched watched_env sl bk
    heads_key heads_val heads_cap guards nguards out_fail
    nnodes nargv capbind capenv captrail capwork mask nds nws nslots nbuckets
    plus_sym kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    hkeys_fn hvals_fn watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
    deref_d acyc_d same_d watch_d hb_dm fuel_en usteps same_steps gc_steps
    g_kind g_space g_a g_b g_num g_bk g_ho
    bind_fn env_fn ntrail sep_mark trail_slot trail_old
    fail0 seengen seen_fn pairgen pkey_fn pgen_fn fuel stackpointer returnaddress.
     decide_guards_halts
       nnodes nargv nds nws nslots nbuckets
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
       deref_d acyc_d same_d watch_d hb_dm
       watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
       sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
       fuel_en capwork mask usteps same_steps gc_steps
       nguards g_kind g_space g_a g_b g_num g_bk g_ho
       bind_fn env_fn ntrail sep_mark trail_slot trail_old
       seengen seen_fn pairgen pkey_fn pgen_fn fuel /\
     vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
               bind_fn env_fn argv_fn (deref_d bind_fn env_fn) /\
     val (sep_mark:int32) = val (ntrail:int64) /\
     val (ntrail:int64) <= val (captrail:int64) /\
     val (captrail:int64) < 2 EXP 32 /\
     val (capbind:int32) < 2 EXP 31 /\ val (capenv:int32) < 2 EXP 31 /\
     (!k:int64. val k < val capbind /\ ~(bind_fn k = word 0) ==> val (bind_fn k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(env_fn k = word 0) ==> val (env_fn k) < nnodes) /\
     nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\ nds < 2 EXP 32 /\ nws < 2 EXP 32 /\
     nslots < 2 EXP 32 /\ nbuckets < 2 EXP 32 /\
     4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
     8 * val captrail < 2 EXP 64 /\ 4 * val capwork <= 2 EXP 64 /\
     16 * (val mask + 1) <= 2 EXP 64 /\
     16 * nds <= 2 EXP 64 /\ 8 * nws <= 2 EXP 64 /\
     40 * nslots <= 2 EXP 64 /\ 16 * nbuckets <= 2 EXP 64 /\
     32 * val nguards <= 2 EXP 64 /\
     8 * val heads_cap <= 2 EXP 64 /\
     ~(word_sub stackpointer (word 56) = word 0) /\
     dg_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                   ds ws watched watched_env sl bk
                   heads_key heads_val heads_cap guards nguards out_fail
                   nnodes nargv capbind capenv captrail capwork mask
                   nds nws nslots nbuckets stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0xcc7) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RDI s = vm /\
               read RSI s = guards /\
               read RDX s = nguards /\
               read RCX s = out_fail /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
               read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
               read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
               read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
               read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
               read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               trail_mem trail (val ntrail) trail_slot trail_old s /\
               seen_mem seen nnodes seen_fn s /\
               pairs_mem pairs mask pkey_fn pgen_fn s /\
               sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                              trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s /\
               guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
               heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s)
          (\s. let res = decide_guards_spec
                           kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                           capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
                           deref_d acyc_d same_d watch_d hb_dm
                           watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                           sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                           fuel_en capwork mask usteps same_steps gc_steps
                           nguards g_kind g_space g_a g_b g_num g_bk g_ho
                           bind_fn env_fn ntrail sep_mark trail_slot trail_old
                           fail0 seengen seen_fn pairgen pkey_fn pgen_fn fuel in
               read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read RAX s = FST res /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = FST (SND res)) /\
               read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
               read (memory :> bytes32 (word_add vm (word 168))) s = FST (SND (SND res)) /\
               read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND (SND (SND (SND res)))) /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND (SND (SND (SND (SND res)))))) /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               trail_mem trail (val ntrail) trail_slot trail_old s /\
               seen_mem seen nnodes (FST (SND (SND (SND res)))) s /\
               pairs_mem pairs mask (FST (SND (SND (SND (SND (SND res))))))
                                    (FST (SND (SND (SND (SND (SND (SND res))))))) s /\
               sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                              trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s /\
               guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
               heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s)
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes (word_sub stackpointer (word 368), 368);
                      memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8);
                      memory :> bytes (word_add vm (word 112), 8);
                      memory :> bytes (word_add vm (word 144), 8);
                      memory :> bytes (word_add vm (word 168), 4);
                      memory :> bytes (word_add vm (word 172), 4);
                      memory :> bytes (word_add vm (word 220), 4);
                      memory :> bytes (bind_p, 4 * val capbind);
                      memory :> bytes (env_p, 4 * val capenv);
                      memory :> bytes (trail, 8 * val captrail);
                      memory :> bytes (seen, 4 * nnodes);
                      memory :> bytes (work, 4 * val capwork);
                      memory :> bytes (pairs, 16 * (val mask + 1))] ,,
           MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; decide_guards_spec; decide_guards_halts] THEN
  STRIP_TAC THEN
  GHOST_INTRO_TAC `rbx0:int64` `read RBX` THEN
  GHOST_INTRO_TAC `rbp0:int64` `read RBP` THEN
  GHOST_INTRO_TAC `r12_0:int64` `read R12` THEN
  GHOST_INTRO_TAC `r13_0:int64` `read R13` THEN
  GHOST_INTRO_TAC `r14_0:int64` `read R14` THEN
  GHOST_INTRO_TAC `r15_0:int64` `read R15` THEN
  ENSURES_EXISTING_PRESERVED_TAC `RBX` THEN
  ENSURES_EXISTING_PRESERVED_TAC `RBP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R12` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R13` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R14` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R15` THEN
  ABBREV_TAC `final_res = decide_guards_aux (val (nguards:int64))
                            kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                            capbind capenv captrail (plus_sym:int32) heads_cap hkeys_fn hvals_fn
                            deref_d acyc_d same_d watch_d hb_dm
                            watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                            sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                            fuel_en capwork mask usteps same_steps gc_steps
                            g_kind g_space g_a g_b g_num g_bk g_ho
                            bind_fn env_fn ntrail sep_mark trail_slot trail_old
                            0 fail0 seengen seen_fn pairgen pkey_fn pgen_fn fuel` THEN
  ENSURES_SEQUENCE_TAC `pc + 0xe3a`
   `\s. read RSP s = word_sub stackpointer (word 72) /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read RAX s = FST final_res /\
        (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = FST (SND final_res)) /\
        read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
        read (memory :> bytes32 (word_add vm (word 168))) s = FST (SND (SND final_res)) /\
        read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND (SND (SND (SND final_res)))) /\
        read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
        read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND (SND (SND (SND (SND final_res)))))) /\
        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                   kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
        trail_mem trail (val ntrail) trail_slot trail_old s /\
        seen_mem seen nnodes (FST (SND (SND (SND final_res)))) s /\
        pairs_mem pairs mask (FST (SND (SND (SND (SND (SND final_res))))))
                             (FST (SND (SND (SND (SND (SND (SND final_res))))))) s /\
        sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                       trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
        slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
        bucket_mem bk nbuckets bk_first s /\
        guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
        heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s` THEN
  CONJ_TAC THENL [
    ENSURES_SEQUENCE_TAC `pc + 0xce4`
     `\s. read RSP s = word_sub stackpointer (word 72) /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RBX s = vm /\ read R12 s = guards /\ read R13 s = nguards /\
          read R14 s = out_fail /\ read R15 s = word 0 /\
          (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
          read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
          read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
          read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
          read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
          read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
          read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
          read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
          read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
          read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
          read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
          read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
          vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                     kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
          trail_mem trail (val ntrail) trail_slot trail_old s /\
          seen_mem seen nnodes seen_fn s /\
          pairs_mem pairs mask pkey_fn pgen_fn s /\
          sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                         trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
          slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
          bucket_mem bk nbuckets bk_first s /\
          guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
          heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
      UNPACK_DG_NONOVERLAP_TAC THEN
      ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
      SUBGOAL_THEN `read RIP s0 = word pc_dg`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[ADD_CLAUSES] THEN EXPAND_TAC "pc_dg" THEN REFL_TAC; ALL_TAC] THEN
      FIRST_ASSUM (fun h_fail0 ->
        if is_imp (concl h_fail0) && lhand (concl h_fail0) = `~(out_fail:int64 = word 0)` &&
           can (find_term ((=) `fail0:int64`)) (concl h_fail0)
        then
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXEC (1--7) THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_GUARDS_EXEC (8--12) THEN
          ASSUME_TAC h_fail0 THEN
          DG_LOCAL_FINISH_TAC
        else fail());
      MP_TAC (SPECL
        [`val (nguards:int64)`; `pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
         `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
         `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
         `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
         `guards:int64`; `nguards:int64`; `out_fail:int64`;
         `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
         `capwork:int64`; `mask:int64`; `nds:num`; `nws:num`;
         `nslots:num`; `nbuckets:num`;
         `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
         `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
         `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
         `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
         `ws_diseq:int32->int32`; `ws_next:int32->int32`;
         `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
         `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
         `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`;
         `deref_d:(int64->int32)->(int64->int32)->int32->num`;
         `acyc_d:(int64->int32)->(int64->int32)->num->num`;
         `same_d:(int64->int32)->(int64->int32)->int32->int32->num`;
         `watch_d:(int64->int32)->(int64->int32)->num->num`;
         `hb_dm:int32->num`; `fuel_en:int32`;
         `usteps:int32->int32->num`; `same_steps:int32->int32->num`;
         `gc_steps:int32->int32->int32->int32->num`;
         `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
         `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
         `bind_fn:int64->int32`; `env_fn:int64->int32`; `ntrail:int64`; `sep_mark:int32`; `trail_slot:num->int32`; `trail_old:num->int32`;
         `0`; `fail0:int64`; `seengen:int32`; `seen_fn:int32->int32`; `pairgen:int32`;
         `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`; `stackpointer:int64`]
        TCALC_X86_DECIDE_GUARDS_LOOP) THEN
      ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; ADD_CLAUSES] THEN
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      UNPACK_DG_NONOVERLAP_TAC THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC (stack_frame_rews `368`) THEN TRY COND_CASES_TAC THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
        ASM_CASES_TAC `out_fail:int64 = word 0` THENL [
          RULE_ASSUM_TAC (fun th -> if concl th = `out_fail:int64 = word 0` then th else REWRITE_RULE[ASSUME `out_fail:int64 = word 0`; MAYCHANGE_DROP_BYTES_0; MAYCHANGE_BYTES_0; SEQ_ID] th);
          FIRST_ASSUM (fun th ->
            if is_imp (concl th) && can (find_term ((=) `out_fail:int64`)) (concl th) &&
               can (find_term (fun t -> is_const t && fst (dest_const t) = "nonoverlapping")) (concl th)
            then STRIP_ASSUME_TAC (MP th (ASSUME `~(out_fail:int64 = word 0)`))
            else fail()) THEN
          RULE_ASSUM_TAC (fun th -> if concl th = `~(out_fail:int64 = word 0)` then th else REWRITE_RULE[ASSUME `~(out_fail:int64 = word 0)`] th)
        ] THEN
        REWRITE_TAC (stack_frame_rews `368`) THEN
        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `368`)) THEN
        UNABBREV_TAC "final_res" THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC)
      ]
    ];
    (* Epilogue at pc + 0xe3a -> returnaddress *)
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_GUARDS) THEN
    ABBREV_TAC `pc_dg = pc + 0xcc7` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x173)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 3271) + 371 = pc + 3642`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXEC (1--8) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF; PAIR]) THEN
    ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "final_res" THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; PAIR] THEN
    SUBGOAL_THEN `read memory s8 = read memory s0` ASSUME_TAC THENL
    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN
    TRY (DISCH_TAC THEN
       EVERY_ASSUM (fun th ->
         if is_imp (concl th) && lhand (concl th) = `~(out_fail:int64 = word 0)`
         then STRIP_ASSUME_TAC (MP th (ASSUME `~(out_fail:int64 = word 0)`))
         else ALL_TAC) THEN
       REWRITE_TAC (stack_frame_rews `368`) THEN
       RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `368`)) THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (FIRST [MATCH_MP_TAC VM_DAG_MEM_EQ_MEM; MATCH_MP_TAC TRAIL_MEM_EQ_MEM;
                MATCH_MP_TAC SEEN_MEM_EQ_MEM; MATCH_MP_TAC PAIRS_MEM_EQ_MEM;
                MATCH_MP_TAC SEP_ARRAYS_MEM_EQ_MEM; MATCH_MP_TAC SLOT_MEM_EQ_MEM;
                MATCH_MP_TAC BUCKET_MEM_EQ_MEM; MATCH_MP_TAC GUARDS_MEM_EQ_MEM;
                MATCH_MP_TAC HEADS_MAP_MEM_EQ_MEM] THEN
         EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC)
  ]);;

Printf.printf "[PROVED] TCALC_X86_DECIDE_GUARDS_CORRECT (off=0xcc7, 386B, all 7 native guards + head_bucket + guard_count + eval_arith) + core ELF link\n";;
