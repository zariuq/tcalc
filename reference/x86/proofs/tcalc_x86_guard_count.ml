(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_guard_count              *)
(* Target: build/tcalc_x86_core.o, section .text slice [0xb18 .. 0xb18+431)  *)
(* Verifies universal-over-all-solutions NONE / COUNT / ANY over head-       *)
(* indexed (bk[]/hnext) and open (first_occ/next) 40-byte tr_slot lists,     *)
(* with named space filter, schema handoff (-7), fuel accounting, and        *)
(* compositional CALLs to tcalc_x86_same and tcalc_x86_possible.             *)
(* ========================================================================= *)

let tcalc_x86_guard_count_mc =
  assert_elf_slice "tcalc_x86_guard_count_mc" tcalc_x86_core_object 0xb18
[
  0x53;                                     (* 8b5 (+0x0):  push   %rbx               *)
  0x55;                                     (* 8b6 (+0x1):  push   %rbp               *)
  0x41; 0x54;                               (* 8b7 (+0x2):  push   %r12               *)
  0x41; 0x55;                               (* 8b9 (+0x4):  push   %r13               *)
  0x41; 0x56;                               (* 8bb (+0x6):  push   %r14               *)
  0x41; 0x57;                               (* 8bd (+0x8):  push   %r15               *)
  0x8b; 0x44; 0x24; 0x38;                   (* 8bf (+0xa):  mov    0x38(%rsp),%eax    *)
  0x48; 0x83; 0xec; 0x28;                   (* 8c3 (+0xe):  sub    $0x28,%rsp         *)
  0x48; 0x89; 0xfb;                         (* 8c7 (+0x12): mov    %rdi,%rbx          *)
  0x89; 0x14; 0x24;                         (* 8ca (+0x15): mov    %edx,(%rsp)        *)
  0x89; 0x4c; 0x24; 0x04;                   (* 8cd (+0x18): mov    %ecx,0x4(%rsp)     *)
  0x44; 0x89; 0x44; 0x24; 0x08;             (* 8d1 (+0x1c): mov    %r8d,0x8(%rsp)     *)
  0x89; 0x44; 0x24; 0x0c;                   (* 8d6 (+0x21): mov    %eax,0xc(%rsp)     *)
  0x4c; 0x89; 0x4c; 0x24; 0x10;             (* 8da (+0x25): mov    %r9,0x10(%rsp)     *)
  0x48; 0xc7; 0x44; 0x24; 0x18; 0x00; 0x00;
  0x00; 0x00;                               (* 8df (+0x2a): movq   $0x0,0x18(%rsp)    *)
  0xc7; 0x44; 0x24; 0x20; 0x00; 0x00; 0x00;
  0x00;                                     (* 8e8 (+0x33): movl   $0x0,0x20(%rsp)    *)
  0x85; 0xd2;                               (* 8f0 (+0x3b): test   %edx,%edx          *)
  0x75; 0x35;                               (* 8f2 (+0x3d): jne    929 (+0x74)        *)
  0x83; 0xfe; 0xff;                         (* 8f4 (+0x3f): cmp    $0xffffffff,%esi   *)
  0x74; 0x1f;                               (* 8f7 (+0x42): je     918 (+0x63)        *)
  0x48; 0x8b; 0x43; 0x60;                   (* 8f9 (+0x44): mov    0x60(%rbx),%rax    *)
  0x41; 0x89; 0xf5;                         (* 8fd (+0x48): mov    %esi,%r13d         *)
  0x48; 0xc1; 0xe6; 0x04;                   (* 900 (+0x4b): shl    $0x4,%rsi          *)
  0x44; 0x8b; 0x24; 0x30;                   (* 904 (+0x4f): mov    (%rax,%rsi,1),%r12d*)
  0x41; 0x83; 0xfc; 0xff;                   (* 908 (+0x53): cmp    $0xffffffff,%r12d  *)
  0x75; 0x22;                               (* 90c (+0x57): jne    930 (+0x7b)        *)
  0x41; 0x83; 0xfd; 0x00;                   (* 90e (+0x59): cmp    $0x0,%r13d         *)
  0x0f; 0x84; 0x09; 0x01; 0x00; 0x00;       (* 912 (+0x5d): je     a21 (+0x16c)       *)
  0xc7; 0x44; 0x24; 0x20; 0x01; 0x00; 0x00;
  0x00;                                     (* 918 (+0x63): movl   $0x1,0x20(%rsp)    *)
  0x48; 0x8b; 0x43; 0x60;                   (* 920 (+0x6b): mov    0x60(%rbx),%rax    *)
  0x44; 0x8b; 0x20;                         (* 924 (+0x6f): mov    (%rax),%r12d       *)
  0xeb; 0x07;                               (* 927 (+0x72): jmp    930 (+0x7b)        *)
  0x44; 0x8b; 0xa3; 0xb8; 0x00; 0x00; 0x00; (* 929 (+0x74): mov    0xb8(%rbx),%r12d   *)
  0x41; 0x83; 0xfc; 0xff;                   (* 930 (+0x7b): cmp    $0xffffffff,%r12d  *)
  0x0f; 0x84; 0xc0; 0x00; 0x00; 0x00;       (* 934 (+0x7f): je     9fa (+0x145)       *)
  0x83; 0xbb; 0xb0; 0x00; 0x00; 0x00; 0x00; (* 93a (+0x85): cmpl   $0x0,0xb0(%rbx)    *)
  0x74; 0x1a;                               (* 941 (+0x8c): je     95d (+0xa8)        *)
  0x48; 0x8b; 0x83; 0x90; 0x00; 0x00; 0x00; (* 943 (+0x8e): mov    0x90(%rbx),%rax    *)
  0x48; 0x85; 0xc0;                         (* 94a (+0x95): test   %rax,%rax          *)
  0x0f; 0x84; 0xf2; 0x00; 0x00; 0x00;       (* 94d (+0x98): je     a45 (+0x190)       *)
  0x48; 0xff; 0xc8;                         (* 953 (+0x9e): dec    %rax               *)
  0x48; 0x89; 0x83; 0x90; 0x00; 0x00; 0x00; (* 956 (+0xa1): mov    %rax,0x90(%rbx)    *)
  0x44; 0x89; 0xe0;                         (* 95d (+0xa8): mov    %r12d,%eax         *)
  0x4c; 0x8d; 0x34; 0x80;                   (* 960 (+0xab): lea    (%rax,%rax,4),%r14 *)
  0x49; 0xc1; 0xe6; 0x03;                   (* 964 (+0xaf): shl    $0x3,%r14          *)
  0x4c; 0x03; 0x73; 0x58;                   (* 968 (+0xb3): add    0x58(%rbx),%r14    *)
  0x8b; 0x4c; 0x24; 0x04;                   (* 96c (+0xb7): mov    0x4(%rsp),%ecx     *)
  0x83; 0xf9; 0xff;                         (* 970 (+0xbb): cmp    $0xffffffff,%ecx   *)
  0x74; 0x06;                               (* 973 (+0xbe): je     97b (+0xc6)        *)
  0x41; 0x3b; 0x4e; 0x10;                   (* 975 (+0xc0): cmp    0x10(%r14),%ecx    *)
  0x75; 0x58;                               (* 979 (+0xc4): jne    9d3 (+0x11e)       *)
  0x41; 0x83; 0x7e; 0x0c; 0x00;             (* 97b (+0xc6): cmpl   $0x0,0xc(%r14)     *)
  0x0f; 0x85; 0xc8; 0x00; 0x00; 0x00;       (* 980 (+0xcb): jne    a4e (+0x199)       *)
  0x45; 0x8b; 0x7e; 0x08;                   (* 986 (+0xd1): mov    0x8(%r14),%r15d    *)
  0x48; 0x89; 0xdf;                         (* 98a (+0xd5): mov    %rbx,%rdi          *)
  0x8b; 0x74; 0x24; 0x08;                   (* 98d (+0xd8): mov    0x8(%rsp),%esi     *)
  0x44; 0x89; 0xfa;                         (* 991 (+0xdc): mov    %r15d,%edx         *)
  0xe8; 0x3e; 0xf8; 0xff; 0xff;             (* bf7 (+0xdf): call   43a <same>         *)
  0x48; 0x85; 0xc0;                         (* 999 (+0xe4): test   %rax,%rax          *)
  0x0f; 0x88; 0xb3; 0x00; 0x00; 0x00;       (* 99c (+0xe7): js     a55 (+0x1a0)       *)
  0x75; 0x23;                               (* 9a2 (+0xed): jne    9c7 (+0x112)       *)
  0x83; 0x7c; 0x24; 0x0c; 0x00;             (* 9a4 (+0xef): cmpl   $0x0,0xc(%rsp)     *)
  0x75; 0x28;                               (* 9a9 (+0xf4): jne    9d3 (+0x11e)       *)
  0x48; 0x89; 0xdf;                         (* 9ab (+0xf6): mov    %rbx,%rdi          *)
  0x8b; 0x74; 0x24; 0x08;                   (* 9ae (+0xf9): mov    0x8(%rsp),%esi     *)
  0x44; 0x89; 0xfa;                         (* 9b2 (+0xfd): mov    %r15d,%edx         *)
  0xe8; 0xe6; 0xfd; 0xff; 0xff;             (* c18 (+0x100): call  a03 <possible>     *)
  0x48; 0x85; 0xc0;                         (* 9ba (+0x105): test  %rax,%rax          *)
  0x0f; 0x88; 0x92; 0x00; 0x00; 0x00;       (* 9bd (+0x108): js    a55 (+0x1a0)       *)
  0x75; 0x7c;                               (* 9c3 (+0x10e): jne   a41 (+0x18c)       *)
  0xeb; 0x0c;                               (* 9c5 (+0x110): jmp   9d3 (+0x11e)       *)
  0x83; 0x7c; 0x24; 0x0c; 0x00;             (* 9c7 (+0x112): cmpl  $0x0,0xc(%rsp)     *)
  0x75; 0x6c;                               (* 9cc (+0x117): jne   a3a (+0x185)       *)
  0x48; 0xff; 0x44; 0x24; 0x18;             (* 9ce (+0x119): incq  0x18(%rsp)         *)
  0x44; 0x89; 0xe0;                         (* 9d3 (+0x11e): mov   %r12d,%eax         *)
  0x4c; 0x8d; 0x34; 0x80;                   (* 9d6 (+0x121): lea   (%rax,%rax,4),%r14 *)
  0x49; 0xc1; 0xe6; 0x03;                   (* 9da (+0x125): shl   $0x3,%r14          *)
  0x4c; 0x03; 0x73; 0x58;                   (* 9de (+0x129): add   0x58(%rbx),%r14    *)
  0x83; 0x3c; 0x24; 0x00;                   (* 9e2 (+0x12d): cmpl  $0x0,(%rsp)        *)
  0x75; 0x09;                               (* 9e6 (+0x131): jne   9f1 (+0x13c)       *)
  0x45; 0x8b; 0x66; 0x20;                   (* 9e8 (+0x133): mov   0x20(%r14),%r12d   *)
  0xe9; 0x3f; 0xff; 0xff; 0xff;             (* 9ec (+0x137): jmp   930 (+0x7b)        *)
  0x45; 0x8b; 0x66; 0x18;                   (* 9f1 (+0x13c): mov   0x18(%r14),%r12d   *)
  0xe9; 0x36; 0xff; 0xff; 0xff;             (* 9f5 (+0x140): jmp   930 (+0x7b)        *)
  0x83; 0x3c; 0x24; 0x00;                   (* 9fa (+0x145): cmpl  $0x0,(%rsp)        *)
  0x75; 0x21;                               (* 9fe (+0x149): jne   a21 (+0x16c)       *)
  0x83; 0x7c; 0x24; 0x20; 0x00;             (* a00 (+0x14b): cmpl  $0x0,0x20(%rsp)    *)
  0x75; 0x1a;                               (* a05 (+0x150): jne   a21 (+0x16c)       *)
  0x41; 0x83; 0xfd; 0x00;                   (* a07 (+0x152): cmp   $0x0,%r13d         *)
  0x74; 0x14;                               (* a0b (+0x156): je    a21 (+0x16c)       *)
  0xc7; 0x44; 0x24; 0x20; 0x01; 0x00; 0x00;
  0x00;                                     (* a0d (+0x158): movl  $0x1,0x20(%rsp)    *)
  0x48; 0x8b; 0x43; 0x60;                   (* a15 (+0x160): mov   0x60(%rbx),%rax    *)
  0x44; 0x8b; 0x20;                         (* a19 (+0x164): mov   (%rax),%r12d       *)
  0xe9; 0x0f; 0xff; 0xff; 0xff;             (* a1c (+0x167): jmp   930 (+0x7b)        *)
  0x83; 0x7c; 0x24; 0x0c; 0x00;             (* a21 (+0x16c): cmpl  $0x0,0xc(%rsp)     *)
  0x75; 0x19;                               (* a26 (+0x171): jne   a41 (+0x18c)       *)
  0x48; 0x8b; 0x44; 0x24; 0x18;             (* a28 (+0x173): mov   0x18(%rsp),%rax    *)
  0x48; 0x3b; 0x44; 0x24; 0x10;             (* a2d (+0x178): cmp   0x10(%rsp),%rax    *)
  0x0f; 0x94; 0xc0;                         (* a32 (+0x17d): sete  %al                *)
  0x0f; 0xb6; 0xc0;                         (* a35 (+0x180): movzbl %al,%eax          *)
  0xeb; 0x1b;                               (* a38 (+0x183): jmp   a55 (+0x1a0)       *)
  0xb8; 0x01; 0x00; 0x00; 0x00;             (* a3a (+0x185): mov   $0x1,%eax          *)
  0xeb; 0x14;                               (* a3f (+0x18a): jmp   a55 (+0x1a0)       *)
  0x31; 0xc0;                               (* a41 (+0x18c): xor   %eax,%eax          *)
  0xeb; 0x10;                               (* a43 (+0x18e): jmp   a55 (+0x1a0)       *)
  0x48; 0xc7; 0xc0; 0xfe; 0xff; 0xff; 0xff; (* a45 (+0x190): mov   $-2,%rax           *)
  0xeb; 0x07;                               (* a4c (+0x197): jmp   a55 (+0x1a0)       *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff; (* a4e (+0x199): mov   $-7,%rax           *)
  0x48; 0x83; 0xc4; 0x28;                   (* a55 (+0x1a0): add   $0x28,%rsp         *)
  0x41; 0x5f;                               (* a59 (+0x1a4): pop   %r15               *)
  0x41; 0x5e;                               (* a5b (+0x1a6): pop   %r14               *)
  0x41; 0x5d;                               (* a5d (+0x1a8): pop   %r13               *)
  0x41; 0x5c;                               (* a5f (+0x1aa): pop   %r12               *)
  0x5d;                                     (* a61 (+0x1ac): pop   %rbp               *)
  0x5b;                                     (* a62 (+0x1ad): pop   %rbx               *)
  0xc3                                      (* a63 (+0x1ae): ret                      *)
];;

let TCALC_X86_GUARD_COUNT_EXEC = X86_MK_EXEC_RULE tcalc_x86_guard_count_mc;;
let BYTES_LOADED_CORE_GUARD_COUNT =
  prove_core_slice_loaded 0xb18 tcalc_x86_guard_count_mc;;

(* Real 40-byte tr_slot and 16-byte tr_bucket array memory predicates. *)
let slot_mem = new_definition
 `slot_mem (sl:int64) (nslots:num)
           (sl_label:int32->int32) (sl_schema:int32->int32) (sl_space:int32->int32)
           (sl_next:int32->int32) (sl_hnext:int32->int32) (s:x86state) <=>
    (!i:int32. val i < nslots
      ==> let p = word_add sl (word (40 * val i)) in
          read (memory :> bytes32 (word_add p (word 8))) s = sl_label i /\
          read (memory :> bytes32 (word_add p (word 12))) s = sl_schema i /\
          read (memory :> bytes32 (word_add p (word 16))) s = sl_space i /\
          read (memory :> bytes32 (word_add p (word 24))) s = sl_next i /\
          read (memory :> bytes32 (word_add p (word 32))) s = sl_hnext i)`;;

let bucket_mem = new_definition
 `bucket_mem (bk:int64) (nbuckets:num) (bk_first:int32->int32) (s:x86state) <=>
    (!b:int32. val b < nbuckets
      ==> read (memory :> bytes32 (word_add bk (word (16 * val b)))) s = bk_first b)`;;

let SLOT_MEM_EQ_MEM = prove
 (`!sl nslots sl_label sl_schema sl_space sl_next sl_hnext s s'.
     read memory s' = read memory s /\
     slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s
     ==> slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s'`,
  REWRITE_TAC[slot_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let BUCKET_MEM_EQ_MEM = prove
 (`!bk nbuckets bk_first s s'.
     read memory s' = read memory s /\
     bucket_mem bk nbuckets bk_first s
     ==> bucket_mem bk nbuckets bk_first s'`,
  REWRITE_TAC[bucket_mem; READ_COMPONENT_COMPOSE] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let SLOT_MEM_PRESERVED = prove
 (`!sl nslots sl_label sl_schema sl_space sl_next sl_hnext s s'.
     slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
     (!i:int32. val i < nslots
        ==> let p = word_add sl (word (40 * val i)) in
            read (memory :> bytes32 (word_add p (word 8))) s' =
              read (memory :> bytes32 (word_add p (word 8))) s /\
            read (memory :> bytes32 (word_add p (word 12))) s' =
              read (memory :> bytes32 (word_add p (word 12))) s /\
            read (memory :> bytes32 (word_add p (word 16))) s' =
              read (memory :> bytes32 (word_add p (word 16))) s /\
            read (memory :> bytes32 (word_add p (word 24))) s' =
              read (memory :> bytes32 (word_add p (word 24))) s /\
            read (memory :> bytes32 (word_add p (word 32))) s' =
              read (memory :> bytes32 (word_add p (word 32))) s)
     ==> slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s'`,
  REWRITE_TAC[slot_mem; LET_DEF; LET_END_DEF] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let BUCKET_MEM_PRESERVED = prove
 (`!bk nbuckets bk_first s s'.
     bucket_mem bk nbuckets bk_first s /\
     (!b:int32. val b < nbuckets
        ==> read (memory :> bytes32 (word_add bk (word (16 * val b)))) s' =
              read (memory :> bytes32 (word_add bk (word (16 * val b)))) s)
     ==> bucket_mem bk nbuckets bk_first s'`,
  REWRITE_TAC[bucket_mem] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let WORD_16_SHL_ZX = prove
 (`!x:int32. word_shl (word_zx x:int64) 4 = word (16 * val x)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SHL; VAL_WORD_ZX_GEN; VAL_WORD;
                           DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC (ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
  SUBGOAL_THEN `val (x:int32) MOD 2 EXP 64 = val x` SUBST1_TAC THENL
  [MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
   REWRITE_TAC[ARITH_RULE `2 EXP 4 = 16`; ARITH_RULE `a * 16 = 16 * a`]]);;

let SETE_ZBL_64 = prove
 (`(!b:bool. word_zx (word_zx (if b then (word 1:byte) else (word 0:byte)):int32):int64 =
             if b then word 1 else word 0) /\
   (!(hi:(56)word) (b:bool).
      (word_zx (word_zx (word (val (word_join hi (if b then (word 1:byte) else (word 0:byte)):int64) MOD 256):byte):int32):int64) =
      if b then word 1 else word 0)`,
  CONJ_TAC THENL
  [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
   REWRITE_TAC[SETCC_JOIN_ZBL_64]]);;

let WORD_40_MUL_ZX_SL = prove
 (`!sl:int64 (x:int32).
     word_add (word_shl (word_add (word_zx x:int64)
                 (word (4 * val (word_zx x:int64)))) 3) sl =
     word_add sl (word (40 * val x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_40_MUL_ZX]);;

(* Pure specification of .Lgc_loop (0xb93 -> 0xcb8).
   Returns (rc, seengen', seen', pairgen', pkey', pgen', fuel'). *)
let guard_count_loop_aux = new_recursive_definition num_RECURSION
 `(guard_count_loop_aux 0
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capbind capenv captrail deref_d acyc_d same_d watch_d
      watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
      (sl_label:int32->int32) (sl_schema:int32->int32) (sl_space:int32->int32)
      (sl_next:int32->int32) (sl_hnext:int32->int32) (bk_first:int32->int32)
      fuel_en capwork mask usteps same_steps
      (head_open:int32) (space:int32) (pattern:int32) (expected:int64) (is_any:int32) (prim_bk:int32)
      bind_fn env_fn ntrail sep_mark trail_slot trail_old
      (cur:int32) (phase:int32) (def_cnt:int64) seengen seen_fn pairgen pkey_fn pgen_fn fuel =
    (word 0:int64, seengen, seen_fn, pairgen, pkey_fn, pgen_fn, fuel)) /\
  (guard_count_loop_aux (SUC nsteps)
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capbind capenv captrail deref_d acyc_d same_d watch_d
      watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
      sl_label sl_schema sl_space sl_next sl_hnext bk_first
      fuel_en capwork mask usteps same_steps
      head_open space pattern expected is_any prim_bk
      bind_fn env_fn ntrail sep_mark trail_slot trail_old
      cur phase def_cnt seengen seen_fn pairgen pkey_fn pgen_fn fuel =
    if cur = word 0xffffffff then
      if head_open = word 0 /\ phase = word 0 /\ ~(prim_bk = word 0) then
        guard_count_loop_aux nsteps
          kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
          capbind capenv captrail deref_d acyc_d same_d watch_d
          watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
          sl_label sl_schema sl_space sl_next sl_hnext bk_first
          fuel_en capwork mask usteps same_steps
          head_open space pattern expected is_any prim_bk
          bind_fn env_fn ntrail sep_mark trail_slot trail_old
          (bk_first (word 0)) (word 1) def_cnt seengen seen_fn pairgen pkey_fn pgen_fn fuel
      else
        let rc = if ~(is_any = word 0) then word 0
                 else if def_cnt = expected then word 1 else word 0 in
        (rc, seengen, seen_fn, pairgen, pkey_fn, pgen_fn, fuel)
    else if ~(fuel_en = word 0) /\ fuel = word 0 then
      (word 0xfffffffffffffffe:int64, seengen, seen_fn, pairgen, pkey_fn, pgen_fn, fuel)
    else
      let fuel1 = if ~(fuel_en = word 0) then word_sub fuel (word 1) else fuel in
      let next_cur = if head_open = word 0 then sl_hnext cur else sl_next cur in
      if ~(space = word 0xffffffff) /\ ~(sl_space cur = space) then
        guard_count_loop_aux nsteps
          kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
          capbind capenv captrail deref_d acyc_d same_d watch_d
          watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
          sl_label sl_schema sl_space sl_next sl_hnext bk_first
          fuel_en capwork mask usteps same_steps
          head_open space pattern expected is_any prim_bk
          bind_fn env_fn ntrail sep_mark trail_slot trail_old
          next_cur phase def_cnt seengen seen_fn pairgen pkey_fn pgen_fn fuel1
      else if ~(sl_schema cur = word 0) then
        (word 0xfffffffffffffff9:int64, seengen, seen_fn, pairgen, pkey_fn, pgen_fn, fuel1)
      else
        let lbl = sl_label cur in
        let sres = same_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                             capbind capenv (deref_d bind_fn env_fn) fuel_en capwork mask pairgen
                             (same_steps pattern lbl) pattern lbl pkey_fn pgen_fn fuel1 in
        let src = FST sres in
        let pairgen1 = FST (SND sres) in
        let pkey1 = FST (SND (SND sres)) in
        let pgen1 = FST (SND (SND (SND sres))) in
        let fuel2 = SND (SND (SND (SND sres))) in
        if ival src < &0 then
          (src, seengen, seen_fn, pairgen1, pkey1, pgen1, fuel2)
        else if ~(src = word 0) then
          if ~(is_any = word 0) then
            (word 1:int64, seengen, seen_fn, pairgen1, pkey1, pgen1, fuel2)
          else
            guard_count_loop_aux nsteps
              kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
              capbind capenv captrail deref_d acyc_d same_d watch_d
              watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
              sl_label sl_schema sl_space sl_next sl_hnext bk_first
              fuel_en capwork mask usteps same_steps
              head_open space pattern expected is_any prim_bk
              bind_fn env_fn ntrail sep_mark trail_slot trail_old
              next_cur phase (word_add def_cnt (word 1))
              seengen seen_fn pairgen1 pkey1 pgen1 fuel2
        else if ~(is_any = word 0) then
          guard_count_loop_aux nsteps
            kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
            capbind capenv captrail deref_d acyc_d same_d watch_d
            watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
            sl_label sl_schema sl_space sl_next sl_hnext bk_first
            fuel_en capwork mask usteps same_steps
            head_open space pattern expected is_any prim_bk
            bind_fn env_fn ntrail sep_mark trail_slot trail_old
            next_cur phase def_cnt
            seengen seen_fn pairgen1 pkey1 pgen1 fuel2
        else
          let pres = possible_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                   capbind capenv captrail deref_d acyc_d fuel_en capwork mask
                                   watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                                   same_d watch_d (usteps pattern lbl) pattern lbl
                                   bind_fn env_fn ntrail sep_mark trail_slot trail_old
                                   seengen seen_fn pairgen1 pkey1 pgen1 fuel2 in
          let prc = FST pres in
          let seengen2 = FST (SND pres) in
          let seen2 = FST (SND (SND pres)) in
          let pairgen2 = FST (SND (SND (SND pres))) in
          let pkey2 = FST (SND (SND (SND (SND pres)))) in
          let pgen2 = FST (SND (SND (SND (SND (SND pres))))) in
          let fuel3 = SND (SND (SND (SND (SND (SND pres))))) in
          if ival prc < &0 then
            (prc, seengen2, seen2, pairgen2, pkey2, pgen2, fuel3)
          else if ~(prc = word 0) then
            (word 0:int64, seengen2, seen2, pairgen2, pkey2, pgen2, fuel3)
          else
            guard_count_loop_aux nsteps
              kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
              capbind capenv captrail deref_d acyc_d same_d watch_d
              watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
              sl_label sl_schema sl_space sl_next sl_hnext bk_first
              fuel_en capwork mask usteps same_steps
              head_open space pattern expected is_any prim_bk
              bind_fn env_fn ntrail sep_mark trail_slot trail_old
              next_cur phase def_cnt
              seengen2 seen2 pairgen2 pkey2 pgen2 fuel3)`;;

let guard_count_halts_aux = new_recursive_definition num_RECURSION
 `(guard_count_halts_aux 0
      nnodes nargv nds nws nslots nbuckets
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capbind capenv captrail deref_d acyc_d same_d watch_d
      watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
      (sl_label:int32->int32) (sl_schema:int32->int32) (sl_space:int32->int32)
      (sl_next:int32->int32) (sl_hnext:int32->int32) (bk_first:int32->int32)
      fuel_en capwork mask usteps same_steps
      (head_open:int32) (space:int32) (pattern:int32) (expected:int64) (is_any:int32) (prim_bk:int32)
      bind_fn env_fn ntrail sep_mark trail_slot trail_old
      (cur:int32) (phase:int32) (def_cnt:int64) seengen seen_fn pairgen pkey_fn pgen_fn fuel <=> F) /\
  (guard_count_halts_aux (SUC nsteps)
      nnodes nargv nds nws nslots nbuckets
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capbind capenv captrail deref_d acyc_d same_d watch_d
      watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
      sl_label sl_schema sl_space sl_next sl_hnext bk_first
      fuel_en capwork mask usteps same_steps
      head_open space pattern expected is_any prim_bk
      bind_fn env_fn ntrail sep_mark trail_slot trail_old
      cur phase def_cnt seengen seen_fn pairgen pkey_fn pgen_fn fuel <=>
    if cur = word 0xffffffff then
      if head_open = word 0 /\ phase = word 0 /\ ~(prim_bk = word 0) then
        0 < nbuckets /\
        guard_count_halts_aux nsteps
          nnodes nargv nds nws nslots nbuckets
          kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
          capbind capenv captrail deref_d acyc_d same_d watch_d
          watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
          sl_label sl_schema sl_space sl_next sl_hnext bk_first
          fuel_en capwork mask usteps same_steps
          head_open space pattern expected is_any prim_bk
          bind_fn env_fn ntrail sep_mark trail_slot trail_old
          (bk_first (word 0)) (word 1) def_cnt seengen seen_fn pairgen pkey_fn pgen_fn fuel
      else T
    else if ~(fuel_en = word 0) /\ fuel = word 0 then T
    else
      val cur < nslots /\
      let fuel1 = if ~(fuel_en = word 0) then word_sub fuel (word 1) else fuel in
      let next_cur = if head_open = word 0 then sl_hnext cur else sl_next cur in
      if ~(space = word 0xffffffff) /\ ~(sl_space cur = space) then
        guard_count_halts_aux nsteps
          nnodes nargv nds nws nslots nbuckets
          kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
          capbind capenv captrail deref_d acyc_d same_d watch_d
          watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
          sl_label sl_schema sl_space sl_next sl_hnext bk_first
          fuel_en capwork mask usteps same_steps
          head_open space pattern expected is_any prim_bk
          bind_fn env_fn ntrail sep_mark trail_slot trail_old
          next_cur phase def_cnt seengen seen_fn pairgen pkey_fn pgen_fn fuel1
      else if ~(sl_schema cur = word 0) then T
      else
        let lbl = sl_label cur in
        val lbl < nnodes /\
        (~(word_add pairgen (word 1) = word 0) /\ 2 <= val capwork
         ==> same_halts kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                        capbind capenv (deref_d bind_fn env_fn) fuel_en capwork mask
                        (word_add pairgen (word 1)) (same_steps pattern lbl)
                        [(pattern, lbl)] pkey_fn pgen_fn fuel1) /\
        let sres = same_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                             capbind capenv (deref_d bind_fn env_fn) fuel_en capwork mask pairgen
                             (same_steps pattern lbl) pattern lbl pkey_fn pgen_fn fuel1 in
        let src = FST sres in
        let pairgen1 = FST (SND sres) in
        let pkey1 = FST (SND (SND sres)) in
        let pgen1 = FST (SND (SND (SND sres))) in
        let fuel2 = SND (SND (SND (SND sres))) in
        if ival src < &0 then T
        else if ~(src = word 0) then
          if ~(is_any = word 0) then T
          else
            guard_count_halts_aux nsteps
              nnodes nargv nds nws nslots nbuckets
              kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
              capbind capenv captrail deref_d acyc_d same_d watch_d
              watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
              sl_label sl_schema sl_space sl_next sl_hnext bk_first
              fuel_en capwork mask usteps same_steps
              head_open space pattern expected is_any prim_bk
              bind_fn env_fn ntrail sep_mark trail_slot trail_old
              next_cur phase (word_add def_cnt (word 1))
              seengen seen_fn pairgen1 pkey1 pgen1 fuel2
        else if ~(is_any = word 0) then
          guard_count_halts_aux nsteps
            nnodes nargv nds nws nslots nbuckets
            kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
            capbind capenv captrail deref_d acyc_d same_d watch_d
            watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
            sl_label sl_schema sl_space sl_next sl_hnext bk_first
            fuel_en capwork mask usteps same_steps
            head_open space pattern expected is_any prim_bk
            bind_fn env_fn ntrail sep_mark trail_slot trail_old
            next_cur phase def_cnt
            seengen seen_fn pairgen1 pkey1 pgen1 fuel2
        else
          possible_halts kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                         nnodes nargv capbind capenv captrail deref_d acyc_d fuel_en capwork mask
                         nds nws watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                         same_d watch_d (usteps pattern lbl) pattern lbl
                         bind_fn env_fn ntrail sep_mark trail_slot trail_old
                         seengen seen_fn pairgen1 pkey1 pgen1 fuel2 /\
          let pres = possible_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                   capbind capenv captrail deref_d acyc_d fuel_en capwork mask
                                   watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                                   same_d watch_d (usteps pattern lbl) pattern lbl
                                   bind_fn env_fn ntrail sep_mark trail_slot trail_old
                                   seengen seen_fn pairgen1 pkey1 pgen1 fuel2 in
          let prc = FST pres in
          let seengen2 = FST (SND pres) in
          let seen2 = FST (SND (SND pres)) in
          let pairgen2 = FST (SND (SND (SND pres))) in
          let pkey2 = FST (SND (SND (SND (SND pres)))) in
          let pgen2 = FST (SND (SND (SND (SND (SND pres))))) in
          let fuel3 = SND (SND (SND (SND (SND (SND pres))))) in
          if ival prc < &0 \/ ~(prc = word 0) then T
          else
            guard_count_halts_aux nsteps
              nnodes nargv nds nws nslots nbuckets
              kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
              capbind capenv captrail deref_d acyc_d same_d watch_d
              watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
              sl_label sl_schema sl_space sl_next sl_hnext bk_first
              fuel_en capwork mask usteps same_steps
              head_open space pattern expected is_any prim_bk
              bind_fn env_fn ntrail sep_mark trail_slot trail_old
              next_cur phase def_cnt
              seengen2 seen2 pairgen2 pkey2 pgen2 fuel3)`;;

(* Full entry specification of tcalc_x86_guard_count. *)
let guard_count_spec = new_definition
 `guard_count_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                   capbind capenv captrail deref_d acyc_d same_d watch_d
                   watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                   sl_label sl_schema sl_space sl_next sl_hnext bk_first (first_occ:int32)
                   fuel_en capwork mask usteps same_steps nsteps
                   (bucket_idx:int32) (head_open:int32) (space:int32) (pattern:int32) (expected:int64) (is_any:int32)
                   bind_fn env_fn ntrail sep_mark trail_slot trail_old
                   seengen seen_fn pairgen pkey_fn pgen_fn fuel =
    if ~(head_open = word 0) then
      guard_count_loop_aux nsteps
        kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capbind capenv captrail deref_d acyc_d same_d watch_d
        watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
        sl_label sl_schema sl_space sl_next sl_hnext bk_first
        fuel_en capwork mask usteps same_steps
        head_open space pattern expected is_any (word 0)
        bind_fn env_fn ntrail sep_mark trail_slot trail_old
        first_occ (word 0) (word 0) seengen seen_fn pairgen pkey_fn pgen_fn fuel
    else if bucket_idx = word 0xffffffff then
      guard_count_loop_aux nsteps
        kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capbind capenv captrail deref_d acyc_d same_d watch_d
        watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
        sl_label sl_schema sl_space sl_next sl_hnext bk_first
        fuel_en capwork mask usteps same_steps
        head_open space pattern expected is_any (word 0)
        bind_fn env_fn ntrail sep_mark trail_slot trail_old
        (bk_first (word 0)) (word 1) (word 0) seengen seen_fn pairgen pkey_fn pgen_fn fuel
    else if ~(bk_first bucket_idx = word 0xffffffff) then
      guard_count_loop_aux nsteps
        kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capbind capenv captrail deref_d acyc_d same_d watch_d
        watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
        sl_label sl_schema sl_space sl_next sl_hnext bk_first
        fuel_en capwork mask usteps same_steps
        head_open space pattern expected is_any bucket_idx
        bind_fn env_fn ntrail sep_mark trail_slot trail_old
        (bk_first bucket_idx) (word 0) (word 0) seengen seen_fn pairgen pkey_fn pgen_fn fuel
    else if bucket_idx = word 0 then
      let rc = if ~(is_any = word 0) then word 0
               else if (word 0:int64) = expected then word 1 else word 0 in
      (rc, seengen, seen_fn, pairgen, pkey_fn, pgen_fn, fuel)
    else
      guard_count_loop_aux nsteps
        kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capbind capenv captrail deref_d acyc_d same_d watch_d
        watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
        sl_label sl_schema sl_space sl_next sl_hnext bk_first
        fuel_en capwork mask usteps same_steps
        head_open space pattern expected is_any bucket_idx
        bind_fn env_fn ntrail sep_mark trail_slot trail_old
        (bk_first (word 0)) (word 1) (word 0) seengen seen_fn pairgen pkey_fn pgen_fn fuel`;;

(* Note: prim_bk is irrelevant when head_open <> 0 or phase <> 0! *)
let GUARD_COUNT_LOOP_IRREL_PRIM_BK = prove
 (`!nsteps kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    capbind capenv captrail deref_d acyc_d same_d watch_d
    watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first
    fuel_en capwork mask usteps same_steps
    head_open space pattern expected is_any pb1 pb2
    bind_fn env_fn ntrail sep_mark trail_slot trail_old
    cur phase def_cnt seengen seen_fn pairgen pkey_fn pgen_fn fuel.
    (~(head_open = word 0) \/ ~(phase = word 0))
    ==> guard_count_loop_aux nsteps
          kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
          capbind capenv captrail deref_d acyc_d same_d watch_d
          watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
          sl_label sl_schema sl_space sl_next sl_hnext bk_first
          fuel_en capwork mask usteps same_steps
          head_open space pattern expected is_any pb1
          bind_fn env_fn ntrail sep_mark trail_slot trail_old
          cur phase def_cnt seengen seen_fn pairgen pkey_fn pgen_fn fuel =
        guard_count_loop_aux nsteps
          kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
          capbind capenv captrail deref_d acyc_d same_d watch_d
          watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
          sl_label sl_schema sl_space sl_next sl_hnext bk_first
          fuel_en capwork mask usteps same_steps
          head_open space pattern expected is_any pb2
          bind_fn env_fn ntrail sep_mark trail_slot trail_old
          cur phase def_cnt seengen seen_fn pairgen pkey_fn pgen_fn fuel`,
  INDUCT_TAC THEN REWRITE_TAC[guard_count_loop_aux; LET_DEF; LET_END_DEF] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let GUARD_COUNT_HALTS_IRREL_PRIM_BK = prove
 (`!nsteps nnodes nargv nds nws nslots nbuckets
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    capbind capenv captrail deref_d acyc_d same_d watch_d
    watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first
    fuel_en capwork mask usteps same_steps
    head_open space pattern expected is_any pb1 pb2
    bind_fn env_fn ntrail sep_mark trail_slot trail_old
    cur phase def_cnt seengen seen_fn pairgen pkey_fn pgen_fn fuel.
    (~(head_open = word 0) \/ ~(phase = word 0))
    ==> (guard_count_halts_aux nsteps
           nnodes nargv nds nws nslots nbuckets
           kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
           capbind capenv captrail deref_d acyc_d same_d watch_d
           watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
           sl_label sl_schema sl_space sl_next sl_hnext bk_first
           fuel_en capwork mask usteps same_steps
           head_open space pattern expected is_any pb1
           bind_fn env_fn ntrail sep_mark trail_slot trail_old
           cur phase def_cnt seengen seen_fn pairgen pkey_fn pgen_fn fuel <=>
         guard_count_halts_aux nsteps
           nnodes nargv nds nws nslots nbuckets
           kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
           capbind capenv captrail deref_d acyc_d same_d watch_d
           watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
           sl_label sl_schema sl_space sl_next sl_hnext bk_first
           fuel_en capwork mask usteps same_steps
           head_open space pattern expected is_any pb2
           bind_fn env_fn ntrail sep_mark trail_slot trail_old
           cur phase def_cnt seengen seen_fn pairgen pkey_fn pgen_fn fuel)`,
  INDUCT_TAC THEN REWRITE_TAC[guard_count_halts_aux; LET_DEF; LET_END_DEF] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REPEAT (TRY (FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN AP_TERM_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let guard_count_halts = new_definition
 `guard_count_halts nnodes nargv nds nws nslots nbuckets
                    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                    capbind capenv captrail deref_d acyc_d same_d watch_d
                    watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                    sl_label sl_schema sl_space sl_next sl_hnext bk_first (first_occ:int32)
                    fuel_en capwork mask usteps same_steps nsteps
                    (bucket_idx:int32) (head_open:int32) (space:int32) (pattern:int32) (expected:int64) (is_any:int32)
                    bind_fn env_fn ntrail sep_mark trail_slot trail_old
                    seengen seen_fn pairgen pkey_fn pgen_fn fuel <=>
    if ~(head_open = word 0) then
      guard_count_halts_aux nsteps
        nnodes nargv nds nws nslots nbuckets
        kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capbind capenv captrail deref_d acyc_d same_d watch_d
        watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
        sl_label sl_schema sl_space sl_next sl_hnext bk_first
        fuel_en capwork mask usteps same_steps
        head_open space pattern expected is_any (word 0)
        bind_fn env_fn ntrail sep_mark trail_slot trail_old
        first_occ (word 0) (word 0) seengen seen_fn pairgen pkey_fn pgen_fn fuel
    else if bucket_idx = word 0xffffffff then
      0 < nbuckets /\
      guard_count_halts_aux nsteps
        nnodes nargv nds nws nslots nbuckets
        kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capbind capenv captrail deref_d acyc_d same_d watch_d
        watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
        sl_label sl_schema sl_space sl_next sl_hnext bk_first
        fuel_en capwork mask usteps same_steps
        head_open space pattern expected is_any (word 0)
        bind_fn env_fn ntrail sep_mark trail_slot trail_old
        (bk_first (word 0)) (word 1) (word 0) seengen seen_fn pairgen pkey_fn pgen_fn fuel
    else
      val bucket_idx < nbuckets /\
      if ~(bk_first bucket_idx = word 0xffffffff) then
        guard_count_halts_aux nsteps
          nnodes nargv nds nws nslots nbuckets
          kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
          capbind capenv captrail deref_d acyc_d same_d watch_d
          watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
          sl_label sl_schema sl_space sl_next sl_hnext bk_first
          fuel_en capwork mask usteps same_steps
          head_open space pattern expected is_any bucket_idx
          bind_fn env_fn ntrail sep_mark trail_slot trail_old
          (bk_first bucket_idx) (word 0) (word 0) seengen seen_fn pairgen pkey_fn pgen_fn fuel
      else if bucket_idx = word 0 then T
      else
        0 < nbuckets /\
        guard_count_halts_aux nsteps
          nnodes nargv nds nws nslots nbuckets
          kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
          capbind capenv captrail deref_d acyc_d same_d watch_d
          watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
          sl_label sl_schema sl_space sl_next sl_hnext bk_first
          fuel_en capwork mask usteps same_steps
          head_open space pattern expected is_any bucket_idx
          bind_fn env_fn ntrail sep_mark trail_slot trail_old
          (bk_first (word 0)) (word 1) (word 0) seengen seen_fn pairgen pkey_fn pgen_fn fuel`;;

(* Nonoverlap bundle for tcalc_x86_guard_count:
   stack frame below stackpointer is 272 bytes (88 local + 8 call + 176 possible),
   plus 16 bytes at [stackpointer, stackpointer+16) for returnaddress and arg 7. *)
let gc_nonoverlap = new_definition
 `gc_nonoverlap (pc:num) (vm:int64) (nodes:int64) (argv:int64)
                (bind_p:int64) (env_p:int64) (trail:int64)
                (seen:int64) (work:int64) (pairs:int64)
                (ds:int64) (ws:int64) (watched:int64) (watched_env:int64)
                (sl:int64) (bk:int64)
                (nnodes:num) (nargv:num) (capbind:int32) (capenv:int32)
                (captrail:int64) (capwork:int64) (mask:int64)
                (nds:num) (nws:num) (nslots:num) (nbuckets:num)
                (stackpointer:int64) <=>
    let sp_frame = (word_sub stackpointer (word 272), 272) in
    let sp_all = (word_sub stackpointer (word 272), 288) in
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
    let sl_r = (sl, 40 * nslots) in
    let bk_r = (bk, 16 * nbuckets) in
    let code_r = (word pc, 4793) in
    let vm_r = (vm, 232) in
    same_nonoverlap pc vm nodes argv bind_p env_p work pairs
                    nnodes nargv capbind capenv capwork mask
                    (word_sub stackpointer (word 96)) /\
    possible_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                        ds ws watched watched_env nnodes nargv capbind capenv captrail
                        capwork mask nds nws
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
    nonoverlapping sl_r sp_frame /\ nonoverlapping sl_r ntrail_slot /\
    nonoverlapping sl_r fuel_slot /\ nonoverlapping sl_r sgen_slot /\
    nonoverlapping sl_r pgen_slot /\ nonoverlapping sl_r sepm_slot /\ nonoverlapping sl_r bind_r /\
    nonoverlapping sl_r env_r /\ nonoverlapping sl_r trail_r /\
    nonoverlapping sl_r seen_r /\ nonoverlapping sl_r work_r /\
    nonoverlapping sl_r pairs_r /\
    nonoverlapping bk_r sp_frame /\ nonoverlapping bk_r ntrail_slot /\
    nonoverlapping bk_r fuel_slot /\ nonoverlapping bk_r sgen_slot /\
    nonoverlapping bk_r pgen_slot /\ nonoverlapping bk_r sepm_slot /\ nonoverlapping bk_r bind_r /\
    nonoverlapping bk_r env_r /\ nonoverlapping bk_r trail_r /\
    nonoverlapping bk_r seen_r /\ nonoverlapping bk_r work_r /\
    nonoverlapping bk_r pairs_r`;;

let GC_NONOVERLAP_SLICE = prove
 (`!(pc:num) (a:int64) n.
     nonoverlapping (word pc:int64, 4793) (a, n)
     ==> nonoverlapping (word (pc + 0xb18):int64, 431) (a, n)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let UNPACK_GC_NONOVERLAP_TAC : tactic =
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[gc_nonoverlap; LET_DEF; LET_END_DEF] o
    check (fun th -> can (find_term ((=) `gc_nonoverlap`)) (concl th))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[possible_nonoverlap; unify_nonoverlap; LET_DEF; LET_END_DEF] o
    check (fun th -> can (find_term ((=) `possible_nonoverlap`)) (concl th))) THEN
  EVERY_ASSUM (fun th ->
    if can (MATCH_MP GC_NONOVERLAP_SLICE) th
    then ASSUME_TAC (MATCH_MP GC_NONOVERLAP_SLICE th)
    else ALL_TAC) THEN
  TRY (FIRST_ASSUM (fun hp ->
    if is_eq (concl hp) && lhs (concl hp) = `pc + 0xb18`
    then RULE_ASSUM_TAC (fun th -> if concl th = concl hp then th else REWRITE_RULE[hp] th)
    else fail()));;

(* Generic preservation tactic for all read-only guard_count structures across
   local writes or same/possible subcalls. *)
let GC_PRESERVE_MEM_EQ_TAC : tactic =
  fun (asl, w as gl) ->
    let sN = rand w in
    let mc_th = tryfind (fun (_, th) ->
      let c = concl th in
      if is_comb c && rand c = sN &&
         can (find_term (fun t -> is_const t && fst (dest_const t) = "MAYCHANGE")) c
      then th else fail()) asl in
    let s0 = rand (rator (concl mc_th)) in
    (SUBGOAL_THEN (mk_eq (mk_comb (`read (memory:(x86state,int64->byte)component)`, sN),
                          mk_comb (`read (memory:(x86state,int64->byte)component)`, s0)))
       ASSUME_TAC THENL
     [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
      FIRST [MATCH_MP_TAC VM_DAG_MEM_EQ_MEM; MATCH_MP_TAC TRAIL_MEM_EQ_MEM;
             MATCH_MP_TAC SEEN_MEM_EQ_MEM; MATCH_MP_TAC PAIRS_MEM_EQ_MEM;
             MATCH_MP_TAC SEP_ARRAYS_MEM_EQ_MEM; MATCH_MP_TAC SLOT_MEM_EQ_MEM;
             MATCH_MP_TAC BUCKET_MEM_EQ_MEM] THEN
      EXISTS_TAC s0 THEN ASM_REWRITE_TAC[]]) gl;;

let GC_PRESERVE_MEM_TAC : tactic =
  REWRITE_TAC (stack_frame_rews `272`) THEN
  RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `272`)) THEN
  REPEAT CONJ_TAC THEN
  TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
  TRY (EXPAND_TAC "pc_gc" THEN WORD_PC_TAC THEN NO_TAC) THEN
  TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY (GC_PRESERVE_MEM_EQ_TAC THEN NO_TAC) THEN
  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
         check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
       REWRITE_TAC[vm_dag_mem; LET_DEF; LET_END_DEF] THEN
       REPEAT CONJ_TAC THEN
       TRY (ASM_SIMP_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN NO_TAC) THEN
       TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
       TRY (X_GEN_TAC `w_gc:int32` THEN DISCH_TAC THEN
            SUBGOAL_THEN `40 * val (w_gc:int32) + 40 <= 40 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
            REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
       TRY (X_GEN_TAC `k_gc:int64` THEN DISCH_TAC THEN
            SUBGOAL_THEN `4 * val (k_gc:int64) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
            PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
       TRY (X_GEN_TAC `k_gc:int64` THEN DISCH_TAC THEN
            SUBGOAL_THEN `4 * val (k_gc:int64) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
            PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
       TRY (X_GEN_TAC `j_gc:int32` THEN DISCH_TAC THEN
            SUBGOAL_THEN `4 * val (j_gc:int32) + 4 <= 4 * nargv` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
            PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC TRAIL_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
       X_GEN_TAC `j_gc:num` THEN DISCH_TAC THEN
       SUBGOAL_THEN `8 * j_gc + 4 <= 8 * val (captrail:int64) /\ (8 * j_gc + 4) + 4 <= 8 * val (captrail:int64)`
         STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[seen_mem] o
         check (fun th -> can (find_term ((=) `seen_mem`)) (concl th))) THEN
       REWRITE_TAC[seen_mem] THEN X_GEN_TAC `w_gc:int32` THEN DISCH_TAC THEN
       SUBGOAL_THEN `4 * val (w_gc:int32) + 4 <= 4 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
       X_GEN_TAC `psl_gc:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
       SUBGOAL_THEN `16 * val (psl_gc:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
       [UNDISCH_TAC `val (psl_gc:int64) <= val (mask:int64)` THEN ARITH_TAC; ALL_TAC] THEN
       CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (REWRITE_TAC[sep_arrays_mem; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC SEP_ARRAYS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN
       REPEAT CONJ_TAC THEN
       TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
       TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
       TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
       TRY (X_GEN_TAC `j_gc:num` THEN DISCH_TAC THEN
            SUBGOAL_THEN `8 * j_gc + 4 <= 8 * val (captrail:int64) /\ (8 * j_gc + 4) + 4 <= 8 * val (captrail:int64)`
              STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
            CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
       TRY (X_GEN_TAC `v_gc:int32` THEN DISCH_TAC THEN
            SUBGOAL_THEN `4 * val (v_gc:int32) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
            PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
       TRY (X_GEN_TAC `v_gc:int32` THEN DISCH_TAC THEN
            SUBGOAL_THEN `4 * val (v_gc:int32) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
            PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
       TRY (X_GEN_TAC `wi_gc:int32` THEN DISCH_TAC THEN
            SUBGOAL_THEN `8 * val (wi_gc:int32) + 4 <= 8 * nws /\ (8 * val wi_gc + 4) + 4 <= 8 * nws`
              STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
            CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
       TRY (X_GEN_TAC `didx_gc:int32` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
            SUBGOAL_THEN `16 * val (didx_gc:int32) + 16 <= 16 * nds` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
            REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN NO_TAC) THEN
  TRY (REWRITE_TAC[slot_mem; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC SLOT_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
       X_GEN_TAC `sidx_gc:int32` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
       SUBGOAL_THEN `40 * val (sidx_gc:int32) + 40 <= 40 * nslots` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (REWRITE_TAC[bucket_mem; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC BUCKET_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
       X_GEN_TAC `bi_gc:int32` THEN DISCH_TAC THEN
       SUBGOAL_THEN `16 * val (bi_gc:int32) + 16 <= 16 * nbuckets` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (STACK_MAYCHANGE_TAC `272` THEN NO_TAC) THEN
  TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC);;

let GC_RO_FINISH_TAC : tactic =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
  TRY (EXPAND_TAC "pc_gc" THEN WORD_PC_TAC THEN NO_TAC) THEN
  TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (STACK_MAYCHANGE_TAC `272` THEN NO_TAC) THEN
  TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC);;

(* Helper: preserve all memory predicates when no memory was modified (or via GC_PRESERVE_MEM_TAC). *)
let PREP_GC_LOCAL_SLOTS_TAC : tactic =
  SUBGOAL_THEN
    `word_sub (stackpointer:int64) (word 84) = word_add (word_sub stackpointer (word 88)) (word 4) /\
     word_sub (stackpointer:int64) (word 80) = word_add (word_sub stackpointer (word 88)) (word 8) /\
     word_sub (stackpointer:int64) (word 76) = word_add (word_sub stackpointer (word 88)) (word 12) /\
     word_sub (stackpointer:int64) (word 72) = word_add (word_sub stackpointer (word 88)) (word 16) /\
     word_sub (stackpointer:int64) (word 64) = word_add (word_sub stackpointer (word 88)) (word 24) /\
     word_sub (stackpointer:int64) (word 56) = word_add (word_sub stackpointer (word 88)) (word 32)`
    (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL
  [REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE; ALL_TAC];;

let GC_LOCAL_FINISH_TAC : tactic =
  NORM_STACK_ASSUMS_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ESI; EDX; ECX; R8D; READ_COMPONENT_COMPOSE; READ_BOTTOM_32_ZX;
                  bottom_32; bottomhalf; READ_SUBWORD; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32;
                  WORD_XOR_REFL; WORD_ZX_0] THEN
  REWRITE_TAC (stack_frame_rews `272`) THEN
  RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `272`)) THEN
  GC_PRESERVE_MEM_TAC;;

(* Helper sublemma for .Lgc_advance (0xc36 -> 0xb93):
   loads next slot id (sl_hnext cur if head_open = 0 else sl_next cur) into %r12d. *)
let TCALC_X86_GUARD_COUNT_ADVANCE = prove
 (`!pc vm sl nslots sl_label sl_schema sl_space sl_next sl_hnext
    head_open cur stackpointer.
     val (cur:int32) < nslots /\
     40 * nslots <= 2 EXP 64
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0xc36) /\
               read RSP s = word_sub stackpointer (word 88) /\
               read RBX s = vm /\
               read R12 s = word_zx cur /\
               read (memory :> bytes32 (word_sub stackpointer (word 88))) s = head_open /\
               read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s)
          (\s. read RIP s = word (pc + 0xb93) /\
               read R12 s = word_zx (if head_open = word 0 then sl_hnext cur else sl_next cur))
          (MAYCHANGE [RIP; RAX; R12; R14] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN
  ASM_CASES_TAC `head_open:int32 = word 0` THENL [
    ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[slot_mem; LET_DEF; LET_END_DEF] o
      check (fun th -> can (find_term ((=) `slot_mem`)) (concl th))) THEN
    INST_ASSUM_TAC `cur:int32` (fun tm -> can (find_term ((=) `sl_hnext:int32->int32`)) tm) THEN
    ABBREV_TAC `slot_cur:int64 = word_add sl (word (40 * val (cur:int32)))` THEN
    ABBREV_TAC `pc_gc = pc + 0xb18` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0x11e)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 286 = pc + 3126`]; ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--4) THEN
    SUBGOAL_THEN `read R14 s4 = slot_cur`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read R14 s4` then h else th)) THENL
    [EXPAND_TAC "slot_cur" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX_SL]; ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (5--6) THEN
    RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
    X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (7--8) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "pc_gc" THEN WORD_PC_TAC;
    ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[slot_mem; LET_DEF; LET_END_DEF] o
      check (fun th -> can (find_term ((=) `slot_mem`)) (concl th))) THEN
    INST_ASSUM_TAC `cur:int32` (fun tm -> can (find_term ((=) `sl_next:int32->int32`)) tm) THEN
    ABBREV_TAC `slot_cur:int64 = word_add sl (word (40 * val (cur:int32)))` THEN
    ABBREV_TAC `pc_gc = pc + 0xb18` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0x11e)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 286 = pc + 3126`]; ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--4) THEN
    SUBGOAL_THEN `read R14 s4 = slot_cur`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read R14 s4` then h else th)) THENL
    [EXPAND_TAC "slot_cur" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX_SL]; ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (5--6) THEN
    RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
    X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (7--8) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "pc_gc" THEN WORD_PC_TAC
  ]);;

(* Main loop invariant for .Lgc_loop (0xb93 -> 0xcb8). *)
let TCALC_X86_GUARD_COUNT_LOOP = prove
 (`!nsteps pc vm nodes argv bind_p env_p trail seen work pairs ds ws watched watched_env sl bk
    nnodes nargv capbind capenv captrail capwork mask nds nws nslots nbuckets
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first
    deref_d acyc_d same_d watch_d fuel_en usteps same_steps
    head_open space pattern expected is_any r13_in
    bind_fn env_fn ntrail sep_mark trail_slot trail_old
    cur phase def_cnt seengen seen_fn pairgen pkey_fn pgen_fn fuel stackpointer.
     guard_count_halts_aux nsteps
       nnodes nargv nds nws nslots nbuckets
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       capbind capenv captrail deref_d acyc_d same_d watch_d
       watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
       sl_label sl_schema sl_space sl_next sl_hnext bk_first
       fuel_en capwork mask usteps same_steps
       head_open space pattern expected is_any (word_zx (r13_in:int64):int32)
       bind_fn env_fn ntrail sep_mark trail_slot trail_old
       cur phase def_cnt seengen seen_fn pairgen pkey_fn pgen_fn fuel /\
     vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
               bind_fn env_fn argv_fn (deref_d bind_fn env_fn) /\
     val (pattern:int32) < nnodes /\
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
     gc_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                   ds ws watched watched_env sl bk
                   nnodes nargv capbind capenv captrail capwork mask
                   nds nws nslots nbuckets stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0xb93) /\
               read RSP s = word_sub stackpointer (word 88) /\
               read RBX s = vm /\
               read R12 s = word_zx (cur:int32) /\
               read R13 s = (r13_in:int64) /\
               read (memory :> bytes32 (word_sub stackpointer (word 88))) s = head_open /\
               read (memory :> bytes32 (word_sub stackpointer (word 84))) s = space /\
               read (memory :> bytes32 (word_sub stackpointer (word 80))) s = pattern /\
               read (memory :> bytes32 (word_sub stackpointer (word 76))) s = is_any /\
               read (memory :> bytes64 (word_sub stackpointer (word 72))) s = expected /\
               read (memory :> bytes64 (word_sub stackpointer (word 64))) s = def_cnt /\
               read (memory :> bytes32 (word_sub stackpointer (word 56))) s = phase /\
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
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               trail_mem trail (val ntrail) trail_slot trail_old s /\
               seen_mem seen nnodes seen_fn s /\
               pairs_mem pairs mask pkey_fn pgen_fn s /\
               sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                              trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s)
          (\s. let res = guard_count_loop_aux nsteps
                           kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                           capbind capenv captrail deref_d acyc_d same_d watch_d
                           watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                           sl_label sl_schema sl_space sl_next sl_hnext bk_first
                           fuel_en capwork mask usteps same_steps
                           head_open space pattern expected is_any (word_zx (r13_in:int64):int32)
                           bind_fn env_fn ntrail sep_mark trail_slot trail_old
                           cur phase def_cnt seengen seen_fn pairgen pkey_fn pgen_fn fuel in
               read RIP s = word (pc + 0xcb8) /\
               read RSP s = word_sub stackpointer (word 88) /\
               read RAX s = FST res /\
               read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
               read (memory :> bytes32 (word_add vm (word 168))) s = FST (SND res) /\
               read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND (SND (SND res))) /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND (SND (SND (SND res))))) /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               trail_mem trail (val ntrail) trail_slot trail_old s /\
               seen_mem seen nnodes (FST (SND (SND res))) s /\
               pairs_mem pairs mask (FST (SND (SND (SND (SND res)))))
                                    (FST (SND (SND (SND (SND (SND res)))))) s /\
               sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                              trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s)
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R14; R15] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes (word_sub stackpointer (word 272), 184);
                      memory :> bytes (word_sub stackpointer (word 64), 12);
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
    REPEAT GEN_TAC THEN REWRITE_TAC[guard_count_halts_aux];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
    ABBREV_TAC `prim_bk:int32 = word_zx (r13_in:int64)` THEN
    (* Case 1: cur = TR_NIL (0xffffffff) *)
    ASM_CASES_TAC `cur:int32 = word 0xffffffff` THENL [
      ASM_CASES_TAC `head_open:int32 = word 0 /\ phase:int32 = word 0 /\ ~(prim_bk:int32 = word 0)` THENL [
        (* Switch from primary bucket to open bucket 0 (phase 0 -> 1) -> IH *)
        POP_ASSUM STRIP_ASSUME_TAC THEN
        SUBGOAL_THEN `0 < nbuckets` ASSUME_TAC THENL
        [FIRST_ASSUM (MP_TAC o REWRITE_RULE[guard_count_halts_aux; LET_DEF; LET_END_DEF] o
           check (fun th -> can (find_term ((=) `guard_count_halts_aux`)) (concl th))) THEN
         ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[guard_count_loop_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
        ENSURES_SEQUENCE_TAC `pc + 0xb93`
         `\s. read RSP s = word_sub stackpointer (word 88) /\
              read RBX s = vm /\
              read R12 s = word_zx (bk_first (word 0)) /\
              read R13 s = (r13_in:int64) /\
              read (memory :> bytes32 (word_sub stackpointer (word 88))) s = head_open /\
              read (memory :> bytes32 (word_sub stackpointer (word 84))) s = space /\
              read (memory :> bytes32 (word_sub stackpointer (word 80))) s = pattern /\
              read (memory :> bytes32 (word_sub stackpointer (word 76))) s = is_any /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = expected /\
              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = def_cnt /\
              read (memory :> bytes32 (word_sub stackpointer (word 56))) s = word 1 /\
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
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
              trail_mem trail (val ntrail) trail_slot trail_old s /\
              seen_mem seen nnodes seen_fn s /\
              pairs_mem pairs mask pkey_fn pgen_fn s /\
              sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                             trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
              slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
              bucket_mem bk nbuckets bk_first s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
          UNPACK_GC_NONOVERLAP_TAC THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[bucket_mem] o
            check (fun th -> can (find_term ((=) `bucket_mem`)) (concl th))) THEN
          SUBGOAL_THEN `read (memory :> bytes32 bk) s0 = (bk_first:int32->int32) (word 0)` ASSUME_TAC THENL
          [FIRST_ASSUM (fun th ->
             if is_forall (concl th) && can (find_term ((=) `bk_first:int32->int32`)) (concl th)
             then MATCH_MP_TAC (REWRITE_RULE[VAL_WORD_0; MULT_CLAUSES; WORD_ADD_0] (SPEC `word 0:int32` th))
             else fail()) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          ABBREV_TAC `pc_gc = pc + 0xb18` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0x7b)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 123 = pc + 2963`]; ALL_TAC] THEN
          PREP_GC_LOCAL_SLOTS_TAC THEN
          X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
          X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (3--4) THEN
          RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
          X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (5--6) THEN
          RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
          X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (7--8) THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
          X86_STEP_NORM_TAC TCALC_X86_GUARD_COUNT_EXEC 9 THEN
          X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (10--12) THEN
          GC_LOCAL_FINISH_TAC;
          FIRST_X_ASSUM (MP_TAC o SPECL
            [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
             `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`; `ds:int64`; `ws:int64`;
             `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
             `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
             `capwork:int64`; `mask:int64`; `nds:num`; `nws:num`;
             `nslots:num`; `nbuckets:num`;
             `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
             `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
             `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
             `ws_diseq:int32->int32`; `ws_next:int32->int32`;
             `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
             `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
             `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`;
             `deref_d:(int64->int32)->(int64->int32)->int32->num`;
             `acyc_d:(int64->int32)->(int64->int32)->num->num`;
             `same_d:(int64->int32)->(int64->int32)->int32->int32->num`;
             `watch_d:(int64->int32)->(int64->int32)->num->num`;
             `fuel_en:int32`; `usteps:int32->int32->num`; `same_steps:int32->int32->num`;
             `head_open:int32`; `space:int32`; `pattern:int32`; `expected:int64`;
             `is_any:int32`; `r13_in:int64`;
             `bind_fn:int64->int32`; `env_fn:int64->int32`; `ntrail:int64`; `sep_mark:int32`; `trail_slot:num->int32`; `trail_old:num->int32`;
             `(bk_first:int32->int32) (word 0)`; `word 1:int32`; `def_cnt:int64`;
             `seengen:int32`; `seen_fn:int32->int32`; `pairgen:int32`;
             `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`; `stackpointer:int64`]) THEN
          ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
          ANTS_TAC THENL [
            FIRST_ASSUM (MP_TAC o REWRITE_RULE[guard_count_halts_aux; LET_DEF; LET_END_DEF] o
              check (fun th -> can (find_term ((=) `guard_count_halts_aux`)) (concl th))) THEN
            ASM_REWRITE_TAC[] THEN SIMP_TAC[];
            DISCH_THEN ACCEPT_TAC
          ]
        ];
        (* Finish: reach .Lgc_finish (a21) -> return 0 (if is_any<>0) or (def_cnt=expected) *)
        REWRITE_TAC[guard_count_loop_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_SEQUENCE_TAC `pc + 0xc84`
         `\s. read RSP s = word_sub stackpointer (word 88) /\
              read (memory :> bytes32 (word_sub stackpointer (word 76))) s = is_any /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = expected /\
              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = def_cnt /\
              read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
              read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
              read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
              trail_mem trail (val ntrail) trail_slot trail_old s /\
              seen_mem seen nnodes seen_fn s /\
              pairs_mem pairs mask pkey_fn pgen_fn s /\
              sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                             trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
              slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
              bucket_mem bk nbuckets bk_first s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
          ABBREV_TAC `pc_gc = pc + 0xb18` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0x7b)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 123 = pc + 2963`]; ALL_TAC] THEN
          PREP_GC_LOCAL_SLOTS_TAC THEN
          X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
          ASM_CASES_TAC `head_open:int32 = word 0` THENL [
            X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
            ASM_CASES_TAC `phase:int32 = word 0` THENL [
              SUBGOAL_THEN `prim_bk:int32 = word 0` ASSUME_TAC THENL
              [UNDISCH_TAC `~(head_open:int32 = word 0 /\ phase:int32 = word 0 /\ ~(prim_bk:int32 = word 0))` THEN
               ASM_REWRITE_TAC[]; ALL_TAC] THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (5--6) THEN
              RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (7--8) THEN
              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
              GC_LOCAL_FINISH_TAC;
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (5--6) THEN
              RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
              GC_LOCAL_FINISH_TAC
            ];
            X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
            GC_LOCAL_FINISH_TAC
          ];
          (* .Lgc_finish (a21 -> a55) *)
          ASM_CASES_TAC `is_any:int32 = word 0` THENL [
            ASM_REWRITE_TAC[] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
            ABBREV_TAC `pc_gc = pc + 0xb18` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0x16c)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 364 = pc + 3204`]; ALL_TAC] THEN
            PREP_GC_LOCAL_SLOTS_TAC THEN
            X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
            X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (3--7) THEN
            NORM_STACK_ASSUMS_TAC THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ; SETE_ZBL_64] THEN
            REWRITE_TAC (stack_frame_rews `272`) THEN
            RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `272`)) THEN
            GC_PRESERVE_MEM_TAC;
            ASM_REWRITE_TAC[] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
            ABBREV_TAC `pc_gc = pc + 0xb18` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0x16c)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 364 = pc + 3204`]; ALL_TAC] THEN
            PREP_GC_LOCAL_SLOTS_TAC THEN
            X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
            X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (3--4) THEN
            GC_LOCAL_FINISH_TAC
          ]
        ]
      ];
      (* Case 2: cur <> TR_NIL -> fuel tick *)
      ASM_CASES_TAC `~(fuel_en:int32 = word 0) /\ fuel:int64 = word 0` THENL [
        POP_ASSUM STRIP_ASSUME_TAC THEN
        REWRITE_TAC[guard_count_loop_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
        ABBREV_TAC `pc_gc = pc + 0xb18` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0x7b)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 123 = pc + 2963`]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
        X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (3--4) THEN
        RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
        X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (5--7) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
        X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (8--9) THEN
        GC_LOCAL_FINISH_TAC;
        (* Fuel passes: sequence at pc + 0xbc0 (.Lgc_no_fuel) *)
        SUBGOAL_THEN `val (cur:int32) < nslots` ASSUME_TAC THENL
        [FIRST_ASSUM (MP_TAC o REWRITE_RULE[guard_count_halts_aux; LET_DEF; LET_END_DEF] o
           check (fun th -> can (find_term ((=) `guard_count_halts_aux`)) (concl th))) THEN
         ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
        ABBREV_TAC `fuel1:int64 = if ~(fuel_en:int32 = word 0) then word_sub fuel (word 1) else fuel` THEN
        ENSURES_SEQUENCE_TAC `pc + 0xbc0`
         `\s. read RSP s = word_sub stackpointer (word 88) /\
              read RBX s = vm /\
              read R12 s = word_zx (cur:int32) /\
              read R13 s = (r13_in:int64) /\
              read (memory :> bytes32 (word_sub stackpointer (word 88))) s = head_open /\
              read (memory :> bytes32 (word_sub stackpointer (word 84))) s = space /\
              read (memory :> bytes32 (word_sub stackpointer (word 80))) s = pattern /\
              read (memory :> bytes32 (word_sub stackpointer (word 76))) s = is_any /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = expected /\
              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = def_cnt /\
              read (memory :> bytes32 (word_sub stackpointer (word 56))) s = phase /\
              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
              read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
              read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
              read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
              trail_mem trail (val ntrail) trail_slot trail_old s /\
              seen_mem seen nnodes seen_fn s /\
              pairs_mem pairs mask pkey_fn pgen_fn s /\
              sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                             trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
              slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
              bucket_mem bk nbuckets bk_first s` THEN
        CONJ_TAC THENL [
          ASM_CASES_TAC `fuel_en:int32 = word 0` THENL [
            SUBGOAL_THEN `fuel1:int64 = fuel` ASSUME_TAC THENL
            [EXPAND_TAC "fuel1" THEN REWRITE_TAC[ASSUME `fuel_en:int32 = word 0`]; ALL_TAC] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
            ABBREV_TAC `pc_gc = pc + 0xb18` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0x7b)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 123 = pc + 2963`]; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
            X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
            GC_LOCAL_FINISH_TAC;
            SUBGOAL_THEN `~(fuel:int64 = word 0) /\ fuel1:int64 = word_sub fuel (word 1)` STRIP_ASSUME_TAC THENL
            [CONJ_TAC THENL
             [UNDISCH_TAC `~(~(fuel_en:int32 = word 0) /\ fuel:int64 = word 0)` THEN ASM_REWRITE_TAC[];
              EXPAND_TAC "fuel1" THEN REWRITE_TAC[ASSUME `~(fuel_en:int32 = word 0)`]]; ALL_TAC] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
            UNPACK_GC_NONOVERLAP_TAC THEN
            ABBREV_TAC `pc_gc = pc + 0xb18` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0x7b)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 123 = pc + 2963`]; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
            X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
            X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (5--7) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (8--9) THEN
            GC_LOCAL_FINISH_TAC
          ];
          (* At pc + 0xbc0: space filter + schema check *)
          ABBREV_TAC `next_cur:int32 = if (head_open:int32) = word 0 then (sl_hnext:int32->int32) cur else sl_next cur` THEN
          (* Helper tactic to advance from 0xc36 -> 0xb93 and apply IH *)
          let advance_to_ih_tac dc_tm sg_tm sn_tm pg_tm pk_tm pga_tm fl_tm =
            ENSURES_SEQUENCE_TAC `pc + 0xb93`
             (subst [dc_tm,`dc__:int64`; sg_tm,`sg__:int32`; sn_tm,`sn__:int32->int32`;
                     pg_tm,`pg__:int32`; pk_tm,`pk__:int64->int64`; pga_tm,`pga__:int64->int32`;
                     fl_tm,`fl__:int64`]
              `\s. read RSP s = word_sub stackpointer (word 88) /\
                   read RBX s = vm /\
                   read R12 s = word_zx (next_cur:int32) /\
                   read R13 s = (r13_in:int64) /\
                   read (memory :> bytes32 (word_sub stackpointer (word 88))) s = head_open /\
                   read (memory :> bytes32 (word_sub stackpointer (word 84))) s = space /\
                   read (memory :> bytes32 (word_sub stackpointer (word 80))) s = pattern /\
                   read (memory :> bytes32 (word_sub stackpointer (word 76))) s = is_any /\
                   read (memory :> bytes64 (word_sub stackpointer (word 72))) s = expected /\
                   read (memory :> bytes64 (word_sub stackpointer (word 64))) s = (dc__:int64) /\
                   read (memory :> bytes32 (word_sub stackpointer (word 56))) s = phase /\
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
                   vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                              kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                   trail_mem trail (val ntrail) trail_slot trail_old s /\
                   seen_mem seen nnodes (sn__:int32->int32) s /\
                   pairs_mem pairs mask (pk__:int64->int64) (pga__:int64->int32) s /\
                   sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                  trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                   slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                   bucket_mem bk nbuckets bk_first s`) THEN
            CONJ_TAC THENL [
              MP_TAC (SPECL [`pc:num`; `vm:int64`; `sl:int64`; `nslots:num`;
                             `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
                             `sl_next:int32->int32`; `sl_hnext:int32->int32`;
                             `head_open:int32`; `cur:int32`; `stackpointer:int64`]
                            TCALC_X86_GUARD_COUNT_ADVANCE) THEN
              ASM_REWRITE_TAC[SOME_FLAGS] THEN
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
                TRY (UNABBREV_TAC "next_cur" THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (FIRST [MATCH_MP_TAC VM_DAG_MEM_EQ_MEM; MATCH_MP_TAC TRAIL_MEM_EQ_MEM;
                            MATCH_MP_TAC SEEN_MEM_EQ_MEM; MATCH_MP_TAC PAIRS_MEM_EQ_MEM;
                            MATCH_MP_TAC SEP_ARRAYS_MEM_EQ_MEM; MATCH_MP_TAC SLOT_MEM_EQ_MEM;
                            MATCH_MP_TAC BUCKET_MEM_EQ_MEM] THEN
                     EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC)
              ];
              FIRST_X_ASSUM (MP_TAC o SPECL
                [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                 `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`; `ds:int64`; `ws:int64`;
                 `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
                 `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
                 `capwork:int64`; `mask:int64`; `nds:num`; `nws:num`;
                 `nslots:num`; `nbuckets:num`;
                 `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                 `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                 `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                 `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                 `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                 `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
                 `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`;
                 `deref_d:(int64->int32)->(int64->int32)->int32->num`;
                 `acyc_d:(int64->int32)->(int64->int32)->num->num`;
                 `same_d:(int64->int32)->(int64->int32)->int32->int32->num`;
                 `watch_d:(int64->int32)->(int64->int32)->num->num`;
                 `fuel_en:int32`; `usteps:int32->int32->num`; `same_steps:int32->int32->num`;
                 `head_open:int32`; `space:int32`; `pattern:int32`; `expected:int64`;
                 `is_any:int32`; `r13_in:int64`;
                 `bind_fn:int64->int32`; `env_fn:int64->int32`; `ntrail:int64`; `sep_mark:int32`; `trail_slot:num->int32`; `trail_old:num->int32`;
                 `next_cur:int32`; `phase:int32`; dc_tm;
                 sg_tm; sn_tm; pg_tm; pk_tm; pga_tm; fl_tm; `stackpointer:int64`]) THEN
              ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
              ANTS_TAC THENL [
                FIRST_ASSUM (MP_TAC o REWRITE_RULE[guard_count_halts_aux; LET_DEF; LET_END_DEF] o
                  check (fun th -> can (find_term ((=) `guard_count_halts_aux`)) (concl th))) THEN
                ASM_REWRITE_TAC[] THEN SIMP_TAC[];
                DISCH_THEN ACCEPT_TAC
              ]
            ] in
          ASM_CASES_TAC `~(space:int32 = word 0xffffffff) /\ ~((sl_space:int32->int32) cur = space)` THENL [
            (* Space mismatch -> jump to 0xc36 (.Lgc_advance) *)
            POP_ASSUM STRIP_ASSUME_TAC THEN
            REWRITE_TAC[guard_count_loop_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
            ENSURES_SEQUENCE_TAC `pc + 0xc36`
             `\s. read RSP s = word_sub stackpointer (word 88) /\
                  read RBX s = vm /\
                  read R12 s = word_zx (cur:int32) /\
                  read R13 s = (r13_in:int64) /\
                  read (memory :> bytes32 (word_sub stackpointer (word 88))) s = head_open /\
                  read (memory :> bytes32 (word_sub stackpointer (word 84))) s = space /\
                  read (memory :> bytes32 (word_sub stackpointer (word 80))) s = pattern /\
                  read (memory :> bytes32 (word_sub stackpointer (word 76))) s = is_any /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = expected /\
                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = def_cnt /\
                  read (memory :> bytes32 (word_sub stackpointer (word 56))) s = phase /\
                  read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                  read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
                  read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                             kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                  trail_mem trail (val ntrail) trail_slot trail_old s /\
                  seen_mem seen nnodes seen_fn s /\
                  pairs_mem pairs mask pkey_fn pgen_fn s /\
                  sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                 trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                  slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                  bucket_mem bk nbuckets bk_first s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
              FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[slot_mem; LET_DEF; LET_END_DEF] o
                check (fun th -> can (find_term ((=) `slot_mem`)) (concl th))) THEN
              INST_ASSUM_TAC `cur:int32` (fun tm -> can (find_term ((=) `sl_space:int32->int32`)) tm) THEN
              ABBREV_TAC `slot_cur:int64 = word_add sl (word (40 * val (cur:int32)))` THEN
              ABBREV_TAC `pc_gc = pc + 0xb18` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0xa8)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 168 = pc + 3008`]; ALL_TAC] THEN
              PREP_GC_LOCAL_SLOTS_TAC THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--4) THEN
              SUBGOAL_THEN `read R14 s4 = slot_cur`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read R14 s4` then h else th)) THENL
              [EXPAND_TAC "slot_cur" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX_SL]; ALL_TAC] THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (5--7) THEN
              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (8--9) THEN
              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
              GC_LOCAL_FINISH_TAC;
              advance_to_ih_tac `def_cnt:int64` `seengen:int32` `seen_fn:int32->int32`
                                `pairgen:int32` `pkey_fn:int64->int64` `pgen_fn:int64->int32` `fuel1:int64`
            ];
            (* Space matches -> sequence at pc + 0xbde (.Lgc_space_ok) *)
            ENSURES_SEQUENCE_TAC `pc + 0xbde`
             `\s. read RSP s = word_sub stackpointer (word 88) /\
                  read RBX s = vm /\
                  read R12 s = word_zx (cur:int32) /\
                  read R13 s = (r13_in:int64) /\
                  read R14 s = word_add sl (word (40 * val (cur:int32))) /\
                  read (memory :> bytes32 (word_sub stackpointer (word 88))) s = head_open /\
                  read (memory :> bytes32 (word_sub stackpointer (word 84))) s = space /\
                  read (memory :> bytes32 (word_sub stackpointer (word 80))) s = pattern /\
                  read (memory :> bytes32 (word_sub stackpointer (word 76))) s = is_any /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = expected /\
                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = def_cnt /\
                  read (memory :> bytes32 (word_sub stackpointer (word 56))) s = phase /\
                  read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                  read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
                  read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                             kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                  trail_mem trail (val ntrail) trail_slot trail_old s /\
                  seen_mem seen nnodes seen_fn s /\
                  pairs_mem pairs mask pkey_fn pgen_fn s /\
                  sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                 trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                  slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                  bucket_mem bk nbuckets bk_first s` THEN
            CONJ_TAC THENL [
              ASM_CASES_TAC `space:int32 = word 0xffffffff` THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
                ABBREV_TAC `pc_gc = pc + 0xb18` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0xa8)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 168 = pc + 3008`]; ALL_TAC] THEN
                PREP_GC_LOCAL_SLOTS_TAC THEN
                X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--4) THEN
                SUBGOAL_THEN `read R14 s4 = word_add sl (word (40 * val (cur:int32)))`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read R14 s4` then h else th)) THENL
                [ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX_SL]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (5--7) THEN
                RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
                GC_LOCAL_FINISH_TAC;
                SUBGOAL_THEN `(sl_space:int32->int32) cur = space` ASSUME_TAC THENL
                [UNDISCH_TAC `~(~(space:int32 = word 0xffffffff) /\ ~((sl_space:int32->int32) cur = space))` THEN
                 ASM_REWRITE_TAC[]; ALL_TAC] THEN
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[slot_mem; LET_DEF; LET_END_DEF] o
                  check (fun th -> can (find_term ((=) `slot_mem`)) (concl th))) THEN
                INST_ASSUM_TAC `cur:int32` (fun tm -> can (find_term ((=) `sl_space:int32->int32`)) tm) THEN
                ABBREV_TAC `slot_cur:int64 = word_add sl (word (40 * val (cur:int32)))` THEN
                ABBREV_TAC `pc_gc = pc + 0xb18` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0xa8)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 168 = pc + 3008`]; ALL_TAC] THEN
                PREP_GC_LOCAL_SLOTS_TAC THEN
                X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--4) THEN
                SUBGOAL_THEN `read R14 s4 = slot_cur`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read R14 s4` then h else th)) THENL
                [EXPAND_TAC "slot_cur" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX_SL]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (5--7) THEN
                RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
                X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (8--9) THEN
                RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
                GC_LOCAL_FINISH_TAC
              ];
              (* At pc + 0xbde: schema check *)
              ASM_CASES_TAC `(sl_schema:int32->int32) cur = word 0` THENL [
                (* Non-schema slot: CALL tcalc_x86_same(vm, pattern, lbl) -> pc + 0xbfc *)
                ABBREV_TAC `lbl:int32 = (sl_label:int32->int32) cur` THEN
                SUBGOAL_THEN `val (lbl:int32) < nnodes` ASSUME_TAC THENL
                [FIRST_ASSUM (MP_TAC o REWRITE_RULE[guard_count_halts_aux; LET_DEF; LET_END_DEF] o
                   check (fun th -> can (find_term ((=) `guard_count_halts_aux`)) (concl th))) THEN
                 ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
                ABBREV_TAC `sres = same_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                             capbind capenv (deref_d bind_fn env_fn) fuel_en capwork mask pairgen
                                             (same_steps pattern lbl) pattern lbl pkey_fn pgen_fn fuel1` THEN
                ABBREV_TUPLE_TAC "sres" ["src"; "pairgen1"; "pkey1"; "pgen1"; "fuel2"] THEN
                ENSURES_SEQUENCE_TAC `pc + 0xbfc`
                 `\s. read RSP s = word_sub stackpointer (word 88) /\
                      read RBX s = vm /\
                      read RAX s = src /\
                      read R12 s = word_zx (cur:int32) /\
                      read R13 s = (r13_in:int64) /\
                      read R15 s = word_zx (lbl:int32) /\
                      read (memory :> bytes32 (word_sub stackpointer (word 88))) s = head_open /\
                      read (memory :> bytes32 (word_sub stackpointer (word 84))) s = space /\
                      read (memory :> bytes32 (word_sub stackpointer (word 80))) s = pattern /\
                      read (memory :> bytes32 (word_sub stackpointer (word 76))) s = is_any /\
                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = expected /\
                      read (memory :> bytes64 (word_sub stackpointer (word 64))) s = def_cnt /\
                      read (memory :> bytes32 (word_sub stackpointer (word 56))) s = phase /\
                      read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                      read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                      read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                      read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                      read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                      read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                      read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
                      read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                      read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                      read (memory :> bytes64 (word_add vm (word 144))) s = fuel2 /\
                      read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                      read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                      read (memory :> bytes32 (word_add vm (word 172))) s = pairgen1 /\
                      read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                      vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                 kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                      trail_mem trail (val ntrail) trail_slot trail_old s /\
                      seen_mem seen nnodes seen_fn s /\
                      pairs_mem pairs mask pkey1 pgen1 s /\
                      sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                     trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                      slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                      bucket_mem bk nbuckets bk_first s` THEN
                CONJ_TAC THENL [
                  ENSURES_SEQUENCE_TAC `pc + 0x43a`
                   `\s. read RSP s = word_sub stackpointer (word 96) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0xbfc) /\
                        read RDI s = vm /\
                        read ESI s = pattern /\
                        read EDX s = lbl /\
                        read RBX s = vm /\
                        read R12 s = word_zx (cur:int32) /\
                        read R13 s = (r13_in:int64) /\
                        read R15 s = word_zx (lbl:int32) /\
                        read (memory :> bytes32 (word_sub stackpointer (word 88))) s = head_open /\
                        read (memory :> bytes32 (word_sub stackpointer (word 84))) s = space /\
                        read (memory :> bytes32 (word_sub stackpointer (word 80))) s = pattern /\
                        read (memory :> bytes32 (word_sub stackpointer (word 76))) s = is_any /\
                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = expected /\
                        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = def_cnt /\
                        read (memory :> bytes32 (word_sub stackpointer (word 56))) s = phase /\
                        read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                        read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                        read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
                        read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                        read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                        read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                   kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                        trail_mem trail (val ntrail) trail_slot trail_old s /\
                        seen_mem seen nnodes seen_fn s /\
                        pairs_mem pairs mask pkey_fn pgen_fn s /\
                        sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                       trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                        slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                        bucket_mem bk nbuckets bk_first s` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
                    UNPACK_GC_NONOVERLAP_TAC THEN
                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[slot_mem; LET_DEF; LET_END_DEF] o
                      check (fun th -> can (find_term ((=) `slot_mem`)) (concl th))) THEN
                    INST_ASSUM_TAC `cur:int32` (fun tm -> can (find_term ((=) `sl_schema:int32->int32`)) tm) THEN
                    ABBREV_TAC `slot_cur:int64 = word_add sl (word (40 * val (cur:int32)))` THEN
                    ABBREV_TAC `pc_gc = pc + 0xb18` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0xc6)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 198 = pc + 3038`]; ALL_TAC] THEN
                    PREP_GC_LOCAL_SLOTS_TAC THEN
                    X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
                    X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (3--6) THEN
                    X86_STEP_NORM_TAC TCALC_X86_GUARD_COUNT_EXEC 7 THEN
                    ENSURES_FINAL_STATE_TAC THEN
                    ASM_REWRITE_TAC[ESI; EDX; READ_COMPONENT_COMPOSE; READ_BOTTOM_32_ZX; bottom_32; bottomhalf;
                                    READ_SUBWORD; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                    GC_PRESERVE_MEM_TAC;
                    (* Compositional CALL to TCALC_X86_SAME_CORRECT *)
                    MP_TAC (SPECL
                      [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                       `work:int64`; `pairs:int64`; `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                       `capwork:int64`; `mask:int64`; `kind_fn:int32->byte`; `flags_fn:int32->byte`;
                       `nargs_fn:int32->int32`; `args_fn:int32->int32`; `val_fn:int32->int64`;
                       `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                       `(deref_d:(int64->int32)->(int64->int32)->int32->num) bind_fn env_fn`;
                       `pattern:int32`; `lbl:int32`; `fuel_en:int32`; `pairgen:int32`;
                       `(same_steps:int32->int32->num) pattern lbl`;
                       `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel1:int64`;
                       `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0xbfc):int64`]
                      TCALC_X86_SAME_CORRECT) THEN
                    REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                    ANTS_TAC THENL [
                      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[gc_nonoverlap; LET_DEF; LET_END_DEF] o
                        check (fun th -> can (find_term ((=) `gc_nonoverlap`)) (concl th))) THEN
                      FIRST_ASSUM (MP_TAC o REWRITE_RULE[guard_count_halts_aux; LET_DEF; LET_END_DEF] o
                        check (fun th -> can (find_term ((=) `guard_count_halts_aux`)) (concl th))) THEN
                      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
                      REPEAT CONJ_TAC THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN SAFE_ARITH_TAC;
                      DISCH_THEN (fun th -> ASSUM_LIST (fun asl ->
                        let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
                        MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE abbs th)))) THEN
                      UNPACK_GC_NONOVERLAP_TAC THEN
                      REPEAT CONJ_TAC THENL [
                        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                        SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 96)) (word 64) =
                                      word_sub stackpointer (word 160)` SUBST1_TAC THENL
                        [CONV_TAC WORD_RULE; REWRITE_TAC (stack_frame_rews `272`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC];
                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                        SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 96)) (word 64) =
                                      word_sub stackpointer (word 160)` (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL
                        [CONV_TAC WORD_RULE; ALL_TAC] THEN
                        ASM_REWRITE_TAC[] THEN GC_PRESERVE_MEM_TAC
                      ]
                    ]
                  ];
                  (* Dispatch on src at pc + 0xbfc *)
                  ASM_CASES_TAC `ival (src:int64) < &0` THENL [
                    (* src < 0 -> jump straight to 0xcb8 *)
                    REWRITE_TAC[guard_count_loop_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[FST; SND] THEN
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
                    ABBREV_TAC `pc_gc = pc + 0xb18` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0xe4)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 228 = pc + 3068`]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                    GC_LOCAL_FINISH_TAC;
                    (* src >= 0: check src <> 0 *)
                    ASM_CASES_TAC `src:int64 = word 0` THENL [
                      (* src = 0: check is_any *)
                      ASSUME_TAC IVAL_WORD_0_NOT_LT_0 THEN
                      ASM_CASES_TAC `is_any:int32 = word 0` THENL [
                        (* is_any = 0 -> CALL tcalc_x86_possible(vm, pattern, lbl) -> pc + 0xc1d *)
                        ABBREV_TAC `pres = possible_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                                         capbind capenv captrail deref_d acyc_d fuel_en capwork mask
                                                         watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                                                         same_d watch_d (usteps pattern lbl) pattern lbl
                                                         bind_fn env_fn ntrail sep_mark trail_slot trail_old
                                                         seengen seen_fn pairgen1 pkey1 pgen1 fuel2` THEN
                        ABBREV_TUPLE_TAC "pres" ["prc"; "seengen2"; "seen2"; "pairgen2"; "pkey2"; "pgen2"; "fuel3"] THEN
                        ENSURES_SEQUENCE_TAC `pc + 0xc1d`
                         `\s. read RSP s = word_sub stackpointer (word 88) /\
                              read RBX s = vm /\
                              read RAX s = prc /\
                              read R12 s = word_zx (cur:int32) /\
                              read R13 s = (r13_in:int64) /\
                              read (memory :> bytes32 (word_sub stackpointer (word 88))) s = head_open /\
                              read (memory :> bytes32 (word_sub stackpointer (word 84))) s = space /\
                              read (memory :> bytes32 (word_sub stackpointer (word 80))) s = pattern /\
                              read (memory :> bytes32 (word_sub stackpointer (word 76))) s = is_any /\
                              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = expected /\
                              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = def_cnt /\
                              read (memory :> bytes32 (word_sub stackpointer (word 56))) s = phase /\
                              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                              read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                              read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                              read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
                              read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                              read (memory :> bytes64 (word_add vm (word 144))) s = fuel3 /\
                              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                              read (memory :> bytes32 (word_add vm (word 168))) s = seengen2 /\
                              read (memory :> bytes32 (word_add vm (word 172))) s = pairgen2 /\
                              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                         kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                              trail_mem trail (val ntrail) trail_slot trail_old s /\
                              seen_mem seen nnodes seen2 s /\
                              pairs_mem pairs mask pkey2 pgen2 s /\
                              sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                             trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                              slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                              bucket_mem bk nbuckets bk_first s` THEN
                        CONJ_TAC THENL [
                          ENSURES_SEQUENCE_TAC `pc + 0xa03`
                           `\s. read RSP s = word_sub stackpointer (word 96) /\
                                read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0xc1d) /\
                                read RDI s = vm /\
                                read ESI s = pattern /\
                                read EDX s = lbl /\
                                read RBX s = vm /\
                                read R12 s = word_zx (cur:int32) /\
                                read R13 s = (r13_in:int64) /\
                                read (memory :> bytes32 (word_sub stackpointer (word 88))) s = head_open /\
                                read (memory :> bytes32 (word_sub stackpointer (word 84))) s = space /\
                                read (memory :> bytes32 (word_sub stackpointer (word 80))) s = pattern /\
                                read (memory :> bytes32 (word_sub stackpointer (word 76))) s = is_any /\
                                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = expected /\
                                read (memory :> bytes64 (word_sub stackpointer (word 64))) s = def_cnt /\
                                read (memory :> bytes32 (word_sub stackpointer (word 56))) s = phase /\
                                read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                                read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
                                read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                read (memory :> bytes64 (word_add vm (word 144))) s = fuel2 /\
                                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                read (memory :> bytes32 (word_add vm (word 172))) s = pairgen1 /\
                                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                                vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                           kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                                trail_mem trail (val ntrail) trail_slot trail_old s /\
                                seen_mem seen nnodes seen_fn s /\
                                pairs_mem pairs mask pkey1 pgen1 s /\
                                sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                               trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                                slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                                bucket_mem bk nbuckets bk_first s` THEN
                          CONJ_TAC THENL [
                            ENSURES_INIT_TAC "s0" THEN
                            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
                            UNPACK_GC_NONOVERLAP_TAC THEN
                            ABBREV_TAC `pc_gc = pc + 0xb18` THEN
                            SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0xe4)`
                              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 228 = pc + 3068`]; ALL_TAC] THEN
                            PREP_GC_LOCAL_SLOTS_TAC THEN
                            X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--2) THEN
                            RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                            X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC [3] THEN
                            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                            X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (4--5) THEN
                            RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
                            X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (6--8) THEN
                            X86_STEP_NORM_TAC TCALC_X86_GUARD_COUNT_EXEC 9 THEN
                            ENSURES_FINAL_STATE_TAC THEN
                            ASM_REWRITE_TAC[ESI; EDX; READ_COMPONENT_COMPOSE; READ_BOTTOM_32_ZX; bottom_32; bottomhalf;
                                            READ_SUBWORD; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                            GC_PRESERVE_MEM_TAC;
                            (* Compositional CALL to TCALC_X86_POSSIBLE_CORRECT *)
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
                               `fuel_en:int32`; `(usteps:int32->int32->num) pattern lbl`;
                               `pattern:int32`; `lbl:int32`;
                               `bind_fn:int64->int32`; `env_fn:int64->int32`; `ntrail:int64`; `sep_mark:int32`; `trail_slot:num->int32`; `trail_old:num->int32`;
                               `seengen:int32`; `seen_fn:int32->int32`; `pairgen1:int32`;
                               `pkey1:int64->int64`; `pgen1:int64->int32`; `fuel2:int64`;
                               `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0xc1d):int64`]
                              TCALC_X86_POSSIBLE_CORRECT) THEN
                            REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                            ANTS_TAC THENL [
                              FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[gc_nonoverlap; LET_DEF; LET_END_DEF] o
                                check (fun th -> can (find_term ((=) `gc_nonoverlap`)) (concl th))) THEN
                              FIRST_ASSUM (MP_TAC o REWRITE_RULE[guard_count_halts_aux; LET_DEF; LET_END_DEF] o
                                check (fun th -> can (find_term ((=) `guard_count_halts_aux`)) (concl th))) THEN
                              ASM_REWRITE_TAC[] THEN SIMP_TAC[];
                              DISCH_THEN (fun th -> ASSUM_LIST (fun asl ->
                                let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
                                MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE abbs th)))) THEN
                              UNPACK_GC_NONOVERLAP_TAC THEN
                              REPEAT CONJ_TAC THENL [
                                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                                SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 96)) (word 176) =
                                              word_sub stackpointer (word 272)` SUBST1_TAC THENL
                                [CONV_TAC WORD_RULE; REWRITE_TAC (stack_frame_rews `272`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC];
                                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                                SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 96)) (word 176) =
                                              word_sub stackpointer (word 272)` (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL
                                [CONV_TAC WORD_RULE; ALL_TAC] THEN
                                ASM_REWRITE_TAC[] THEN GC_PRESERVE_MEM_TAC
                              ]
                            ]
                          ];
                          (* Dispatch on prc at pc + 0xc1d *)
                          ASM_CASES_TAC `ival (prc:int64) < &0` THENL [
                            REWRITE_TAC[guard_count_loop_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[FST; SND] THEN
                            ENSURES_INIT_TAC "s0" THEN
                            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
                            ABBREV_TAC `pc_gc = pc + 0xb18` THEN
                            SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0x105)`
                              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 261 = pc + 3101`]; ALL_TAC] THEN
                            X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--2) THEN
                            RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                            GC_LOCAL_FINISH_TAC;
                            ASM_CASES_TAC `prc:int64 = word 0` THENL [
                              (* prc = 0 -> jump to 0xc36 -> advance -> IH *)
                              ASSUME_TAC IVAL_WORD_0_NOT_LT_0 THEN
                              REWRITE_TAC[guard_count_loop_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
                              ENSURES_SEQUENCE_TAC `pc + 0xc36`
                               `\s. read RSP s = word_sub stackpointer (word 88) /\
                                    read RBX s = vm /\
                                    read R12 s = word_zx (cur:int32) /\
                                    read R13 s = (r13_in:int64) /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 88))) s = head_open /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 84))) s = space /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 80))) s = pattern /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 76))) s = is_any /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = expected /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 64))) s = def_cnt /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 56))) s = phase /\
                                    read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                                    read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                    read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                                    read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                    read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
                                    read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel3 /\
                                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                    read (memory :> bytes32 (word_add vm (word 168))) s = seengen2 /\
                                    read (memory :> bytes32 (word_add vm (word 172))) s = pairgen2 /\
                                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                                    vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                               kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                                    trail_mem trail (val ntrail) trail_slot trail_old s /\
                                    seen_mem seen nnodes seen2 s /\
                                    pairs_mem pairs mask pkey2 pgen2 s /\
                                    sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                                   trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                                    slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                                    bucket_mem bk nbuckets bk_first s` THEN
                              CONJ_TAC THENL [
                                ENSURES_INIT_TAC "s0" THEN
                                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
                                ABBREV_TAC `pc_gc = pc + 0xb18` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0x105)`
                                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 261 = pc + 3101`]; ALL_TAC] THEN
                                X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--2) THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                                X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC [3] THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                                X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC [4] THEN
                                GC_LOCAL_FINISH_TAC;
                                advance_to_ih_tac `def_cnt:int64` `seengen2:int32` `seen2:int32->int32`
                                                  `pairgen2:int32` `pkey2:int64->int64` `pgen2:int64->int32` `fuel3:int64`
                              ];
                              (* prc > 0 -> POSSIBLE match -> return 0 *)
                              REWRITE_TAC[guard_count_loop_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[FST; SND] THEN
                              ENSURES_INIT_TAC "s0" THEN
                              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
                              ABBREV_TAC `pc_gc = pc + 0xb18` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0x105)`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 261 = pc + 3101`]; ALL_TAC] THEN
                              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--2) THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC [3] THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (4--5) THEN
                              GC_LOCAL_FINISH_TAC
                            ]
                          ]
                        ];
                        (* src = 0, is_any <> 0 -> jump to 0xc36 -> advance -> IH *)
                        REWRITE_TAC[guard_count_loop_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
                        ENSURES_SEQUENCE_TAC `pc + 0xc36`
                         `\s. read RSP s = word_sub stackpointer (word 88) /\
                              read RBX s = vm /\
                              read R12 s = word_zx (cur:int32) /\
                              read R13 s = (r13_in:int64) /\
                              read (memory :> bytes32 (word_sub stackpointer (word 88))) s = head_open /\
                              read (memory :> bytes32 (word_sub stackpointer (word 84))) s = space /\
                              read (memory :> bytes32 (word_sub stackpointer (word 80))) s = pattern /\
                              read (memory :> bytes32 (word_sub stackpointer (word 76))) s = is_any /\
                              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = expected /\
                              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = def_cnt /\
                              read (memory :> bytes32 (word_sub stackpointer (word 56))) s = phase /\
                              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                              read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                              read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                              read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
                              read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                              read (memory :> bytes64 (word_add vm (word 144))) s = fuel2 /\
                              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                              read (memory :> bytes32 (word_add vm (word 172))) s = pairgen1 /\
                              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                         kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                              trail_mem trail (val ntrail) trail_slot trail_old s /\
                              seen_mem seen nnodes seen_fn s /\
                              pairs_mem pairs mask pkey1 pgen1 s /\
                              sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                             trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                              slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                              bucket_mem bk nbuckets bk_first s` THEN
                        CONJ_TAC THENL [
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
                          ABBREV_TAC `pc_gc = pc + 0xb18` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0xe4)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 228 = pc + 3068`]; ALL_TAC] THEN
                          PREP_GC_LOCAL_SLOTS_TAC THEN
                          X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--2) THEN
                          RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                          X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC [3] THEN
                          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                          X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (4--5) THEN
                          RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
                          GC_LOCAL_FINISH_TAC;
                          advance_to_ih_tac `def_cnt:int64` `seengen:int32` `seen_fn:int32->int32`
                                            `pairgen1:int32` `pkey1:int64->int64` `pgen1:int64->int32` `fuel2:int64`
                        ]
                      ];
                      (* src > 0 (.Lgc_definite at 9c7): check is_any *)
                      ASM_CASES_TAC `is_any:int32 = word 0` THENL [
                        (* is_any = 0: incq def_cnt -> 0xc36 -> advance -> IH *)
                        REWRITE_TAC[guard_count_loop_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
                        ENSURES_SEQUENCE_TAC `pc + 0xc36`
                         `\s. read RSP s = word_sub stackpointer (word 88) /\
                              read RBX s = vm /\
                              read R12 s = word_zx (cur:int32) /\
                              read R13 s = (r13_in:int64) /\
                              read (memory :> bytes32 (word_sub stackpointer (word 88))) s = head_open /\
                              read (memory :> bytes32 (word_sub stackpointer (word 84))) s = space /\
                              read (memory :> bytes32 (word_sub stackpointer (word 80))) s = pattern /\
                              read (memory :> bytes32 (word_sub stackpointer (word 76))) s = is_any /\
                              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = expected /\
                              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word_add def_cnt (word 1) /\
                              read (memory :> bytes32 (word_sub stackpointer (word 56))) s = phase /\
                              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                              read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                              read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                              read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
                              read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                              read (memory :> bytes64 (word_add vm (word 144))) s = fuel2 /\
                              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                              read (memory :> bytes32 (word_add vm (word 172))) s = pairgen1 /\
                              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                         kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                              trail_mem trail (val ntrail) trail_slot trail_old s /\
                              seen_mem seen nnodes seen_fn s /\
                              pairs_mem pairs mask pkey1 pgen1 s /\
                              sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                             trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                              slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                              bucket_mem bk nbuckets bk_first s` THEN
                        CONJ_TAC THENL [
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
                          UNPACK_GC_NONOVERLAP_TAC THEN
                          ABBREV_TAC `pc_gc = pc + 0xb18` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0xe4)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 228 = pc + 3068`]; ALL_TAC] THEN
                          PREP_GC_LOCAL_SLOTS_TAC THEN
                          X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--2) THEN
                          RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                          X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC [3] THEN
                          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                          X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (4--5) THEN
                          RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
                          X86_STEP_NORM_TAC TCALC_X86_GUARD_COUNT_EXEC 6 THEN
                          GC_LOCAL_FINISH_TAC;
                          advance_to_ih_tac `word_add def_cnt (word 1):int64` `seengen:int32` `seen_fn:int32->int32`
                                            `pairgen1:int32` `pkey1:int64->int64` `pgen1:int64->int32` `fuel2:int64`
                        ];
                        (* is_any <> 0 -> definite match -> return 1 *)
                        REWRITE_TAC[guard_count_loop_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[FST; SND] THEN
                        ENSURES_INIT_TAC "s0" THEN
                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
                        ABBREV_TAC `pc_gc = pc + 0xb18` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0xe4)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 228 = pc + 3068`]; ALL_TAC] THEN
                        PREP_GC_LOCAL_SLOTS_TAC THEN
                        X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--2) THEN
                        RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                        X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC [3] THEN
                        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                        X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (4--5) THEN
                        RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
                        X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (6--7) THEN
                        GC_LOCAL_FINISH_TAC
                      ]
                    ]
                  ]
                ];
                (* Schema slot -> return -7 *)
                REWRITE_TAC[guard_count_loop_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[FST; SND] THEN
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[slot_mem; LET_DEF; LET_END_DEF] o
                  check (fun th -> can (find_term ((=) `slot_mem`)) (concl th))) THEN
                INST_ASSUM_TAC `cur:int32` (fun tm -> can (find_term ((=) `sl_schema:int32->int32`)) tm) THEN
                ABBREV_TAC `slot_cur:int64 = word_add sl (word (40 * val (cur:int32)))` THEN
                ABBREV_TAC `pc_gc = pc + 0xb18` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0xc6)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 198 = pc + 3038`]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
                X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC [3] THEN
                GC_LOCAL_FINISH_TAC
              ]
            ]
          ]
        ]
      ]
    ]
  ]);;

(* Main Theorem: Full machine-code correctness of tcalc_x86_guard_count at core offset 0xb18. *)
let TCALC_X86_GUARD_COUNT_CORRECT = prove
 (`!pc vm nodes argv bind_p env_p trail seen work pairs ds ws watched watched_env sl bk
    nnodes nargv capbind capenv captrail capwork mask nds nws nslots nbuckets
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
    deref_d acyc_d same_d watch_d fuel_en usteps same_steps nsteps
    bucket_idx head_open space pattern expected is_any
    bind_fn env_fn ntrail sep_mark trail_slot trail_old
    seengen seen_fn pairgen pkey_fn pgen_fn fuel stackpointer returnaddress.
     guard_count_halts nnodes nargv nds nws nslots nbuckets
                       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                       capbind capenv captrail deref_d acyc_d same_d watch_d
                       watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                       sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                       fuel_en capwork mask usteps same_steps nsteps
                       bucket_idx head_open space pattern expected is_any
                       bind_fn env_fn ntrail sep_mark trail_slot trail_old
                       seengen seen_fn pairgen pkey_fn pgen_fn fuel /\
     vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
               bind_fn env_fn argv_fn (deref_d bind_fn env_fn) /\
     val (pattern:int32) < nnodes /\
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
     gc_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                   ds ws watched watched_env sl bk
                   nnodes nargv capbind capenv captrail capwork mask
                   nds nws nslots nbuckets stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0xb18) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read (memory :> bytes32 (word_add stackpointer (word 8))) s = is_any /\
               read RDI s = vm /\
               read RSI s = word_zx (bucket_idx:int32) /\
               read EDX s = head_open /\
               read ECX s = space /\
               read R8D s = pattern /\
               read R9 s = expected /\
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
               read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               trail_mem trail (val ntrail) trail_slot trail_old s /\
               seen_mem seen nnodes seen_fn s /\
               pairs_mem pairs mask pkey_fn pgen_fn s /\
               sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                              trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s)
          (\s. let res = guard_count_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                          capbind capenv captrail deref_d acyc_d same_d watch_d
                                          watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                                          sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                                          fuel_en capwork mask usteps same_steps nsteps
                                          bucket_idx head_open space pattern expected is_any
                                          bind_fn env_fn ntrail sep_mark trail_slot trail_old
                                          seengen seen_fn pairgen pkey_fn pgen_fn fuel in
               read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read RAX s = FST res /\
               read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
               read (memory :> bytes32 (word_add vm (word 168))) s = FST (SND res) /\
               read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND (SND (SND res))) /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND (SND (SND (SND res))))) /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               trail_mem trail (val ntrail) trail_slot trail_old s /\
               seen_mem seen nnodes (FST (SND (SND res))) s /\
               pairs_mem pairs mask (FST (SND (SND (SND (SND res)))))
                                    (FST (SND (SND (SND (SND (SND res)))))) s /\
               sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                              trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s)
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes (word_sub stackpointer (word 272), 272);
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
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; guard_count_spec] THEN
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
  ABBREV_TAC `final_res =
    if ~(head_open = word 0) then
      guard_count_loop_aux nsteps
        kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capbind capenv captrail deref_d acyc_d same_d watch_d
        watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
        sl_label sl_schema sl_space sl_next sl_hnext bk_first
        fuel_en capwork mask usteps same_steps
        head_open space pattern expected is_any (word 0)
        bind_fn env_fn ntrail sep_mark trail_slot trail_old
        first_occ (word 0) (word 0) seengen seen_fn pairgen pkey_fn pgen_fn fuel
    else if bucket_idx = word 0xffffffff then
      guard_count_loop_aux nsteps
        kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capbind capenv captrail deref_d acyc_d same_d watch_d
        watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
        sl_label sl_schema sl_space sl_next sl_hnext bk_first
        fuel_en capwork mask usteps same_steps
        head_open space pattern expected is_any (word 0)
        bind_fn env_fn ntrail sep_mark trail_slot trail_old
        (bk_first (word 0)) (word 1) (word 0) seengen seen_fn pairgen pkey_fn pgen_fn fuel
    else if ~(bk_first bucket_idx = word 0xffffffff) then
      guard_count_loop_aux nsteps
        kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capbind capenv captrail deref_d acyc_d same_d watch_d
        watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
        sl_label sl_schema sl_space sl_next sl_hnext bk_first
        fuel_en capwork mask usteps same_steps
        head_open space pattern expected is_any bucket_idx
        bind_fn env_fn ntrail sep_mark trail_slot trail_old
        (bk_first bucket_idx) (word 0) (word 0) seengen seen_fn pairgen pkey_fn pgen_fn fuel
    else if bucket_idx = word 0 then
      ((if ~(is_any = word 0) then word 0
        else if (word 0:int64) = expected then word 1 else word 0),
       seengen, seen_fn, pairgen, pkey_fn, pgen_fn, fuel)
    else
      guard_count_loop_aux nsteps
        kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capbind capenv captrail deref_d acyc_d same_d watch_d
        watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
        sl_label sl_schema sl_space sl_next sl_hnext bk_first
        fuel_en capwork mask usteps same_steps
        head_open space pattern expected is_any bucket_idx
        bind_fn env_fn ntrail sep_mark trail_slot trail_old
        (bk_first (word 0)) (word 1) (word 0) seengen seen_fn pairgen pkey_fn pgen_fn fuel` THEN
  (* Sequence once at .Lgc_ret (pc + 0xcb8) so epilogue runs once *)
  ENSURES_SEQUENCE_TAC `pc + 0xcb8`
   `\s. read RSP s = word_sub stackpointer (word 88) /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read RAX s = FST final_res /\
        read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
        read (memory :> bytes32 (word_add vm (word 168))) s = FST (SND final_res) /\
        read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND (SND (SND final_res))) /\
         read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
        read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND (SND (SND (SND final_res))))) /\
        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                   kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
        trail_mem trail (val ntrail) trail_slot trail_old s /\
        seen_mem seen nnodes (FST (SND (SND final_res))) s /\
        pairs_mem pairs mask (FST (SND (SND (SND (SND final_res)))))
                             (FST (SND (SND (SND (SND (SND final_res)))))) s /\
        sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                       trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
        slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
        bucket_mem bk nbuckets bk_first s` THEN
  CONJ_TAC THENL [
    (
    (* Helper to call TCALC_X86_GUARD_COUNT_LOOP from pc + 0xb93 *)
    let call_loop_tac cur_tm ph_tm r13_tm =
      MP_TAC (SPECL
        [`nsteps:num`; `pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
         `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`; `ds:int64`; `ws:int64`;
         `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
         `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
         `capwork:int64`; `mask:int64`; `nds:num`; `nws:num`;
         `nslots:num`; `nbuckets:num`;
         `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
         `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
         `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
         `ws_diseq:int32->int32`; `ws_next:int32->int32`;
         `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
         `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
         `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`;
         `deref_d:(int64->int32)->(int64->int32)->int32->num`;
         `acyc_d:(int64->int32)->(int64->int32)->num->num`;
         `same_d:(int64->int32)->(int64->int32)->int32->int32->num`;
         `watch_d:(int64->int32)->(int64->int32)->num->num`;
         `fuel_en:int32`; `usteps:int32->int32->num`; `same_steps:int32->int32->num`;
         `head_open:int32`; `space:int32`; `pattern:int32`; `expected:int64`;
         `is_any:int32`; r13_tm;
         `bind_fn:int64->int32`; `env_fn:int64->int32`; `ntrail:int64`; `sep_mark:int32`; `trail_slot:num->int32`; `trail_old:num->int32`;
         cur_tm; ph_tm; `word 0:int64`;
         `seengen:int32`; `seen_fn:int32->int32`; `pairgen:int32`;
         `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`; `stackpointer:int64`]
        TCALC_X86_GUARD_COUNT_LOOP) THEN
      REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; WORD_ZX_32_64_32] THEN
      ANTS_TAC THENL [
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM (MP_TAC o REWRITE_RULE[guard_count_halts; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `guard_count_halts`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN
        (if r13_tm = `r13_0:int64` then
           (if ph_tm = `word 1:int32` then
              SUBGOAL_THEN `!ho:int32. ~(ho = word 0) \/ ~(word 1:int32 = word 0)`
                (fun h ->
                  let th0 = SPEC_ALL (MATCH_MP GUARD_COUNT_HALTS_IRREL_PRIM_BK (SPEC `ho:int32` h)) in
                  let th1 = INST [`word_zx (r13_0:int64):int32`, `pb1:int32`; `word 0:int32`, `pb2:int32`] th0 in
                  let th2 = GENL (subtract (frees (concl th1)) (freesl (hyp th1) @ [`r13_0:int64`])) th1 in
                  ONCE_REWRITE_TAC[th2]) THENL
              [GEN_TAC THEN DISJ2_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_1; VAL_WORD_0; ARITH_RULE `~(1 = 0)`]; ALL_TAC]
            else
              SUBGOAL_THEN (mk_disj (`~(head_open:int32 = word 0)`, mk_neg (mk_eq (ph_tm, `word 0:int32`))))
                (fun h ->
                  let th0 = SPEC_ALL (MATCH_MP GUARD_COUNT_HALTS_IRREL_PRIM_BK h) in
                  let th1 = INST [`word_zx (r13_0:int64):int32`, `pb1:int32`; `word 0:int32`, `pb2:int32`] th0 in
                  let th2 = GENL (subtract (frees (concl th1)) (freesl (hyp th1) @ [`r13_0:int64`])) th1 in
                  ONCE_REWRITE_TAC[th2]) THENL
              [ASM_REWRITE_TAC[]; ALL_TAC])
         else ALL_TAC) THEN
        SIMP_TAC[];
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        UNPACK_GC_NONOVERLAP_TAC THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC (stack_frame_rews `272`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          UNABBREV_TAC "final_res" THEN ASM_REWRITE_TAC[] THEN
          (if r13_tm = `r13_0:int64` then
             (if ph_tm = `word 1:int32` then
                SUBGOAL_THEN `!ho:int32. ~(ho = word 0) \/ ~(word 1:int32 = word 0)`
                  (fun h ->
                    let th0 = SPEC_ALL (MATCH_MP GUARD_COUNT_LOOP_IRREL_PRIM_BK (SPEC `ho:int32` h)) in
                    let th1 = INST [`word_zx (r13_0:int64):int32`, `pb1:int32`; `word 0:int32`, `pb2:int32`] th0 in
                    let th2 = GENL (subtract (frees (concl th1)) (freesl (hyp th1) @ [`r13_0:int64`])) th1 in
                    RULE_ASSUM_TAC (ONCE_REWRITE_RULE[th2]) THEN ONCE_REWRITE_TAC[th2]) THENL
                [GEN_TAC THEN DISJ2_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_1; VAL_WORD_0; ARITH_RULE `~(1 = 0)`]; ALL_TAC]
              else
                SUBGOAL_THEN (mk_disj (`~(head_open:int32 = word 0)`, mk_neg (mk_eq (ph_tm, `word 0:int32`))))
                  (fun h ->
                    let th0 = SPEC_ALL (MATCH_MP GUARD_COUNT_LOOP_IRREL_PRIM_BK h) in
                    let th1 = INST [`word_zx (r13_0:int64):int32`, `pb1:int32`; `word 0:int32`, `pb2:int32`] th0 in
                    let th2 = GENL (subtract (frees (concl th1)) (freesl (hyp th1) @ [`r13_0:int64`])) th1 in
                    RULE_ASSUM_TAC (ONCE_REWRITE_RULE[th2]) THEN ONCE_REWRITE_TAC[th2]) THENL
                [ASM_REWRITE_TAC[]; ALL_TAC])
           else ALL_TAC) THEN
          TRY (FIRST_ASSUM (fun h ->
            if concl h = `head_open:int32 = word 0`
            then RULE_ASSUM_TAC (fun th -> if concl th = concl h then th else REWRITE_RULE[h] th)
            else fail())) THEN
          ASM_REWRITE_TAC[] THEN
          REWRITE_TAC (stack_frame_rews `272`) THEN
          RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `272`)) THEN
          REPEAT CONJ_TAC THEN TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC)
        ]
      ] in
    let loop_mid_pred cur_tm ph_tm r13_tm =
      subst [cur_tm,`cur__:int32`; ph_tm,`ph__:int32`; r13_tm,`r13__:int64`]
        `\s. read RSP s = word_sub stackpointer (word 88) /\
             read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
             read (memory :> bytes64 stackpointer) s = returnaddress /\
             read RBX s = vm /\
             read R12 s = word_zx (cur__:int32) /\
             read R13 s = (r13__:int64) /\
             read (memory :> bytes32 (word_sub stackpointer (word 88))) s = head_open /\
             read (memory :> bytes32 (word_sub stackpointer (word 84))) s = space /\
             read (memory :> bytes32 (word_sub stackpointer (word 80))) s = pattern /\
             read (memory :> bytes32 (word_sub stackpointer (word 76))) s = is_any /\
             read (memory :> bytes64 (word_sub stackpointer (word 72))) s = expected /\
             read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word 0 /\
             read (memory :> bytes32 (word_sub stackpointer (word 56))) s = (ph__:int32) /\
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
             vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                        kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
             trail_mem trail (val ntrail) trail_slot trail_old s /\
             seen_mem seen nnodes seen_fn s /\
             pairs_mem pairs mask pkey_fn pgen_fn s /\
             sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                            trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
             slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
             bucket_mem bk nbuckets bk_first s` in
    let prologue_setup_tac =
      GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
      GHOST_INTRO_TAC `rcx_v:int64` `read RCX` THEN
      GHOST_INTRO_TAC `r8_v:int64` `read R8` THEN
      ENSURES_INIT_TAC "s0" THEN
      EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
      EXTRACT_REG32_TAC `read ECX s0` ECX `read RCX s0` THEN
      EXTRACT_REG32_TAC `read R8D s0` R8D `read R8 s0` THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
      UNPACK_GC_NONOVERLAP_TAC THEN
      ABBREV_TAC `pc_gc = pc + 0xb18` THEN
      SUBGOAL_THEN `read RIP s0 = word pc_gc`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[ADD_CLAUSES] THEN EXPAND_TAC "pc_gc" THEN REFL_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_GUARD_COUNT_EXEC (1--6) THEN
      SUBGOAL_THEN `word_add (stackpointer:int64) (word 8) = word_add (word_sub stackpointer (word 48)) (word 56)`
        (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_GUARD_COUNT_EXEC (7--8) THEN
      X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (9--18) in
    let load_bk0_s18_tac =
      SUBGOAL_THEN `read (memory :> bytes32 bk) s18 = (bk_first:int32->int32) (word 0)` ASSUME_TAC THENL
      [SUBGOAL_THEN `16 * 0 + 4 <= 16 * nbuckets` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `272`)) THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN
       FIRST_ASSUM (MP_TAC o REWRITE_RULE[bucket_mem] o
         check (fun th -> can (find_term ((=) `bucket_mem`)) (concl th))) THEN
       DISCH_THEN (MP_TAC o SPEC `word 0:int32`) THEN
       ASM_REWRITE_TAC[VAL_WORD_0; MULT_CLAUSES; WORD_ADD_0]; ALL_TAC] in
    let load_bki_s18_tac =
      SUBGOAL_THEN `read (memory :> bytes32 (word_add bk (word (16 * val (bucket_idx:int32))))) s18 =
                    (bk_first:int32->int32) bucket_idx` ASSUME_TAC THENL
      [SUBGOAL_THEN `16 * val (bucket_idx:int32) + 4 <= 16 * nbuckets` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `272`)) THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN
       FIRST_ASSUM (MP_TAC o REWRITE_RULE[bucket_mem] o
         check (fun th -> can (find_term ((=) `bucket_mem`)) (concl th))) THEN
       DISCH_THEN (MP_TAC o SPEC `bucket_idx:int32`) THEN ASM_REWRITE_TAC[]; ALL_TAC] in
    let norm_rsi_s23_tac =
      SUBGOAL_THEN `read RSI s23 = word (16 * val (bucket_idx:int32))`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RSI s23` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_16_SHL_ZX; VAL_WORD_0; MULT_CLAUSES]; ALL_TAC] THEN
      SUBGOAL_THEN `val (word (16 * val (bucket_idx:int32)):int64) = 16 * val (bucket_idx:int32)`
        (fun h ->
          SUBGOAL_THEN `read (memory :> bytes32 (word_add bk (word (1 * val (word (16 * val (bucket_idx:int32)):int64))))) s23 = (bk_first:int32->int32) bucket_idx /\
                        read (memory :> bytes32 (word_add bk (word (val (word (16 * val (bucket_idx:int32)):int64))))) s23 = bk_first bucket_idx /\
                        read (memory :> bytes32 (word_add bk (word (1 * (16 * val (bucket_idx:int32)))))) s23 = bk_first bucket_idx`
            STRIP_ASSUME_TAC THENL [REWRITE_TAC[h; MULT_CLAUSES] THEN ASM_REWRITE_TAC[]; ALL_TAC]) THENL
      [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
       MP_TAC (ISPEC `bucket_idx:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC; ALL_TAC] in
    (* Dispatch the 5 prologue cases *)
    ASM_CASES_TAC `head_open:int32 = word 0` THENL [
      ASM_CASES_TAC `bucket_idx:int32 = word 0xffffffff` THENL [
        (* Case P2: head_open = 0, bucket_idx = TR_NIL -> open bucket 0, phase 1 *)
        SUBGOAL_THEN `0 < nbuckets` ASSUME_TAC THENL
        [FIRST_ASSUM (MP_TAC o REWRITE_RULE[guard_count_halts; LET_DEF; LET_END_DEF] o
           check (fun th -> can (find_term ((=) `guard_count_halts`)) (concl th))) THEN
         ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
        ENSURES_SEQUENCE_TAC `pc + 0xb93` (loop_mid_pred `(bk_first:int32->int32) (word 0)` `word 1:int32` `r13_0:int64`) THEN
        CONJ_TAC THENL [
          prologue_setup_tac THEN
          load_bk0_s18_tac THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM32; WORD_ZX_32_64_32; VAL_WORD_0] THEN
          X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (19--20) THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
          X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (21--24) THEN
          GC_LOCAL_FINISH_TAC;
          call_loop_tac `(bk_first:int32->int32) (word 0)` `word 1:int32` `r13_0:int64`
        ];
        (* Case P3/P4/P5: head_open = 0, bucket_idx <> TR_NIL *)
        SUBGOAL_THEN `val (bucket_idx:int32) < nbuckets` ASSUME_TAC THENL
        [FIRST_ASSUM (MP_TAC o REWRITE_RULE[guard_count_halts; LET_DEF; LET_END_DEF] o
           check (fun th -> can (find_term ((=) `guard_count_halts`)) (concl th))) THEN
         ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
        ASM_CASES_TAC `(bk_first:int32->int32) bucket_idx = word 0xffffffff` THENL [
          ASM_CASES_TAC `bucket_idx:int32 = word 0` THENL [
            (* Case P4: bucket 0 empty -> jump to .Lgc_finish (a21 -> a55) *)
            SUBGOAL_THEN `(bk_first:int32->int32) (word 0) = word 0xffffffff` ASSUME_TAC THENL
            [POP_ASSUM (fun h -> SUBST1_TAC (SYM h)) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
            SUBGOAL_THEN `0 < nbuckets` ASSUME_TAC THENL
            [UNDISCH_TAC `val (bucket_idx:int32) < nbuckets` THEN ASM_REWRITE_TAC[VAL_WORD_0]; ALL_TAC] THEN
            ASM_CASES_TAC `is_any:int32 = word 0` THENL [
              prologue_setup_tac THEN
              load_bki_s18_tac THEN
              load_bk0_s18_tac THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM32; WORD_ZX_32_64_32; VAL_WORD_0] THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (19--20) THEN
              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (21--23) THEN
              norm_rsi_s23_tac THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (24--26) THEN
              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (27--28) THEN
              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (29--30) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (31--35) THEN
              ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "final_res" THEN
              ASM_REWRITE_TAC[FST; SND; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ; SETE_ZBL_64] THEN
              REWRITE_TAC (stack_frame_rews `272`) THEN
              RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `272`)) THEN
              GC_PRESERVE_MEM_TAC;
              prologue_setup_tac THEN
              load_bki_s18_tac THEN
              load_bk0_s18_tac THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM32; WORD_ZX_32_64_32; VAL_WORD_0] THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (19--20) THEN
              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (21--23) THEN
              norm_rsi_s23_tac THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (24--26) THEN
              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (27--28) THEN
              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (29--30) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (31--32) THEN
              ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "final_res" THEN
              ASM_REWRITE_TAC[FST; SND] THEN
              REWRITE_TAC (stack_frame_rews `272`) THEN
              RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `272`)) THEN
              GC_PRESERVE_MEM_TAC
            ];
            (* Case P5: primary bucket empty, bucket_idx <> 0 -> fall through to open bucket 0, phase 1 *)
            SUBGOAL_THEN `0 < nbuckets` ASSUME_TAC THENL
            [FIRST_ASSUM (MP_TAC o REWRITE_RULE[guard_count_halts; LET_DEF; LET_END_DEF] o
               check (fun th -> can (find_term ((=) `guard_count_halts`)) (concl th))) THEN
             ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
            ENSURES_SEQUENCE_TAC `pc + 0xb93` (loop_mid_pred `(bk_first:int32->int32) (word 0)` `word 1:int32` `word_zx (bucket_idx:int32):int64`) THEN
            CONJ_TAC THENL [
              prologue_setup_tac THEN
              load_bki_s18_tac THEN
              load_bk0_s18_tac THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM32; WORD_ZX_32_64_32; VAL_WORD_0] THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (19--20) THEN
              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (21--23) THEN
              norm_rsi_s23_tac THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (24--26) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (27--28) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
              X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (29--32) THEN
              GC_LOCAL_FINISH_TAC;
              call_loop_tac `(bk_first:int32->int32) (word 0)` `word 1:int32` `word_zx (bucket_idx:int32):int64`
            ]
          ];
          (* Case P3: primary bucket non-empty -> enter loop with phase 0, r13 = word_zx bucket_idx *)
          ENSURES_SEQUENCE_TAC `pc + 0xb93` (loop_mid_pred `(bk_first:int32->int32) bucket_idx` `word 0:int32` `word_zx (bucket_idx:int32):int64`) THEN
          CONJ_TAC THENL [
            prologue_setup_tac THEN
            load_bki_s18_tac THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_0] THEN
            X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (19--20) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
            X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (21--23) THEN
            norm_rsi_s23_tac THEN
            X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC (24--26) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
            GC_LOCAL_FINISH_TAC;
            call_loop_tac `(bk_first:int32->int32) bucket_idx` `word 0:int32` `word_zx (bucket_idx:int32):int64`
          ]
        ]
      ];
      (* Case P1: head_open <> 0 -> load first_occ -> enter loop with phase 0 *)
      ENSURES_SEQUENCE_TAC `pc + 0xb93` (loop_mid_pred `first_occ:int32` `word 0:int32` `r13_0:int64`) THEN
      CONJ_TAC THENL [
        prologue_setup_tac THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_EQ_0] THEN
        X86_STEPS_TAC TCALC_X86_GUARD_COUNT_EXEC [19] THEN
        GC_LOCAL_FINISH_TAC;
        call_loop_tac `first_occ:int32` `word 0:int32` `r13_0:int64`
      ]
    ]
    );
    (* Epilogue at pc + 0xcb8 -> returnaddress *)
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_GUARD_COUNT) THEN
    ABBREV_TAC `pc_gc = pc + 0xb18` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_gc + 0x1a0)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gc" THEN REWRITE_TAC[ARITH_RULE `(pc + 2840) + 416 = pc + 3256`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_GUARD_COUNT_EXEC (1--8) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF; PAIR]) THEN
    ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "final_res" THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; PAIR] THEN
    SUBGOAL_THEN `read memory s8 = read memory s0` ASSUME_TAC THENL
    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN
    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (FIRST [MATCH_MP_TAC VM_DAG_MEM_EQ_MEM; MATCH_MP_TAC TRAIL_MEM_EQ_MEM;
                MATCH_MP_TAC SEEN_MEM_EQ_MEM; MATCH_MP_TAC PAIRS_MEM_EQ_MEM;
                MATCH_MP_TAC SEP_ARRAYS_MEM_EQ_MEM; MATCH_MP_TAC SLOT_MEM_EQ_MEM;
                MATCH_MP_TAC BUCKET_MEM_EQ_MEM] THEN
         EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC)
  ]);;

Printf.printf "[PROVED] TCALC_X86_GUARD_COUNT_CORRECT (off=0xb18, 431B, real tr_slot/tr_bucket + CALL same + CALL possible) + core ELF link\n";;
