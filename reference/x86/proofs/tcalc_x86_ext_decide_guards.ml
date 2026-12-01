(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_decide_guards_ext        *)
(* Target: build/tcalc_x86_ext.o, section .text slice [0x0896 .. 0x0a36)     *)
(* Verifies all 8 extended guard kinds (EQUAL, NONE, COUNT, ANY, DIFFERENT,  *)
(* LESS, LE, COLLECT) plus NEEDS_HOST (-7) fallback for unknown kinds or     *)
(* @apply-flagged EQUAL terms, refusal-over-undetermined precedence, and     *)
(* optional *out_failed_idx reporting.                                       *)
(* ========================================================================= *)

let tcalc_x86_decide_guards_ext_mc =
  assert_elf_slice "tcalc_x86_decide_guards_ext_mc" tcalc_x86_core_object 0x0896
[
  0x53;                                    (* 896 (+0x000): push   %rbx *)
  0x55;                                    (* 897 (+0x001): push   %rbp *)
  0x41; 0x54;                              (* 898 (+0x002): push   %r12 *)
  0x41; 0x55;                              (* 89a (+0x004): push   %r13 *)
  0x41; 0x56;                              (* 89c (+0x006): push   %r14 *)
  0x41; 0x57;                              (* 89e (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x28;                  (* 8a0 (+0x00a): sub    $0x28,%rsp *)
  0x48; 0x89; 0xfb;                        (* 8a4 (+0x00e): mov    %rdi,%rbx *)
  0x48; 0x89; 0x74; 0x24; 0x10;            (* 8a7 (+0x011): mov    %rsi,0x10(%rsp) *)
  0x49; 0x89; 0xd4;                        (* 8ac (+0x016): mov    %rdx,%r12 *)
  0x49; 0x89; 0xcd;                        (* 8af (+0x019): mov    %rcx,%r13 *)
  0x4d; 0x89; 0xc6;                        (* 8b2 (+0x01c): mov    %r8,%r14 *)
  0x4d; 0x31; 0xff;                        (* 8b5 (+0x01f): xor    %r15,%r15 *)
  0xc7; 0x44; 0x24; 0x18; 0x00; 0x00; 0x00; 0x00; (* 8b8 (+0x022): movl $0x0,0x18(%rsp) *)
  0x4d; 0x39; 0xef;                        (* 8c0 (+0x02a): cmp    %r13,%r15 *)
  0x0f; 0x83; 0x3f; 0x01; 0x00; 0x00;      (* 8c3 (+0x02d): jae    a08 (+0x172) *)
  0x4b; 0x8d; 0x2c; 0xbf;                  (* 8c9 (+0x033): lea    (%r15,%r15,4),%rbp *)
  0x48; 0xc1; 0xe5; 0x03;                  (* 8cd (+0x037): shl    $0x3,%rbp *)
  0x4c; 0x01; 0xe5;                        (* 8d1 (+0x03b): add    %r12,%rbp *)
  0x8b; 0x45; 0x00;                        (* 8d4 (+0x03e): mov    0x0(%rbp),%eax *)
  0x48; 0x8b; 0x74; 0x24; 0x10;            (* 8d7 (+0x041): mov    0x10(%rsp),%rsi *)
  0x83; 0xf8; 0x00;                        (* 8dc (+0x046): cmp    $0x0,%eax *)
  0x74; 0x3b;                              (* 8df (+0x049): je     91c (+0x086) *)
  0x83; 0xf8; 0x06;                        (* 8e1 (+0x04b): cmp    $0x6,%eax *)
  0x74; 0x7f;                              (* 8e4 (+0x04e): je     965 (+0x0cf) *)
  0x83; 0xf8; 0x07;                        (* 8e6 (+0x050): cmp    $0x7,%eax *)
  0x0f; 0x84; 0xa2; 0x00; 0x00; 0x00;      (* 8e9 (+0x053): je     991 (+0x0fb) *)
  0x83; 0xf8; 0x08;                        (* 8ef (+0x059): cmp    $0x8,%eax *)
  0x0f; 0x84; 0x99; 0x00; 0x00; 0x00;      (* 8f2 (+0x05c): je     991 (+0x0fb) *)
  0x83; 0xf8; 0x01;                        (* 8f8 (+0x062): cmp    $0x1,%eax *)
  0x0f; 0x84; 0x83; 0x00; 0x00; 0x00;      (* 8fb (+0x065): je     984 (+0x0ee) *)
  0x83; 0xf8; 0x02;                        (* 901 (+0x06b): cmp    $0x2,%eax *)
  0x74; 0x7e;                              (* 904 (+0x06e): je     984 (+0x0ee) *)
  0x83; 0xf8; 0x05;                        (* 906 (+0x070): cmp    $0x5,%eax *)
  0x74; 0x79;                              (* 909 (+0x073): je     984 (+0x0ee) *)
  0x83; 0xf8; 0x09;                        (* 90b (+0x075): cmp    $0x9,%eax *)
  0x74; 0x74;                              (* 90e (+0x078): je     984 (+0x0ee) *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff; (* 910 (+0x07a): mov   $-7,%rax *)
  0xe9; 0x03; 0x01; 0x00; 0x00;            (* 917 (+0x081): jmp    a1f (+0x189) *)
  0x48; 0x8b; 0x03;                        (* 91c (+0x086): mov    (%rbx),%rax *)
  0x8b; 0x4d; 0x08;                        (* 91f (+0x089): mov    0x8(%rbp),%ecx *)
  0x4c; 0x8d; 0x04; 0x89;                  (* 922 (+0x08c): lea    (%rcx,%rcx,4),%r8 *)
  0x49; 0xc1; 0xe0; 0x03;                  (* 926 (+0x090): shl    $0x3,%r8 *)
  0x46; 0x0f; 0xb6; 0x44; 0x00; 0x01;      (* 92a (+0x094): movzbl 0x1(%rax,%r8,1),%r8d *)
  0x8b; 0x55; 0x0c;                        (* 930 (+0x09a): mov    0xc(%rbp),%edx *)
  0x4c; 0x8d; 0x0c; 0x92;                  (* 933 (+0x09d): lea    (%rdx,%rdx,4),%r9 *)
  0x49; 0xc1; 0xe1; 0x03;                  (* 937 (+0x0a1): shl    $0x3,%r9 *)
  0x46; 0x0a; 0x44; 0x08; 0x01;            (* 93b (+0x0a5): or     0x1(%rax,%r9,1),%r8b *)
  0x41; 0xf6; 0xc0; 0x10;                  (* 940 (+0x0aa): test   $0x10,%r8b *)
  0x74; 0x0c;                              (* 944 (+0x0ae): je     952 (+0x0bc) *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff; (* 946 (+0x0b0): mov   $-7,%rax *)
  0xe9; 0xcd; 0x00; 0x00; 0x00;            (* 94d (+0x0b7): jmp    a1f (+0x189) *)
  0x48; 0x89; 0xdf;                        (* 952 (+0x0bc): mov    %rbx,%rdi *)
  0x4c; 0x8b; 0x5e; 0x08;                  (* 955 (+0x0bf): mov    0x8(%rsi),%r11 *)
  0x89; 0xce;                              (* 959 (+0x0c3): mov    %ecx,%esi *)
  0xe8; 0xa0; 0xf6; 0xff; 0xff;            (* 95b (+0x0c5): call   0 (.Lext_trampoline) *)
  0xe9; 0x85; 0x00; 0x00; 0x00;            (* 960 (+0x0ca): jmp    9ea (+0x154) *)
  0x48; 0x89; 0xdf;                        (* 965 (+0x0cf): mov    %rbx,%rdi *)
  0x8b; 0x4d; 0x08;                        (* 968 (+0x0d2): mov    0x8(%rbp),%ecx *)
  0x8b; 0x55; 0x0c;                        (* 96b (+0x0d5): mov    0xc(%rbp),%edx *)
  0x4c; 0x8b; 0x5e; 0x20;                  (* 96e (+0x0d8): mov    0x20(%rsi),%r11 *)
  0x89; 0xce;                              (* 972 (+0x0dc): mov    %ecx,%esi *)
  0xe8; 0x87; 0xf6; 0xff; 0xff;            (* 974 (+0x0de): call   0 (.Lext_trampoline) *)
  0x48; 0x85; 0xc0;                        (* 979 (+0x0e3): test   %rax,%rax *)
  0x78; 0x6c;                              (* 97c (+0x0e6): js     9ea (+0x154) *)
  0x48; 0x83; 0xf0; 0x01;                  (* 97e (+0x0e8): xor    $0x1,%rax *)
  0xeb; 0x66;                              (* 982 (+0x0ec): jmp    9ea (+0x154) *)
  0x48; 0x89; 0xdf;                        (* 984 (+0x0ee): mov    %rbx,%rdi *)
  0x48; 0x89; 0xea;                        (* 987 (+0x0f1): mov    %rbp,%rdx *)
  0xe8; 0x17; 0xfc; 0xff; 0xff;            (* 98a (+0x0f4): call   5a6 (guard_scan_ext) *)
  0xeb; 0x59;                              (* 98f (+0x0f9): jmp    9ea (+0x154) *)
  0x4c; 0x8b; 0x5e; 0x30;                  (* 991 (+0x0fb): mov    0x30(%rsi),%r11 *)
  0x48; 0x89; 0xdf;                        (* 995 (+0x0ff): mov    %rbx,%rdi *)
  0x8b; 0x75; 0x08;                        (* 998 (+0x102): mov    0x8(%rbp),%esi *)
  0x48; 0x8d; 0x14; 0x24;                  (* 99b (+0x105): lea    (%rsp),%rdx *)
  0xe8; 0x5c; 0xf6; 0xff; 0xff;            (* 99f (+0x109): call   0 (.Lext_trampoline) *)
  0x48; 0x85; 0xc0;                        (* 9a4 (+0x10e): test   %rax,%rax *)
  0x7e; 0x41;                              (* 9a7 (+0x111): jle    9ea (+0x154) *)
  0x48; 0x8b; 0x44; 0x24; 0x10;            (* 9a9 (+0x113): mov    0x10(%rsp),%rax *)
  0x4c; 0x8b; 0x58; 0x30;                  (* 9ae (+0x118): mov    0x30(%rax),%r11 *)
  0x48; 0x89; 0xdf;                        (* 9b2 (+0x11c): mov    %rbx,%rdi *)
  0x8b; 0x75; 0x0c;                        (* 9b5 (+0x11f): mov    0xc(%rbp),%esi *)
  0x48; 0x8d; 0x54; 0x24; 0x08;            (* 9b8 (+0x122): lea    0x8(%rsp),%rdx *)
  0xe8; 0x3e; 0xf6; 0xff; 0xff;            (* 9bd (+0x127): call   0 (.Lext_trampoline) *)
  0x48; 0x85; 0xc0;                        (* 9c2 (+0x12c): test   %rax,%rax *)
  0x7e; 0x23;                              (* 9c5 (+0x12f): jle    9ea (+0x154) *)
  0x48; 0x8b; 0x04; 0x24;                  (* 9c7 (+0x131): mov    (%rsp),%rax *)
  0x48; 0x8b; 0x4c; 0x24; 0x08;            (* 9cb (+0x135): mov    0x8(%rsp),%rcx *)
  0x83; 0x7d; 0x00; 0x07;                  (* 9d0 (+0x13a): cmpl   $0x7,0x0(%rbp) *)
  0x74; 0x0b;                              (* 9d4 (+0x13e): je     9e1 (+0x14b) *)
  0x48; 0x39; 0xc8;                        (* 9d6 (+0x140): cmp    %rcx,%rax *)
  0x0f; 0x9e; 0xc0;                        (* 9d9 (+0x143): setle  %al *)
  0x0f; 0xb6; 0xc0;                        (* 9dc (+0x146): movzbl %al,%eax *)
  0xeb; 0x09;                              (* 9df (+0x149): jmp    9ea (+0x154) *)
  0x48; 0x39; 0xc8;                        (* 9e1 (+0x14b): cmp    %rcx,%rax *)
  0x0f; 0x9c; 0xc0;                        (* 9e4 (+0x14e): setl   %al *)
  0x0f; 0xb6; 0xc0;                        (* 9e7 (+0x151): movzbl %al,%eax *)
  0x48; 0x83; 0xf8; 0x01;                  (* 9ea (+0x154): cmp    $0x1,%rax *)
  0x74; 0x10;                              (* 9ee (+0x158): je     a00 (+0x16a) *)
  0x48; 0x83; 0xf8; 0xff;                  (* 9f0 (+0x15a): cmp    $-1,%rax *)
  0x74; 0x02;                              (* 9f4 (+0x15e): je     9f8 (+0x162) *)
  0xeb; 0x27;                              (* 9f6 (+0x160): jmp    a1f (+0x189) *)
  0xc7; 0x44; 0x24; 0x18; 0x01; 0x00; 0x00; 0x00; (* 9f8 (+0x162): movl $0x1,0x18(%rsp) *)
  0x49; 0xff; 0xc7;                        (* a00 (+0x16a): inc    %r15 *)
  0xe9; 0xb8; 0xfe; 0xff; 0xff;            (* a03 (+0x16d): jmp    8c0 (+0x02a) *)
  0x83; 0x7c; 0x24; 0x18; 0x00;            (* a08 (+0x172): cmpl   $0x0,0x18(%rsp) *)
  0x75; 0x07;                              (* a0d (+0x177): jne    a16 (+0x180) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;            (* a0f (+0x179): mov    $0x1,%eax *)
  0xeb; 0x11;                              (* a14 (+0x17e): jmp    a27 (+0x191) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff; (* a16 (+0x180): mov   $-1,%rax *)
  0xeb; 0x08;                              (* a1d (+0x187): jmp    a27 (+0x191) *)
  0x4d; 0x85; 0xf6;                        (* a1f (+0x189): test   %r14,%r14 *)
  0x74; 0x03;                              (* a22 (+0x18c): je     a27 (+0x191) *)
  0x4d; 0x89; 0x3e;                        (* a24 (+0x18e): mov    %r15,(%r14) *)
  0x48; 0x83; 0xc4; 0x28;                  (* a27 (+0x191): add    $0x28,%rsp *)
  0x41; 0x5f;                              (* a2b (+0x195): pop    %r15 *)
  0x41; 0x5e;                              (* a2d (+0x197): pop    %r14 *)
  0x41; 0x5d;                              (* a2f (+0x199): pop    %r13 *)
  0x41; 0x5c;                              (* a31 (+0x19b): pop    %r12 *)
  0x5d;                                    (* a33 (+0x19d): pop    %rbp *)
  0x5b;                                    (* a34 (+0x19e): pop    %rbx *)
  0xc3                                     (* a35 (+0x19f): ret *)
];;

let TCALC_X86_DECIDE_GUARDS_EXT_EXEC = X86_MK_EXEC_RULE tcalc_x86_decide_guards_ext_mc;;
let BYTES_LOADED_EXT_DECIDE_GUARDS =
  prove_ext_slice_loaded 0x0896 tcalc_x86_decide_guards_ext_mc;;

(* ========================================================================= *)
(* Helper word/flag/frame lemmas for decide_guards_ext                       *)
(* ========================================================================= *)

let EXT_MAYCHANGE_BYTES_0 = prove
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

let EXT_MAYCHANGE_PAIR_BYTES_0 = prove
 (`!c (a:int64). MAYCHANGE [c; memory :> bytes (a, 0)] = MAYCHANGE [c]`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[MAYCHANGE] THEN
  REWRITE_TAC[EXT_MAYCHANGE_BYTES_0; MAYCHANGE]);;

let EXT_WORD_40_MUL_64 = prove
 (`!i. word_shl (word_add (word i:int64) (word (4 * val (word i:int64)))) 3 = word (40 * i)`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SHL; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64;
              ARITH_RULE `2 EXP 3 = 8`; ARITH_RULE `a * 8 = 8 * a`] THEN
  CONV_TAC MOD_DOWN_CONV THEN AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let EXT_WORD_40_MUL_ZX32 = prove
 (`(!u:int32.
     word_shl (word_add (word_zx u:int64) (word (4 * val (word_zx u:int64)))) 3 =
     word (40 * val u)) /\
   (!u:int32.
     word_shl (word_add (word_zx u:int64) (word (4 * val u))) 3 =
     word (40 * val u))`,
  CONJ_TAC THEN GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SHL; VAL_WORD_ADD; VAL_WORD_ZX_GEN; VAL_WORD;
              DIMINDEX_64; ARITH_RULE `2 EXP 3 = 8`; ARITH_RULE `a * 8 = 8 * a`] THEN
  CONV_TAC MOD_DOWN_CONV THEN AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let EXT_ORB_TEST10_EQ = prove
 (`!(a:byte) (b:byte).
     word_and (word_subword
       (word_join (word_subword (word_zx a:int64) (8,56):(56)word)
                  (word_or (word_subword (word_zx a:int64) (0,8):byte) b):int64)
       (0,8):byte) (word 16) =
     word_and (word_or a b) (word 16)`,
  CONV_TAC WORD_BLAST);;

let EXT_TEST64_JLE_EQ = prove
 (`!x:int64.
     ((ival x < &0 \/ val x = 0) <=> ival x <= &0) /\
     ((~(ival x < &0) /\ ~(val x = 0)) <=> ~(ival x <= &0))`,
  GEN_TAC THEN
  SUBGOAL_THEN `(val (x:int64) = 0) <=> (ival x = &0)` SUBST1_TAC THENL
  [REWRITE_TAC[VAL_EQ_0; GSYM IVAL_EQ_0]; INT_ARITH_TAC]);;

let EXT_IVAL_SUB_LT_EQ = prove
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

let EXT_CMP64_SETL_ZBL = prove
 (`!(hi:(56)word) (a:int64) (b:int64).
     (word_zx (word_zx (word (val (word_join hi
       (if ~(ival (word_sub a b) < &0 <=> ~(ival a - ival b = ival (word_sub a b)))
        then (word 1:byte) else (word 0:byte)):int64) MOD 256):byte):int32):int64) =
     if ival a < ival b then word 1 else word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SETCC_JOIN_ZBL_64] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM EXT_IVAL_SUB_LT_EQ] THEN CONV_TAC TAUT);;

let EXT_CMP64_SETLE_ZBL = prove
 (`!(hi:(56)word) (a:int64) (b:int64).
     (word_zx (word_zx (word (val (word_join hi
       (if ~(ival (word_sub a b) < &0 <=> ~(ival a - ival b = ival (word_sub a b))) \/
           val (word_sub a b) = 0
        then (word 1:byte) else (word 0:byte)):int64) MOD 256):byte):int32):int64) =
     if ival a <= ival b then word 1 else word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SETCC_JOIN_ZBL_64] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `~(ival (word_sub (a:int64) (b:int64)) < &0 <=>
                  ~(ival a - ival b = ival (word_sub a b))) <=>
                ival a < ival b` SUBST1_TAC THENL
  [REWRITE_TAC[GSYM EXT_IVAL_SUB_LT_EQ] THEN CONV_TAC TAUT;
   REWRITE_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; GSYM IVAL_EQ] THEN INT_ARITH_TAC]);;

let EXT_WORD_XOR_1_64 = prove
 (`!x:int64. word_xor x (word 1) = word_xor x (word 1)`,
  GEN_TAC THEN REFL_TAC);;

(* ========================================================================= *)
(* Shared epilogue & fail-exit sublemmas for tcalc_x86_decide_guards_ext     *)
(* ========================================================================= *)

let TCALC_X86_DGX_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word pc) tcalc_x86_decide_guards_ext_mc /\
            read RIP s = word (pc + 0x191) /\
            read RSP s = word_sub (stackpointer:int64) (word 88) /\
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
       (MAYCHANGE [RSP; RIP; RBX; RBP; R12; R13; R14; R15] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let TCALC_X86_DGX_FAIL_EXIT = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 out_fail idx rv.
     (~(out_fail = word 0)
      ==> nonoverlapping (word pc, 416) (out_fail, 8) /\
          nonoverlapping (word_sub (stackpointer:int64) (word 88), 96) (out_fail, 8))
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_decide_guards_ext_mc /\
                read RIP s = word (pc + 0x189) /\
                read RSP s = word_sub (stackpointer:int64) (word 88) /\
                read RAX s = rv /\
                read R14 s = out_fail /\
                read R15 s = idx /\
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
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = idx))
           (MAYCHANGE [RSP; RIP; RBX; RBP; R12; R13; R14; R15] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8)] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_TAC THEN
  ASM_CASES_TAC `out_fail:int64 = word 0` THENL [
    ASM_REWRITE_TAC[EXT_MAYCHANGE_BYTES_0] THEN
    ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
    X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (3--10) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN SAFE_MONOTONE_MAYCHANGE_TAC;
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `nonoverlapping (word pc:int64, 416) (out_fail:int64, 8) /\
                  nonoverlapping (word_sub (stackpointer:int64) (word 88):int64, 96) (out_fail:int64, 8)`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
    X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (3--11) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `88`)) THEN REWRITE_TAC (stack_frame_rews `88`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    SAFE_MONOTONE_MAYCHANGE_TAC
  ]);;

(* ========================================================================= *)
(* Compositional callee contracts for eval_arith and guard_scan_ext          *)
(* ========================================================================= *)

let ext_eval_arith_contract = new_definition
 `ext_eval_arith_contract (fn_arith:int64) (vm:int64) (arith_f:A->int32->int64#int64)
                          (vm_mem:A->x86state->bool) <=>
    !st:A a:int32 out_p:int64 sp:int64 ret:int64.
      nonoverlapping (word_sub sp (word 64), 72) (out_p, 8)
      ==> ensures x86
            (\s. read RIP s = fn_arith /\
                 read RSP s = sp /\
                 read (memory :> bytes64 sp) s = ret /\
                 read RDI s = vm /\ read ESI s = a /\ read RDX s = out_p /\
                 vm_mem st s)
            (\s. read RIP s = ret /\
                 read RSP s = word_add sp (word 8) /\
                 read RAX s = FST (arith_f st a) /\
                 (~(ival (FST (arith_f st a)) <= &0)
                  ==> read (memory :> bytes64 out_p) s = SND (arith_f st a)) /\
                 vm_mem st s)
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (word_sub sp (word 64), 64);
                        memory :> bytes (out_p, 8)] ,,
             MAYCHANGE [events])`;;

let ext_guard_scan_ext_contract = new_definition
 `ext_guard_scan_ext_contract (pc:num) (vm:int64) (ext:int64) (guards:int64) (nguards:int64)
                              (scan_f:A->num->int64#A)
                              (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A i:num sp:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      i < val nguards
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                 read RIP s = word (pc + 0x5a6) /\
                 read RSP s = sp /\
                 read (memory :> bytes64 sp) s = ret /\
                 read RDI s = vm /\ read RSI s = ext /\
                 read RDX s = word_add guards (word (40 * i)) /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 vm_mem st s)
            (\s. read RIP s = ret /\
                 read RSP s = word_add sp (word 8) /\
                 read RAX s = FST (scan_f st i) /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 vm_mem (SND (scan_f st i)) s)
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (word_sub sp (word 480), 480)] ,,
             ws_frame ,,
             MAYCHANGE [events])`;;

(* Concrete linking theorem: TCALC_X86_GUARD_SCAN_EXT_CORRECT directly meets
   ext_guard_scan_ext_contract when every guard i has valid guard_scan_ext_spec inputs. *)
let TCALC_X86_GUARD_SCAN_EXT_MEETS_CONTRACT = prove
 (`!pc vm ext guards (nguards:int64) nodes slots heads slot_opened
    bind_p env_p trail seen_buf work pairs
    nnodes nslots nheads nsl capbind capenv captrail capwork mask
    fuel_en first_occ fn_same fn_poss fn_hb
    vm_mem vm_fuel vm_fuel_dec hb_idx_f hb_open_f same_f poss_f
    flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn
    g_kind g_space g_a g_num g_bidx g_hopen g_seen_ptr g_nseen g_seen_fn g_nsteps
    sp_lo.
     ext_head_bucket_contract fn_hb vm hb_idx_f hb_open_f vm_mem /\
     ext_same_contract fn_same vm same_f vm_mem
       (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
     ext_possible_contract fn_poss vm poss_f vm_mem
       (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
     (!st0:A s. vm_mem st0 s ==> read (memory :> bytes64 (word_add vm (word 144))) s = vm_fuel st0) /\
     (!st0:A s i. i < val nguards /\ vm_mem st0 s
        ==> ext_guard_scan_ro_mem vm ext (word_add guards (word (40 * i)))
              nodes slots heads slot_opened (g_seen_ptr i)
              nnodes nslots nheads nsl (g_nseen i) fuel_en first_occ fn_same fn_poss fn_hb flags_fn
              sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn (g_seen_fn i)
              (g_kind i) (g_space i) (g_a i) (g_num i) (g_bidx i) (g_hopen i) s) /\
     (!i sp. i < val nguards /\ sp = sp_lo
        ==> gs_nonoverlap pc vm ext (word_add guards (word (40 * i)))
              nodes slots heads slot_opened (g_seen_ptr i)
              bind_p env_p trail seen_buf work pairs
              nnodes nslots nheads nsl (g_nseen i) capbind capenv captrail capwork mask sp) /\
     (!st0:A s s'.
        vm_mem st0 s /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub sp_lo (word 480), 480)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem st0 s') /\
     (!st0:A s s'.
        vm_mem st0 s /\
        read (memory :> bytes64 (word_add vm (word 144))) s' = word_sub (vm_fuel st0) (word 1) /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub sp_lo (word 480), 480);
                    memory :> bytes (word_add vm (word 144), 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem (vm_fuel_dec st0) s') /\
     0 < nheads /\
     (bk_first (word 0) = word 0xffffffff \/ val (bk_first (word 0)) < nslots) /\
     (!j:int32. val j < nslots
        ==> (sl_schema j = word 0 ==> val (sl_label j) < nnodes) /\
            (sl_next j = word 0xffffffff \/ val (sl_next j) < nslots) /\
            (sl_hnext j = word 0xffffffff \/ val (sl_hnext j) < nslots)) /\
     40 * nnodes <= 2 EXP 64 /\ 40 * nslots <= 2 EXP 64 /\ 16 * nheads <= 2 EXP 64 /\
     4 * val nsl <= 2 EXP 64 /\
     (!i. i < val nguards
        ==> let bidx = if g_hopen i = word 2 then hb_idx_f (g_a i) else g_bidx i in
            let head_open = if g_hopen i = word 2 then hb_open_f (g_a i) else g_hopen i in
            let expected = if g_kind i = word 2 \/ g_kind i = word 9 then g_num i else word 0 in
            let phase0 = if head_open = word 0 /\ bidx = word 0xffffffff then word 1 else word 0 in
            let cur0 = if ~(head_open = word 0) then first_occ
                       else if bidx = word 0xffffffff then bk_first (word 0)
                       else bk_first bidx in
            (!st:A. ~(g_kind i = word 9 /\ ~(g_num i = word 0) /\ g_seen_ptr i = word 0)
                    ==> gs_loop_halts (g_nsteps i) fuel_en vm_fuel vm_fuel_dec same_f poss_f
                          flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
                          bk_first slot_opened nsl opened_fn (g_seen_fn i) (g_kind i) (g_space i) (g_a i)
                          head_open bidx expected phase0 (word 0) (word 0) cur0 st) /\
            val (g_a i) < nnodes /\
            (head_open = word 0 /\ ~(bidx = word 0xffffffff) ==> val bidx < nheads) /\
            (cur0 = word 0xffffffff \/ val cur0 < nslots) /\
            (g_kind i = word 9 ==> val (g_num i) = g_nseen i) /\
            g_nseen i < 2 EXP 62 /\ 8 * g_nseen i <= 2 EXP 64)
     ==> !st:A i:num ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
           i < val nguards
           ==> ensures x86
                 (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                      read RIP s = word (pc + 0x5a6) /\
                      read RSP s = sp_lo /\
                      read (memory :> bytes64 sp_lo) s = ret /\
                      read RDI s = vm /\ read RSI s = ext /\
                      read RDX s = word_add guards (word (40 * i)) /\
                      read RBX s = rbx0 /\ read RBP s = rbp0 /\
                      read R12 s = r12_0 /\ read R13 s = r13_0 /\
                      read R14 s = r14_0 /\ read R15 s = r15_0 /\
                      vm_mem st s)
                 (\s. let res = guard_scan_ext_spec (g_nsteps i) fuel_en first_occ vm_fuel vm_fuel_dec
                                  hb_idx_f hb_open_f same_f poss_f
                                  flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
                                  bk_first slot_opened nsl opened_fn (g_seen_ptr i) (g_seen_fn i)
                                  (g_kind i) (g_space i) (g_a i) (g_num i) (g_bidx i) (g_hopen i) st in
                      read RIP s = ret /\
                      read RSP s = word_add sp_lo (word 8) /\
                      read RAX s = FST res /\
                      read RBX s = rbx0 /\ read RBP s = rbp0 /\
                      read R12 s = r12_0 /\ read R13 s = r13_0 /\
                      read R14 s = r14_0 /\ read R15 s = r15_0 /\
                      vm_mem (SND res) s)
                 (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
                  MAYCHANGE SOME_FLAGS ,,
                  MAYCHANGE [memory :> bytes (word_sub sp_lo (word 480), 480)] ,,
                  ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs
                                    capbind capenv captrail nnodes capwork mask ,,
                  MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (SPECL
    [`(g_nsteps:num->num) i`; `pc:num`; `vm:int64`; `ext:int64`;
     `word_add guards (word (40 * i)):int64`; `nodes:int64`; `slots:int64`; `heads:int64`;
     `slot_opened:int64`; `(g_seen_ptr:num->int64) i`;
     `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
     `nnodes:num`; `nslots:num`; `nheads:num`; `nsl:int64`; `(g_nseen:num->num) i`;
     `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
     `fuel_en:int32`; `first_occ:int32`; `fn_same:int64`; `fn_poss:int64`; `fn_hb:int64`;
     `vm_mem:A->x86state->bool`; `vm_fuel:A->int64`; `vm_fuel_dec:A->A`;
     `hb_idx_f:int32->int32`; `hb_open_f:int32->int32`;
     `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
     `flags_fn:int32->byte`; `sl_id:int32->int64`; `sl_label:int32->int32`;
     `sl_schema:int32->int32`; `sl_space:int32->int32`; `sl_next:int32->int32`; `sl_hnext:int32->int32`;
     `bk_first:int32->int32`; `opened_fn:int32->int32`; `(g_seen_fn:num->num->int64) i`;
     `(g_kind:num->int32) i`; `(g_space:num->int32) i`; `(g_a:num->int32) i`;
     `(g_num:num->int64) i`; `(g_bidx:num->int32) i`; `(g_hopen:num->int32) i`; `st:A`;
     `sp_lo:int64`; `ret:int64`;
     `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
    TCALC_X86_GUARD_SCAN_EXT_CORRECT) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN
  ANTS_TAC THENL [
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM (fun th ->
      if is_forall (concl th) &&
         can (find_term (fun t -> is_const t && fst (dest_const t) = "gs_loop_halts")) (concl th) then
        STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] (MP (SPEC `i:num` th) (ASSUME `i < val (nguards:int64)`)))
      else fail()) THEN
    REPEAT CONJ_TAC THEN
    TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[gs_write_frame] THEN
    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      MATCH_ACCEPT_TAC SUBSUMED_REFL;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
    ]
  ]);;

(* ========================================================================= *)
(* Read-only memory predicate & pure recursive specification                 *)
(* ========================================================================= *)

let ext_decide_guards_ro_mem = new_definition
 `ext_decide_guards_ro_mem (vm:int64) (ext:int64) (guards:int64) (nguards:int64) (nodes:int64)
                           (nnodes:num) (fn_same:int64) (fn_poss:int64) (fn_arith:int64)
                           (flags_fn:int32->byte)
                           (g_kind:num->int32) (g_a:num->int32) (g_b:num->int32) (s:x86state) <=>
    read (memory :> bytes64 vm) s = nodes /\
    read (memory :> bytes64 (word_add ext (word 8))) s = fn_same /\
    read (memory :> bytes64 (word_add ext (word 32))) s = fn_poss /\
    read (memory :> bytes64 (word_add ext (word 48))) s = fn_arith /\
    (!u:int32. val u < nnodes
       ==> read (memory :> bytes8 (word_add (word_add nodes (word (40 * val u))) (word 1))) s = flags_fn u) /\
    (!i:num. i < val nguards
       ==> let p = word_add guards (word (40 * i)) in
           read (memory :> bytes32 p) s = g_kind i /\
           read (memory :> bytes32 (word_add p (word 8))) s = g_a i /\
           read (memory :> bytes32 (word_add p (word 12))) s = g_b i)`;;

let eval_one_ext_guard_spec = new_definition
 `eval_one_ext_guard_spec
    (flags_fn:int32->byte)
    (same_f:A->int32->int32->int64#A) (poss_f:A->int32->int32->int64#A)
    (arith_f:A->int32->int64#int64) (scan_f:A->num->int64#A)
    (g_kind:num->int32) (g_a:num->int32) (g_b:num->int32)
    (i:num) (st:A) : int64#A =
    let k = g_kind i in
    if k = word 0 then
      if ~(word_and (word_or (flags_fn (g_a i)) (flags_fn (g_b i))) (word 16) = word 0)
      then (word 0xfffffffffffffff9, st)
      else same_f st (g_a i) (g_b i)
    else if k = word 6 then
      let pr = poss_f st (g_a i) (g_b i) in
      ((if ival (FST pr) < &0 then FST pr else word_xor (FST pr) (word 1)), SND pr)
    else if k = word 7 \/ k = word 8 then
      let ea = arith_f st (g_a i) in
      if ival (FST ea) <= &0 then (FST ea, st)
      else
        let eb = arith_f st (g_b i) in
        if ival (FST eb) <= &0 then (FST eb, st)
        else
          ((if k = word 7
            then (if ival (SND ea) < ival (SND eb) then word 1 else word 0)
            else (if ival (SND ea) <= ival (SND eb) then word 1 else word 0)),
           st)
    else if k = word 1 \/ k = word 2 \/ k = word 5 \/ k = word 9 then
      scan_f st i
    else
      (word 0xfffffffffffffff9, st)`;;

let decide_guards_ext_loop_spec = new_recursive_definition num_RECURSION
 `(decide_guards_ext_loop_spec 0 flags_fn same_f poss_f arith_f scan_f
     g_kind g_a g_b (i:num) (any_undet:bool) (st:A) =
     ((if any_undet then word 0xffffffffffffffff else word 1):int64, F, 0, st)) /\
  (decide_guards_ext_loop_spec (SUC cnt) flags_fn same_f poss_f arith_f scan_f
     g_kind g_a g_b i any_undet st =
     let r = eval_one_ext_guard_spec flags_fn same_f poss_f arith_f scan_f g_kind g_a g_b i st in
     let rc = FST r in
     let st1 = SND r in
     if rc = word 1 then
       decide_guards_ext_loop_spec cnt flags_fn same_f poss_f arith_f scan_f
         g_kind g_a g_b (SUC i) any_undet st1
     else if rc = word 0xffffffffffffffff then
       decide_guards_ext_loop_spec cnt flags_fn same_f poss_f arith_f scan_f
         g_kind g_a g_b (SUC i) T st1
     else
       (rc, T, i, st1))`;;

let decide_guards_ext_spec = new_definition
 `decide_guards_ext_spec flags_fn same_f poss_f arith_f scan_f g_kind g_a g_b (nguards:int64) (st:A) =
    decide_guards_ext_loop_spec (val nguards) flags_fn same_f poss_f arith_f scan_f
      g_kind g_a g_b 0 F st`;;

(* Pure mathematical property: definite refusal (0) or error/host (< -1)
   always beats any earlier undetermined (-1) guard. *)
let DECIDE_GUARDS_EXT_REFUSAL_BEATS_UNDET = prove
 (`!cnt flags_fn same_f poss_f arith_f scan_f g_kind g_a g_b i any_undet (st:A).
     let res = decide_guards_ext_loop_spec cnt flags_fn same_f poss_f arith_f scan_f
                 g_kind g_a g_b i any_undet st in
     (FST res = word 1 ==> ~any_undet /\ ~FST (SND res)) /\
     (FST res = word 0xffffffffffffffff ==> ~FST (SND res)) /\
     (~(FST res = word 1) /\ ~(FST res = word 0xffffffffffffffff)
      ==> FST (SND res) /\ i <= FST (SND (SND res)) /\ FST (SND (SND res)) < i + cnt)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[decide_guards_ext_loop_spec; LET_DEF; LET_END_DEF; FST; SND] THENL [
    COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    REPEAT COND_CASES_TAC THENL [
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`flags_fn:int32->byte`; `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
         `arith_f:A->int32->int64#int64`; `scan_f:A->num->int64#A`;
         `g_kind:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
         `SUC i`; `any_undet:bool`; `SND (eval_one_ext_guard_spec flags_fn same_f poss_f arith_f scan_f g_kind g_a g_b i (st:A))`]) THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `FST (SND (decide_guards_ext_loop_spec cnt flags_fn same_f poss_f arith_f scan_f
                                g_kind g_a g_b (SUC i) any_undet
                                (SND (eval_one_ext_guard_spec flags_fn same_f poss_f arith_f scan_f g_kind g_a g_b i (st:A))))) /\
                    SUC i <= FST (SND (SND (decide_guards_ext_loop_spec cnt flags_fn same_f poss_f arith_f scan_f
                                g_kind g_a g_b (SUC i) any_undet
                                (SND (eval_one_ext_guard_spec flags_fn same_f poss_f arith_f scan_f g_kind g_a g_b i (st:A)))))) /\
                    FST (SND (SND (decide_guards_ext_loop_spec cnt flags_fn same_f poss_f arith_f scan_f
                                g_kind g_a g_b (SUC i) any_undet
                                (SND (eval_one_ext_guard_spec flags_fn same_f poss_f arith_f scan_f g_kind g_a g_b i (st:A)))))) < SUC i + cnt`
        STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`flags_fn:int32->byte`; `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
         `arith_f:A->int32->int64#int64`; `scan_f:A->num->int64#A`;
         `g_kind:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
         `SUC i`; `T`; `SND (eval_one_ext_guard_spec flags_fn same_f poss_f arith_f scan_f g_kind g_a g_b i (st:A))`]) THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `FST (SND (decide_guards_ext_loop_spec cnt flags_fn same_f poss_f arith_f scan_f
                                g_kind g_a g_b (SUC i) T
                                (SND (eval_one_ext_guard_spec flags_fn same_f poss_f arith_f scan_f g_kind g_a g_b i (st:A))))) /\
                    SUC i <= FST (SND (SND (decide_guards_ext_loop_spec cnt flags_fn same_f poss_f arith_f scan_f
                                g_kind g_a g_b (SUC i) T
                                (SND (eval_one_ext_guard_spec flags_fn same_f poss_f arith_f scan_f g_kind g_a g_b i (st:A)))))) /\
                    FST (SND (SND (decide_guards_ext_loop_spec cnt flags_fn same_f poss_f arith_f scan_f
                                g_kind g_a g_b (SUC i) T
                                (SND (eval_one_ext_guard_spec flags_fn same_f poss_f arith_f scan_f g_kind g_a g_b i (st:A)))))) < SUC i + cnt`
        STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
      ASM_REWRITE_TAC[FST; SND] THEN ARITH_TAC
    ]
  ]);;

(* ========================================================================= *)
(* Write frame & nonoverlapping bundle for tcalc_x86_decide_guards_ext       *)
(* Stack depth: 88B own frame + 8B call + 480B guard_scan_ext = 576B         *)
(* ========================================================================= *)

let dgx_write_frame = new_definition
 `dgx_write_frame (stackpointer:int64) (out_fail:int64)
                  (vm:int64) (bind_p:int64) (env_p:int64) (trail:int64) (seen_buf:int64)
                  (work:int64) (pairs:int64)
                  (capbind:num) (capenv:num) (captrail:int64) (nnodes:num) (capwork:int64) (mask:int64) =
    MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
    MAYCHANGE SOME_FLAGS ,,
    MAYCHANGE [memory :> bytes (word_sub stackpointer (word 576), 576);
               memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8)] ,,
    ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs
                      capbind capenv captrail nnodes capwork mask ,,
    MAYCHANGE [events]`;;

let dgx_nonoverlap = new_definition
 `dgx_nonoverlap (pc:num) (vm:int64) (ext:int64) (guards:int64) (nguards:int64) (nodes:int64)
                 (out_fail:int64)
                 (bind_p:int64) (env_p:int64) (trail:int64) (seen_buf:int64) (work:int64) (pairs:int64)
                 (nnodes:num) (capbind:num) (capenv:num) (captrail:int64) (capwork:int64) (mask:int64)
                 (stackpointer:int64) <=>
    let code_r = (word pc:int64, 3389) in
    let sp_all = (word_sub stackpointer (word 576), 584) in
    let vm_r = (vm, 232) in
    let ext_r = (ext, 176) in
    let guards_r = (guards, 40 * val nguards) in
    let nodes_r = (nodes, 40 * nnodes) in
    let bind_r = (bind_p, 4 * capbind) in
    let env_r = (env_p, 4 * capenv) in
    let trail_r = (trail, 8 * val captrail) in
    let seen_r = (seen_buf, 4 * nnodes) in
    let work_r = (work, 4 * val capwork) in
    let pairs_r = (pairs, 16 * (val mask + 1)) in
    nonoverlapping code_r sp_all /\
    nonoverlapping code_r vm_r /\
    nonoverlapping code_r bind_r /\
    nonoverlapping code_r env_r /\
    nonoverlapping code_r trail_r /\
    nonoverlapping code_r seen_r /\
    nonoverlapping code_r work_r /\
    nonoverlapping code_r pairs_r /\
    nonoverlapping sp_all vm_r /\
    nonoverlapping sp_all ext_r /\
    nonoverlapping sp_all guards_r /\
    nonoverlapping sp_all nodes_r /\
    nonoverlapping sp_all bind_r /\
    nonoverlapping sp_all env_r /\
    nonoverlapping sp_all trail_r /\
    nonoverlapping sp_all seen_r /\
    nonoverlapping sp_all work_r /\
    nonoverlapping sp_all pairs_r /\
    nonoverlapping vm_r ext_r /\
    nonoverlapping vm_r guards_r /\
    nonoverlapping vm_r nodes_r /\
    nonoverlapping vm_r bind_r /\
    nonoverlapping vm_r env_r /\
    nonoverlapping vm_r trail_r /\
    nonoverlapping vm_r seen_r /\
    nonoverlapping vm_r work_r /\
    nonoverlapping vm_r pairs_r /\
    nonoverlapping ext_r bind_r /\
    nonoverlapping ext_r env_r /\
    nonoverlapping ext_r trail_r /\
    nonoverlapping ext_r seen_r /\
    nonoverlapping ext_r work_r /\
    nonoverlapping ext_r pairs_r /\
    nonoverlapping guards_r bind_r /\
    nonoverlapping guards_r env_r /\
    nonoverlapping guards_r trail_r /\
    nonoverlapping guards_r seen_r /\
    nonoverlapping guards_r work_r /\
    nonoverlapping guards_r pairs_r /\
    nonoverlapping nodes_r bind_r /\
    nonoverlapping nodes_r env_r /\
    nonoverlapping nodes_r trail_r /\
    nonoverlapping nodes_r seen_r /\
    nonoverlapping nodes_r work_r /\
    nonoverlapping nodes_r pairs_r /\
    (~(out_fail = word 0)
     ==> nonoverlapping (out_fail, 8) code_r /\
         nonoverlapping (out_fail, 8) sp_all /\
         nonoverlapping (out_fail, 8) vm_r /\
         nonoverlapping (out_fail, 8) ext_r /\
         nonoverlapping (out_fail, 8) guards_r /\
         nonoverlapping (out_fail, 8) nodes_r /\
         nonoverlapping (out_fail, 8) bind_r /\
         nonoverlapping (out_fail, 8) env_r /\
         nonoverlapping (out_fail, 8) trail_r /\
         nonoverlapping (out_fail, 8) seen_r /\
         nonoverlapping (out_fail, 8) work_r /\
         nonoverlapping (out_fail, 8) pairs_r)`;;

let DGX_NONOVERLAP_SLICE =
  prove_ext_slice_nonoverlap 0x0896 tcalc_x86_decide_guards_ext_mc;;

let DGX_SP_SUB_NONOVERLAP = prove_sp_subframe_nonoverlap 576 88;;
let UNPACK_DGX_NONOVERLAP_TAC : tactic =
  UNPACK_EXT_NONOVERLAP_TAC dgx_nonoverlap DGX_NONOVERLAP_SLICE DGX_SP_SUB_NONOVERLAP `pc + 0x896`;;

let EXT_DGX_RO_PRESERVED = prove
 (`!pc vm ext guards nguards nodes out_fail
    bind_p env_p trail seen_buf work pairs
    nnodes capbind capenv captrail capwork mask stackpointer
    fn_same fn_poss fn_arith flags_fn g_kind g_a g_b s s'.
     dgx_nonoverlap pc vm ext guards nguards nodes out_fail
                    bind_p env_p trail seen_buf work pairs
                    nnodes capbind capenv captrail capwork mask stackpointer /\
     ext_decide_guards_ro_mem vm ext guards nguards nodes nnodes fn_same fn_poss fn_arith flags_fn g_kind g_a g_b s /\
     dgx_write_frame stackpointer out_fail vm bind_p env_p trail seen_buf work pairs
                     capbind capenv captrail nnodes capwork mask s s'
     ==> ext_decide_guards_ro_mem vm ext guards nguards nodes nnodes fn_same fn_poss fn_arith flags_fn g_kind g_a g_b s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[dgx_nonoverlap; ext_decide_guards_ro_mem; dgx_write_frame; ext_core_ws_frame;
              SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `out_fail:int64 = word 0` THENL [
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `out_fail:int64 = word 0`; EXT_MAYCHANGE_PAIR_BYTES_0; EXT_MAYCHANGE_BYTES_0]) THEN
    REPEAT CONJ_TAC THEN
    TRY (X_GEN_TAC `u:int32` THEN DISCH_TAC THEN
         SUBGOAL_THEN `40 * val (u:int32) + 40 <= 40 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC]) THEN
    TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN
         SUBGOAL_THEN `40 * i + 40 <= 40 * val (nguards:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
         REPEAT CONJ_TAC) THEN
    PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN `nonoverlapping (out_fail:int64, 8) (word pc:int64, 3389) /\
                  nonoverlapping (out_fail, 8) (word_sub stackpointer (word 576), 584) /\
                  nonoverlapping (out_fail, 8) (vm, 232) /\
                  nonoverlapping (out_fail, 8) (ext, 176) /\
                  nonoverlapping (out_fail, 8) (guards, 40 * val (nguards:int64)) /\
                  nonoverlapping (out_fail, 8) (nodes, 40 * nnodes)`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `~(out_fail:int64 = word 0)`]) THEN
    REPEAT CONJ_TAC THEN
    TRY (X_GEN_TAC `u:int32` THEN DISCH_TAC THEN
         SUBGOAL_THEN `40 * val (u:int32) + 40 <= 40 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC]) THEN
    TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN
         SUBGOAL_THEN `40 * i + 40 <= 40 * val (nguards:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
         REPEAT CONJ_TAC) THEN
    PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
  ]);;

(* ========================================================================= *)
(* Main Loop Lemma: .Ldgx_loop (+0x02a = pc + 0x8c0)                         *)
(* ========================================================================= *)

let TCALC_X86_DGX_LOOP = prove
 (`!cnt pc vm ext guards nguards nodes out_fail out_fail0
    bind_p env_p trail seen_buf work pairs
    nnodes capbind capenv captrail capwork mask
    fn_same fn_poss fn_arith
    vm_mem same_f poss_f arith_f scan_f
    flags_fn g_kind g_a g_b
    i any_undet st
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      val nguards - i = cnt /\ i <= val nguards /\
      ext_same_contract fn_same vm same_f vm_mem
        (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
      ext_possible_contract fn_poss vm poss_f vm_mem
        (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
      ext_eval_arith_contract fn_arith vm arith_f vm_mem /\
      ext_guard_scan_ext_contract pc vm ext guards nguards scan_f vm_mem
        (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
      (!st0:A s s'.
         vm_mem st0 s /\
         (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
          MAYCHANGE SOME_FLAGS ,,
          MAYCHANGE [memory :> bytes (word_sub stackpointer (word 576), 576);
                     memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8)] ,,
          MAYCHANGE [events]) s s'
         ==> vm_mem st0 s') /\
      (!j:num. j < val nguards /\ g_kind j = word 0 ==> val (g_a j) < nnodes /\ val (g_b j) < nnodes) /\
      40 * nnodes <= 2 EXP 64 /\ 40 * val nguards <= 2 EXP 64 /\
      dgx_nonoverlap pc vm ext guards nguards nodes out_fail
                     bind_p env_p trail seen_buf work pairs
                     nnodes capbind capenv captrail capwork mask stackpointer
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                 read RIP s = word (pc + 0x8c0) /\
                 read RSP s = word_sub (stackpointer:int64) (word 88) /\
                 read RBX s = vm /\ read R12 s = guards /\ read R13 s = nguards /\
                 read R14 s = out_fail /\ read R15 s = word i /\
                 read (memory :> bytes64 (word_sub stackpointer (word 72))) s = ext /\
                 read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                 read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                 ext_decide_guards_ro_mem vm ext guards nguards nodes nnodes fn_same fn_poss fn_arith flags_fn g_kind g_a g_b s /\
                 vm_mem st s)
            (\s. let res = decide_guards_ext_loop_spec cnt flags_fn same_f poss_f arith_f scan_f
                             g_kind g_a g_b i any_undet st in
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 read RAX s = FST res /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 (~(out_fail = word 0)
                  ==> read (memory :> bytes64 out_fail) s =
                      if FST (SND res) then word (FST (SND (SND res))) else out_fail0) /\
                 vm_mem (SND (SND (SND res))) s)
            (dgx_write_frame stackpointer out_fail vm bind_p env_p trail seen_buf work pairs
                             capbind capenv captrail nnodes capwork mask)`,
  let DGX_VM_PRES =
    FIRST_ASSUM (fun pth ->
      if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
         can (find_term ((=) `576`)) (concl pth) then
        MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN CONJ_TAC THENL [
          FIRST_X_ASSUM (fun h ->
            if is_comb (concl h) && is_comb (rator (concl h)) &&
               rator (rator (concl h)) = `vm_mem:A->x86state->bool` && rand (concl h) = `s0:x86state`
            then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC
            else fail());
          ASM_REWRITE_TAC[SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `576`
        ]
      else fail()) in
  let DGX_RO_PRES =
    (MATCH_MP_TAC EXT_DGX_RO_PRESERVED ORELSE
     (fun (_, w) -> failwith ("DGX_RO_PRES: not ro_mem goal: " ^ string_of_term w))) THEN
    MAP_EVERY EXISTS_TAC [`pc:num`; `out_fail:int64`; `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`;
                          `work:int64`; `pairs:int64`; `capbind:num`; `capenv:num`; `captrail:int64`;
                          `capwork:int64`; `mask:int64`; `stackpointer:int64`; `s0:x86state`] THEN
    REPEAT CONJ_TAC THENL [
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM (fun h ->
        if is_comb (concl h) && fst (strip_comb (concl h)) = `ext_decide_guards_ro_mem` then
          MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC
        else fail());
      REWRITE_TAC[dgx_write_frame; ext_core_ws_frame; SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `576`
    ] in
  let DGX_OUT_PRES =
    (fun (asl, w as gl) ->
      if is_imp w && fst (dest_imp w) = `~(out_fail:int64 = word 0)` then
        ((DISCH_THEN (fun h ->
            ASSUME_TAC h THEN
            EVERY_ASSUM (fun th ->
              if is_imp (concl th) && fst (dest_imp (concl th)) = concl h
              then STRIP_ASSUME_TAC (MP th h)
              else ALL_TAC)) THEN
          RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `576`)) THEN
          REWRITE_TAC (stack_frame_rews `576`) THEN
          PRESERVE_READ_BY_MAYCHANGE_TAC THEN
          ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]) gl)
      else failwith "not_out_fail_imp") in
  let DGX_FAIL_DISCHARGE_TAC =
    UNPACK_DGX_NONOVERLAP_TAC THEN
    W (fun (_, w) ->
      let pre = el 1 (snd (strip_comb w)) in
      let rv = rhs (find_term (fun t -> is_eq t && lhs t = `read RAX s`) pre) in
      MP_TAC (SPECL [`pc + 0x896`; `stackpointer:int64`; `returnaddress:int64`;
                     `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`;
                     `out_fail:int64`; `word i:int64`; rv] TCALC_X86_DGX_FAIL_EXIT)) THEN
    ANTS_TAC THENL [
      DISCH_THEN (fun h ->
        ASSUME_TAC h THEN
        FIRST_ASSUM (fun th ->
          if is_imp (concl th) && fst (dest_imp (concl th)) = concl h &&
             can (find_term (fun t -> is_const t && fst (dest_const t) = "nonoverlapping")) (snd (dest_imp (concl th)))
          then STRIP_ASSUME_TAC (MP th h)
          else fail())) THEN
      REWRITE_TAC (stack_frame_rews `576`) THEN CONJ_TAC THEN NONOVERLAPPING_TAC;
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
    ] THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[ARITH_RULE `(pc + 2198) + 393 = pc + 2591`] THEN
      MATCH_MP_TAC BYTES_LOADED_EXT_DECIDE_GUARDS THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[FST; SND] THEN DGX_VM_PRES
    ] in
  INDUCT_TAC THENL
  (* ---- Base case: cnt = 0 (i = val nguards) ---- *)
  [
    REPEAT GEN_TAC THEN
    REWRITE_TAC[decide_guards_ext_loop_spec; dgx_write_frame; ext_core_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `i = val (nguards:int64) /\ val (word i:int64) = i` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL [SAFE_ARITH_TAC;
      REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC (ISPEC `nguards:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 0xa27`
     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
          read RSP s = word_sub (stackpointer:int64) (word 88) /\
          read RAX s = (if any_undet then word 0xffffffffffffffff else word 1) /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
          (vm_mem:A->x86state->bool) (st:A) s` THEN
    CONJ_TAC THENL [
      ASM_CASES_TAC `any_undet:bool` THEN
      (ASM_REWRITE_TAC[] THEN
       ENSURES_INIT_TAC "s0" THEN
       FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_GUARDS) THEN
       UNPACK_DGX_NONOVERLAP_TAC THEN
       ABBREV_TAC `pc_dg = pc + 0x896` THEN
       SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x02a)`
         (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
       [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 42 = pc + 2240`]; ALL_TAC] THEN
       X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (1--2) THEN
       RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
       X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (3--4) THEN
       RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
       X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (5--6) THEN
       ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
       REPEAT CONJ_TAC THEN
       TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
       TRY (EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 401 = pc + 2599`] THEN NO_TAC) THEN
       TRY (DGX_OUT_PRES THEN NO_TAC) THEN
       TRY (DGX_VM_PRES THEN NO_TAC) THEN
       STACK_MAYCHANGE_TAC `576`);
      MP_TAC (SPECL [`pc + 0x896`; `stackpointer:int64`; `returnaddress:int64`;
                     `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`;
                     `(if any_undet then word 0xffffffffffffffff else word 1):int64`] TCALC_X86_DGX_EPILOGUE) THEN
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[ARITH_RULE `(pc + 2198) + 401 = pc + 2599`] THEN
        MATCH_MP_TAC BYTES_LOADED_EXT_DECIDE_GUARDS THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[FST; SND] THEN CONJ_TAC THENL [
          DISCH_TAC THEN SUBGOAL_THEN `read memory s1 = read memory s0`
            (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]) THENL
          [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_SIMP_TAC[]];
          DGX_VM_PRES
        ]
      ]
    ];
    (* ---- Inductive step: cnt = SUC cnt' (i < val nguards) ---- *)
    REPEAT GEN_TAC THEN
    REWRITE_TAC[decide_guards_ext_loop_spec; dgx_write_frame; ext_core_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `i < val (nguards:int64) /\ val (word i:int64) = i /\
                  40 * i + 40 <= 40 * val nguards` STRIP_ASSUME_TAC THENL
    [REPEAT CONJ_TAC THEN TRY SAFE_ARITH_TAC THEN
     REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
     MP_TAC (ISPEC `nguards:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `eg = eval_one_ext_guard_spec flags_fn same_f poss_f arith_f scan_f g_kind g_a g_b i (st:A)` THEN
    ABBREV_TUPLE_TAC "eg" ["grc"; "st1"] THEN
    (* Split: either unknown kind / @apply-flagged EQUAL (jumps straight to .Ldgx_fail = pc+0xa1f),
       or normal guard evaluation (lands at .Ldgx_check = pc+0x9ea with RAX=grc, vm_mem st1). *)
    let IS_DIRECT_FAIL =
      `(~((g_kind:num->int32) (i:num) = word 0) /\ ~(g_kind i = word 6) /\ ~(g_kind i = word 7) /\ ~(g_kind i = word 8) /\
        ~(g_kind i = word 1) /\ ~(g_kind i = word 2) /\ ~(g_kind i = word 5) /\ ~(g_kind i = word 9)) \/
       (g_kind i = word 0 /\
        ~(word_and (word_or ((flags_fn:int32->byte) ((g_a:num->int32) i)) (flags_fn ((g_b:num->int32) i))) (word 16) = word 0))` in
    ASM_CASES_TAC IS_DIRECT_FAIL THENL [
      (* Direct -7 -> .Ldgx_fail (pc + 0xa1f) *)
      SUBGOAL_THEN `grc:int64 = word 0xfffffffffffffff9 /\ st1:A = st` STRIP_ASSUME_TAC THENL
      [MAP_EVERY EXPAND_TAC ["grc"; "st1"; "eg"] THEN
       REWRITE_TAC[eval_one_ext_guard_spec; LET_DEF; LET_END_DEF] THEN
       FIRST_X_ASSUM (DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[FST; SND]; ALL_TAC] THEN
      SUBGOAL_THEN `~(grc:int64 = word 1) /\ ~(grc = word 0xffffffffffffffff)` STRIP_ASSUME_TAC THENL
      [ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_SEQUENCE_TAC `pc + 0xa1f`
       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
            read RSP s = word_sub (stackpointer:int64) (word 88) /\
            read RAX s = word 0xfffffffffffffff9 /\
            read R14 s = out_fail /\ read R15 s = word i /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            (vm_mem:A->x86state->bool) (st:A) s` THEN
      CONJ_TAC THENL [
        FIRST_X_ASSUM (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL [
          (* Unknown guard kind -> default -7 *)
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_GUARDS) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `ext_decide_guards_ro_mem`)) (concl th) then
              let d = REWRITE_RULE[ext_decide_guards_ro_mem; LET_DEF; LET_END_DEF] th in
              STRIP_ASSUME_TAC d THEN
              STRIP_ASSUME_TAC (MP (SPEC `i:num` (el 5 (CONJUNCTS d))) (ASSUME `i < val (nguards:int64)`))
            else fail()) THEN
          ABBREV_TAC `pc_dg = pc + 0x896` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x02a)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 42 = pc + 2240`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (3--5) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[EXT_GUARD_ADDR_40]) THEN
          ABBREV_TAC `gp_i:int64 = word_add guards (word (40 * i))` THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (6--9) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (10--11) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (12--13) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (14--15) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (16--17) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (18--19) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (20--21) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (22--23) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (24--25) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 393 = pc + 2591`] THEN NO_TAC) THEN
          TRY (DGX_VM_PRES THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `576`;
          (* G_EQUAL with @apply flag -> -7 *)
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_GUARDS) THEN
          SUBGOAL_THEN `val (g_a (i:num):int32) < nnodes /\ val (g_b i:int32) < nnodes` STRIP_ASSUME_TAC THENL
          [ASM_MESON_TAC[]; ALL_TAC] THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `ext_decide_guards_ro_mem`)) (concl th) then
              let d = REWRITE_RULE[ext_decide_guards_ro_mem; LET_DEF; LET_END_DEF] th in
              STRIP_ASSUME_TAC d THEN
              ASSUME_TAC (REWRITE_RULE[EXT_NODE_FLAG_BSID_ADDR] (MP (SPEC `(g_a:num->int32) i` (el 4 (CONJUNCTS d))) (ASSUME `val (g_a (i:num):int32) < nnodes`))) THEN
              ASSUME_TAC (REWRITE_RULE[EXT_NODE_FLAG_BSID_ADDR_FLAT] (MP (SPEC `(g_a:num->int32) i` (el 4 (CONJUNCTS d))) (ASSUME `val (g_a (i:num):int32) < nnodes`))) THEN
              ASSUME_TAC (REWRITE_RULE[EXT_NODE_FLAG_BSID_ADDR] (MP (SPEC `(g_b:num->int32) i` (el 4 (CONJUNCTS d))) (ASSUME `val (g_b (i:num):int32) < nnodes`))) THEN
              ASSUME_TAC (REWRITE_RULE[EXT_NODE_FLAG_BSID_ADDR_FLAT] (MP (SPEC `(g_b:num->int32) i` (el 4 (CONJUNCTS d))) (ASSUME `val (g_b (i:num):int32) < nnodes`))) THEN
              STRIP_ASSUME_TAC (MP (SPEC `i:num` (el 5 (CONJUNCTS d))) (ASSUME `i < val (nguards:int64)`))
            else fail()) THEN
          SUBGOAL_THEN `val (word (40 * val (g_a (i:num):int32)):int64) = 40 * val (g_a i) /\
                        val (word (40 * val (g_b i:int32)):int64) = 40 * val (g_b i)` STRIP_ASSUME_TAC THENL
          [CONJ_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
          ABBREV_TAC `pc_dg = pc + 0x896` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x02a)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 42 = pc + 2240`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (3--5) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[EXT_GUARD_ADDR_40]) THEN
          ABBREV_TAC `gp_i:int64 = word_add guards (word (40 * i))` THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (6--9) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (10--13) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EXT_WORD_40_MUL_ZX32]) THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (14--17) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EXT_WORD_40_MUL_ZX32]) THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC [18] THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EXT_FR_OR_BYTE_64; EXT_FR_FLAGS_OR_SIMP]) THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (19--20) THEN
          RESOLVE_RIP_TAC[EXT_ORB_TEST10_EQ; EXT_FR_OR_BYTE_64; EXT_FR_FLAGS_OR_SIMP; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (21--22) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 393 = pc + 2591`] THEN NO_TAC) THEN
          TRY (DGX_VM_PRES THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `576`
        ];
        DGX_FAIL_DISCHARGE_TAC
      ];
      (* Normal guard evaluation: Phase 1 -> pc + 0x9ea (.Ldgx_check), Phase 2 -> branch on grc *)
      ENSURES_SEQUENCE_TAC `pc + 0x9ea`
       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
            read RSP s = word_sub (stackpointer:int64) (word 88) /\
            read RAX s = grc /\
            read RBX s = vm /\ read R12 s = guards /\ read R13 s = nguards /\
            read R14 s = out_fail /\ read R15 s = word i /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = ext /\
            read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
            ext_decide_guards_ro_mem vm ext guards nguards nodes nnodes fn_same fn_poss fn_arith flags_fn g_kind g_a g_b s /\
            (vm_mem:A->x86state->bool) (st1:A) s` THEN
      CONJ_TAC THENL [
        (* Case split on the 4 valid guard groups: EQUAL(0), DIFF(6), ARITH(7/8), SCAN(1/2/5/9) *)
        ASM_CASES_TAC `g_kind (i:num):int32 = word 0` THENL [
          (* --- Case 1: G_EQUAL (0) without @apply --- *)
          SUBGOAL_THEN `word_and (word_or ((flags_fn:int32->byte) ((g_a:num->int32) (i:num))) (flags_fn ((g_b:num->int32) i))) (word 16) = word 0 /\
                        grc:int64 = FST ((same_f:A->int32->int32->int64#A) (st:A) (g_a i) (g_b i)) /\
                        st1:A = SND (same_f st (g_a i) (g_b i))` STRIP_ASSUME_TAC THENL
          [CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
           MAP_EVERY EXPAND_TAC ["grc"; "st1"; "eg"] THEN
           REWRITE_TAC[eval_one_ext_guard_spec; LET_DEF; LET_END_DEF] THEN
           SUBGOAL_THEN `word_and (word_or ((flags_fn:int32->byte) ((g_a:num->int32) (i:num))) (flags_fn ((g_b:num->int32) i))) (word 16) = word 0`
             (fun h -> ASM_REWRITE_TAC[h]) THEN ASM_MESON_TAC[]; ALL_TAC] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x960`
           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                read RSP s = word_sub (stackpointer:int64) (word 88) /\
                read RAX s = grc /\
                read RBX s = vm /\ read R12 s = guards /\ read R13 s = nguards /\
                read R14 s = out_fail /\ read R15 s = word i /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = ext /\
                read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                ext_decide_guards_ro_mem vm ext guards nguards nodes nnodes fn_same fn_poss fn_arith flags_fn g_kind g_a g_b s /\
                (vm_mem:A->x86state->bool) (st1:A) s` THEN
          CONJ_TAC THENL [
            ENSURES_SEQUENCE_TAC `pc:num`
             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                  read RSP s = word_sub (stackpointer:int64) (word 96) /\
                  read (memory :> bytes64 (word_sub (stackpointer:int64) (word 96))) s = word (pc + 0x960) /\
                  read R11 s = fn_same /\ read RDI s = vm /\ read ESI s = g_a i /\ read EDX s = g_b i /\
                  read RBX s = vm /\ read R12 s = guards /\ read R13 s = nguards /\
                  read R14 s = out_fail /\ read R15 s = word i /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = ext /\
                  read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                  ext_decide_guards_ro_mem vm ext guards nguards nodes nnodes fn_same fn_poss fn_arith flags_fn g_kind g_a g_b s /\
                  (vm_mem:A->x86state->bool) (st:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_GUARDS) THEN
              UNPACK_DGX_NONOVERLAP_TAC THEN
              SUBGOAL_THEN `val (g_a (i:num):int32) < nnodes /\ val (g_b i:int32) < nnodes` STRIP_ASSUME_TAC THENL
              [ASM_MESON_TAC[]; ALL_TAC] THEN
              FIRST_ASSUM (fun th ->
                if can (find_term ((=) `ext_decide_guards_ro_mem`)) (concl th) then
                  let d = REWRITE_RULE[ext_decide_guards_ro_mem; LET_DEF; LET_END_DEF] th in
                  STRIP_ASSUME_TAC d THEN
                  ASSUME_TAC (REWRITE_RULE[EXT_NODE_FLAG_BSID_ADDR] (MP (SPEC `(g_a:num->int32) i` (el 4 (CONJUNCTS d))) (ASSUME `val (g_a (i:num):int32) < nnodes`))) THEN
                  ASSUME_TAC (REWRITE_RULE[EXT_NODE_FLAG_BSID_ADDR_FLAT] (MP (SPEC `(g_a:num->int32) i` (el 4 (CONJUNCTS d))) (ASSUME `val (g_a (i:num):int32) < nnodes`))) THEN
                  ASSUME_TAC (REWRITE_RULE[EXT_NODE_FLAG_BSID_ADDR] (MP (SPEC `(g_b:num->int32) i` (el 4 (CONJUNCTS d))) (ASSUME `val (g_b (i:num):int32) < nnodes`))) THEN
                  ASSUME_TAC (REWRITE_RULE[EXT_NODE_FLAG_BSID_ADDR_FLAT] (MP (SPEC `(g_b:num->int32) i` (el 4 (CONJUNCTS d))) (ASSUME `val (g_b (i:num):int32) < nnodes`))) THEN
                  STRIP_ASSUME_TAC (MP (SPEC `i:num` (el 5 (CONJUNCTS d))) (ASSUME `i < val (nguards:int64)`))
                else fail()) THEN
              SUBGOAL_THEN `val (word (40 * val (g_a (i:num):int32)):int64) = 40 * val (g_a i) /\
                            val (word (40 * val (g_b i:int32)):int64) = 40 * val (g_b i)` STRIP_ASSUME_TAC THENL
              [CONJ_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
              ABBREV_TAC `pc_dg = pc + 0x896` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x02a)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 42 = pc + 2240`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (3--5) THEN
              RULE_ASSUM_TAC (REWRITE_RULE[EXT_GUARD_ADDR_40]) THEN
          ABBREV_TAC `gp_i:int64 = word_add guards (word (40 * i))` THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (6--9) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (10--13) THEN
              RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EXT_WORD_40_MUL_ZX32]) THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (14--17) THEN
              RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EXT_WORD_40_MUL_ZX32]) THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC [18] THEN
              RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EXT_FR_OR_BYTE_64; EXT_FR_FLAGS_OR_SIMP]) THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (19--20) THEN
              RESOLVE_RIP_TAC[EXT_ORB_TEST10_EQ; EXT_FR_OR_BYTE_64; EXT_FR_FLAGS_OR_SIMP; VAL_WORD_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (21--24) THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
              TRY_CONJS_TAC [
                PRESERVE_EXT_BYTES_TAC;
                EXPAND_TAC "pc_dg" THEN WORD_PC_TAC;
                EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 202 = pc + 2400`];
                PRESERVE_REG32_TAC ESI;
                PRESERVE_REG32_TAC EDX;
                ALL_TAC
              ] THEN
              REPEAT CONJ_TAC THEN
              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `576`)) THEN REWRITE_TAC (stack_frame_rews `576`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              (fun (asl, w as gl) -> if is_imp w && fst (dest_imp w) = `~(out_fail:int64 = word 0)` then DGX_OUT_PRES gl else ALL_TAC gl) THEN
              TRY (DGX_RO_PRES THEN NO_TAC) THEN
              TRY (DGX_VM_PRES THEN NO_TAC) THEN
              (STACK_MAYCHANGE_TAC `576` ORELSE (fun (_, w) -> failwith ("dgx_eq_pre failed: " ^ string_of_term w)));
              (* Trampoline -> fn_same *)
              UNPACK_DGX_NONOVERLAP_TAC THEN
              MP_TAC (SPECL [`pc:num`; `fn_same:int64`; `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x960):int64`]
                            EXT_TRAMPOLINE_DISPATCH) THEN
              DISCH_THEN (fun dth ->
                FIRST_ASSUM (fun cth ->
                  if can (find_term (fun t -> is_const t && fst (dest_const t) = "ext_same_contract")) (concl cth) then
                    MP_TAC cth
                  else fail()) THEN
                DISCH_THEN (fun cth ->
                  let sc = SPECL [`st:A`; `(g_a:num->int32) i`; `(g_b:num->int32) i`;
                                  `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x960):int64`]
                                 (REWRITE_RULE[ext_same_contract] cth) in
                  MP_TAC (ISPECL
                    [`\s. read RDI s = vm /\ read ESI s = g_a (i:num) /\ read EDX s = g_b i /\ vm_mem (st:A) s`;
                     `\s. read RIP s = word (pc + 0x960) /\
                          read RSP s = word_sub (stackpointer:int64) (word 88) /\
                          read RAX s = FST ((same_f:A->int32->int32->int64#A) (st:A) ((g_a:num->int32) (i:num)) ((g_b:num->int32) i)) /\
                          (vm_mem:A->x86state->bool) (SND ((same_f:A->int32->int32->int64#A) (st:A) ((g_a:num->int32) (i:num)) ((g_b:num->int32) i))) s`;
                     `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                       MAYCHANGE SOME_FLAGS ,,
                       MAYCHANGE [memory :> bytes (word_sub (word_sub (stackpointer:int64) (word 96)) (word 128), 128)] ,,
                       ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs
                                         capbind capenv captrail nnodes capwork mask ,,
                       MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
                  ANTS_TAC THENL [
                    REPEAT CONJ_TAC THENL [
                      NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `576`) THEN NONOVERLAPPING_TAC;
                      NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `576`) THEN NONOVERLAPPING_TAC;
                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
                      REPEAT CONJ_TAC THEN
                      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
                      TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
                      DGX_VM_PRES;
                      BETA_TAC THEN NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[CONJ_ASSOC; SOME_FLAGS; ext_core_ws_frame] THEN TRAMP_ACCEPT_TAC "dgx_same" (REWRITE_RULE[CONJ_ASSOC; SOME_FLAGS; ext_core_ws_frame] (NORM_STACK_RULE sc))
                    ];
                    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                  ])) THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_EXT_TRAMPOLINE) THEN ASM_REWRITE_TAC[];
                NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[ext_core_ws_frame; SOME_FLAGS] THEN
                REWRITE_TAC (stack_frame_rews `576`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                RULE_ASSUM_TAC (REWRITE_RULE[ext_core_ws_frame; SOME_FLAGS]) THEN
                NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `576`)) THEN REWRITE_TAC (stack_frame_rews `576`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (DGX_OUT_PRES THEN NO_TAC) THEN
                DGX_RO_PRES
              ]
            ];
            (* jmp +0x154 (pc + 0x9ea) *)
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_GUARDS) THEN
            ABBREV_TAC `pc_dg = pc + 0x896` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x0ca)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 202 = pc + 2400`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC [1] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 340 = pc + 2538`] THEN NO_TAC) THEN
            TRY (DGX_RO_PRES THEN NO_TAC) THEN
            TRY (DGX_VM_PRES THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `576`
          ];
          ASM_CASES_TAC `g_kind (i:num):int32 = word 6` THENL [
            (* --- Case 2: G_DIFFERENT (6) --- *)
            ABBREV_TAC `pr:int64#A = (poss_f:A->int32->int32->int64#A) (st:A) ((g_a:num->int32) (i:num)) ((g_b:num->int32) i)` THEN
            ABBREV_TUPLE_TAC "pr" ["prc"; "st_p"] THEN
            SUBGOAL_THEN `grc:int64 = (if ival prc < &0 then prc else word_xor prc (word 1)) /\
                          st1:A = st_p` STRIP_ASSUME_TAC THENL
            [MAP_EVERY EXPAND_TAC ["grc"; "st1"; "eg"; "prc"; "st_p"; "pr"] THEN
             REWRITE_TAC[eval_one_ext_guard_spec; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[FST; SND]; ALL_TAC] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x979`
             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                  read RSP s = word_sub (stackpointer:int64) (word 88) /\
                  read RAX s = prc /\
                  read RBX s = vm /\ read R12 s = guards /\ read R13 s = nguards /\
                  read R14 s = out_fail /\ read R15 s = word i /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = ext /\
                  read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                  ext_decide_guards_ro_mem vm ext guards nguards nodes nnodes fn_same fn_poss fn_arith flags_fn g_kind g_a g_b s /\
                  (vm_mem:A->x86state->bool) (st1:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_SEQUENCE_TAC `pc:num`
               `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                    read RSP s = word_sub (stackpointer:int64) (word 96) /\
                    read (memory :> bytes64 (word_sub (stackpointer:int64) (word 96))) s = word (pc + 0x979) /\
                    read R11 s = fn_poss /\ read RDI s = vm /\ read ESI s = g_a i /\ read EDX s = g_b i /\
                    read RBX s = vm /\ read R12 s = guards /\ read R13 s = nguards /\
                    read R14 s = out_fail /\ read R15 s = word i /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = ext /\
                    read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                    ext_decide_guards_ro_mem vm ext guards nguards nodes nnodes fn_same fn_poss fn_arith flags_fn g_kind g_a g_b s /\
                    (vm_mem:A->x86state->bool) (st:A) s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_GUARDS) THEN
                UNPACK_DGX_NONOVERLAP_TAC THEN
                FIRST_ASSUM (fun th ->
                  if can (find_term ((=) `ext_decide_guards_ro_mem`)) (concl th) then
                    let d = REWRITE_RULE[ext_decide_guards_ro_mem; LET_DEF; LET_END_DEF] th in
                    STRIP_ASSUME_TAC d THEN
                    STRIP_ASSUME_TAC (MP (SPEC `i:num` (el 5 (CONJUNCTS d))) (ASSUME `i < val (nguards:int64)`))
                  else fail()) THEN
                ABBREV_TAC `pc_dg = pc + 0x896` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x02a)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 42 = pc + 2240`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
                X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (3--5) THEN
                RULE_ASSUM_TAC (REWRITE_RULE[EXT_GUARD_ADDR_40]) THEN
          ABBREV_TAC `gp_i:int64 = word_add guards (word (40 * i))` THEN
                X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (6--9) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (10--11) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (12--17) THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                TRY_CONJS_TAC [
                  PRESERVE_EXT_BYTES_TAC;
                  EXPAND_TAC "pc_dg" THEN WORD_PC_TAC;
                  EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 227 = pc + 2425`];
                  PRESERVE_REG32_TAC ESI;
                  PRESERVE_REG32_TAC EDX;
                  ALL_TAC
                ] THEN
                REPEAT CONJ_TAC THEN
                TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `576`)) THEN REWRITE_TAC (stack_frame_rews `576`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (DGX_OUT_PRES THEN NO_TAC) THEN
                TRY (DGX_RO_PRES THEN NO_TAC) THEN
                TRY (DGX_VM_PRES THEN NO_TAC) THEN
                (STACK_MAYCHANGE_TAC `576` ORELSE (fun (_, w) -> failwith ("dgx_diff_pre failed: " ^ string_of_term w)));
                (* Trampoline -> fn_poss *)
                UNPACK_DGX_NONOVERLAP_TAC THEN
                MP_TAC (SPECL [`pc:num`; `fn_poss:int64`; `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x979):int64`]
                              EXT_TRAMPOLINE_DISPATCH) THEN
                DISCH_THEN (fun dth ->
                  FIRST_ASSUM (fun cth ->
                    if can (find_term (fun t -> is_const t && fst (dest_const t) = "ext_possible_contract")) (concl cth) then
                      MP_TAC cth
                    else fail()) THEN
                  DISCH_THEN (fun cth ->
                      let pc_th = SPECL [`st:A`; `(g_a:num->int32) i`; `(g_b:num->int32) i`;
                                         `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x979):int64`]
                                        (REWRITE_RULE[ext_possible_contract] cth) in
                      MP_TAC (ISPECL
                        [`\s. read RDI s = vm /\ read ESI s = g_a (i:num) /\ read EDX s = g_b i /\ vm_mem (st:A) s`;
                         `\s. read RIP s = word (pc + 0x979) /\
                              read RSP s = word_sub (stackpointer:int64) (word 88) /\
                              read RAX s = FST ((poss_f:A->int32->int32->int64#A) (st:A) ((g_a:num->int32) (i:num)) ((g_b:num->int32) i)) /\
                              (vm_mem:A->x86state->bool) (SND ((poss_f:A->int32->int32->int64#A) (st:A) ((g_a:num->int32) (i:num)) ((g_b:num->int32) i))) s`;
                         `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                           MAYCHANGE SOME_FLAGS ,,
                           MAYCHANGE [memory :> bytes (word_sub (word_sub (stackpointer:int64) (word 96)) (word 384), 384)] ,,
                           ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs
                                             capbind capenv captrail nnodes capwork mask ,,
                           MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
                      ANTS_TAC THENL [
                        REPEAT CONJ_TAC THENL [
                          NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `576`) THEN NONOVERLAPPING_TAC;
                          NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `576`) THEN NONOVERLAPPING_TAC;
                          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
                          REPEAT CONJ_TAC THEN
                          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                          TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
                          TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
                          DGX_VM_PRES;
                          BETA_TAC THEN NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[CONJ_ASSOC; SOME_FLAGS; ext_core_ws_frame] THEN TRAMP_ACCEPT_TAC "dgx_poss" (REWRITE_RULE[CONJ_ASSOC; SOME_FLAGS; ext_core_ws_frame] (NORM_STACK_RULE pc_th))
                        ];
                        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                      ])) THEN
                REPEAT CONJ_TAC THENL [
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                  MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_EXT_TRAMPOLINE) THEN ASM_REWRITE_TAC[];
                  NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[ext_core_ws_frame; SOME_FLAGS] THEN
                  REWRITE_TAC (stack_frame_rews `576`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                  RULE_ASSUM_TAC (REWRITE_RULE[ext_core_ws_frame; SOME_FLAGS]) THEN
                  NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["prc"; "st_p"; "pr"] THEN ASM_REWRITE_TAC[] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `576`)) THEN REWRITE_TAC (stack_frame_rews `576`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (DGX_OUT_PRES THEN NO_TAC) THEN
                  DGX_RO_PRES
                ]
              ];
              (* Post-poss: test %rax, %rax; js .Ldgx_check; xor $1, %rax; jmp .Ldgx_check *)
              ASM_CASES_TAC `ival (prc:int64) < &0` THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_GUARDS) THEN
                ABBREV_TAC `pc_dg = pc + 0x896` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x0e3)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 227 = pc + 2425`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 340 = pc + 2538`] THEN NO_TAC) THEN
                TRY (DGX_RO_PRES THEN NO_TAC) THEN
                TRY (DGX_VM_PRES THEN NO_TAC) THEN
                STACK_MAYCHANGE_TAC `576`;
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_GUARDS) THEN
                ABBREV_TAC `pc_dg = pc + 0x896` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x0e3)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 227 = pc + 2425`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (3--4) THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 340 = pc + 2538`] THEN NO_TAC) THEN
                TRY (DGX_RO_PRES THEN NO_TAC) THEN
                TRY (DGX_VM_PRES THEN NO_TAC) THEN
                STACK_MAYCHANGE_TAC `576`
              ]
            ];
            ASM_CASES_TAC `g_kind (i:num):int32 = word 7 \/ g_kind i = word 8` THENL [
              (* --- Case 3: G_LESS (7) or G_LE (8) --- *)
              ABBREV_TAC `ea:int64#int64 = (arith_f:A->int32->int64#int64) (st:A) ((g_a:num->int32) (i:num))` THEN
              ABBREV_TUPLE_TAC "ea" ["rc1"; "va"] THEN
              ABBREV_TAC `eb:int64#int64 = (arith_f:A->int32->int64#int64) (st:A) ((g_b:num->int32) (i:num))` THEN
              ABBREV_TUPLE_TAC "eb" ["rc2"; "vb"] THEN
              SUBGOAL_THEN
                `st1:A = st /\
                 grc:int64 = (if ival (rc1:int64) <= &0 then rc1
                              else if ival (rc2:int64) <= &0 then rc2
                              else if (g_kind:num->int32) i = word 7 then (if ival (va:int64) < ival (vb:int64) then word 1 else word 0)
                              else (if ival (va:int64) <= ival (vb:int64) then word 1 else word 0))`
                STRIP_ASSUME_TAC THENL
              [MAP_EVERY EXPAND_TAC ["grc"; "st1"; "eg"; "rc1"; "va"; "ea"; "rc2"; "vb"; "eb"] THEN
               REWRITE_TAC[eval_one_ext_guard_spec; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
               ASM_CASES_TAC `ival (rc1:int64) <= &0` THEN ASM_REWRITE_TAC[FST; SND] THEN
               ASM_CASES_TAC `ival (rc2:int64) <= &0` THEN ASM_REWRITE_TAC[FST; SND] THEN
               ASM_CASES_TAC `(g_kind:num->int32) i = word 7` THEN ASM_REWRITE_TAC[FST; SND]; ALL_TAC] THEN
              (* Step 3a: dispatch to .Ldgx_arith (+0x0fb), call fn_arith(vm, g_a i, &va) -> pc + 0x9a4 *)
              ENSURES_SEQUENCE_TAC `pc + 0x9a4`
               `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                    read RSP s = word_sub (stackpointer:int64) (word 88) /\
                    read RAX s = rc1 /\
                    read RBX s = vm /\ read RBP s = word_add guards (word (40 * i)) /\
                    read R12 s = guards /\ read R13 s = nguards /\
                    read R14 s = out_fail /\ read R15 s = word i /\
                    (~(ival rc1 <= &0) ==> read (memory :> bytes64 (word_sub (stackpointer:int64) (word 88))) s = va) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = ext /\
                    read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                    ext_decide_guards_ro_mem vm ext guards nguards nodes nnodes fn_same fn_poss fn_arith flags_fn g_kind g_a g_b s /\
                    (vm_mem:A->x86state->bool) (st:A) s` THEN
              CONJ_TAC THENL [
                ENSURES_SEQUENCE_TAC `pc:num`
                 `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                      read RSP s = word_sub (stackpointer:int64) (word 96) /\
                      read (memory :> bytes64 (word_sub (stackpointer:int64) (word 96))) s = word (pc + 0x9a4) /\
                      read R11 s = fn_arith /\ read RDI s = vm /\ read ESI s = g_a i /\
                      read RDX s = word_sub (stackpointer:int64) (word 88) /\
                      read RBX s = vm /\ read RBP s = word_add guards (word (40 * i)) /\
                      read R12 s = guards /\ read R13 s = nguards /\
                      read R14 s = out_fail /\ read R15 s = word i /\
                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = ext /\
                      read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                      ext_decide_guards_ro_mem vm ext guards nguards nodes nnodes fn_same fn_poss fn_arith flags_fn g_kind g_a g_b s /\
                      (vm_mem:A->x86state->bool) (st:A) s` THEN
                CONJ_TAC THENL [
                  FIRST_X_ASSUM DISJ_CASES_TAC THENL
                  (let arith_body extra_steps =
                     ENSURES_INIT_TAC "s0" THEN
                     FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_GUARDS) THEN
                     UNPACK_DGX_NONOVERLAP_TAC THEN
                     FIRST_ASSUM (fun th ->
                       if can (find_term ((=) `ext_decide_guards_ro_mem`)) (concl th) then
                         let d = REWRITE_RULE[ext_decide_guards_ro_mem; LET_DEF; LET_END_DEF] th in
                         STRIP_ASSUME_TAC d THEN
                         STRIP_ASSUME_TAC (MP (SPEC `i:num` (el 5 (CONJUNCTS d))) (ASSUME `i < val (nguards:int64)`))
                       else fail()) THEN
                     ABBREV_TAC `pc_dg = pc + 0x896` THEN
                     SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x02a)`
                       (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 42 = pc + 2240`]; ALL_TAC] THEN
                     X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (1--2) THEN
                     RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
                     X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (3--5) THEN
                     RULE_ASSUM_TAC (REWRITE_RULE[EXT_GUARD_ADDR_40]) THEN
                     ABBREV_TAC `gp_i:int64 = word_add guards (word (40 * i))` THEN
                     X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (6--9) THEN
                     RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                     X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (10--11) THEN
                     RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                     X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (12--13) THEN
                     RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ;
                                     VAL_WORD; DIMINDEX_32; ARITH_RULE `~(8 MOD 2 EXP 32 = 7 MOD 2 EXP 32)`] THEN
                     extra_steps THEN
                     ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                     TRY_CONJS_TAC [
                       PRESERVE_EXT_BYTES_TAC;
                       EXPAND_TAC "pc_dg" THEN WORD_PC_TAC;
                       EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 270 = pc + 2468`];
                       PRESERVE_REG32_TAC ESI;
                       ALL_TAC
                     ] THEN
                     REPEAT CONJ_TAC THEN
                     TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `576`)) THEN REWRITE_TAC (stack_frame_rews `576`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                     TRY (DGX_OUT_PRES THEN NO_TAC) THEN
                     TRY (DGX_RO_PRES THEN NO_TAC) THEN
                     TRY (DGX_VM_PRES THEN NO_TAC) THEN
                     (STACK_MAYCHANGE_TAC `576` ORELSE (fun (_, w) -> failwith ("dgx_arith1_pre failed: " ^ string_of_term w))) in
                   [arith_body (X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (14--18));
                    arith_body (X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (14--15) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (16--20))]);
                  (* Trampoline -> fn_arith(vm, g_a i, sp-88) *)
                  UNPACK_DGX_NONOVERLAP_TAC THEN
                  MP_TAC (SPECL [`pc:num`; `fn_arith:int64`; `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x9a4):int64`]
                                EXT_TRAMPOLINE_DISPATCH) THEN
                  DISCH_THEN (fun dth ->
                    FIRST_ASSUM (fun cth ->
                      if can (find_term (fun t -> is_const t && fst (dest_const t) = "ext_eval_arith_contract")) (concl cth) then
                        MP_TAC cth
                      else fail()) THEN
                    DISCH_THEN (fun cth ->
                        let ac = MP (SPECL [`st:A`; `(g_a:num->int32) i`; `word_sub (stackpointer:int64) (word 88)`;
                                            `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x9a4):int64`]
                                           (REWRITE_RULE[ext_eval_arith_contract] cth))
                                    (prove (`nonoverlapping (word_sub (word_sub (stackpointer:int64) (word 96)) (word 64), 72)
                                                            (word_sub (stackpointer:int64) (word 88), 8)`,
                                            NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `576`) THEN NONOVERLAPPING_TAC)) in
                        MP_TAC (ISPECL
                          [`\s. read RDI s = vm /\ read ESI s = g_a (i:num) /\ read RDX s = word_sub (stackpointer:int64) (word 88) /\ vm_mem (st:A) s`;
                           `\s. read RIP s = word (pc + 0x9a4) /\
                                read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                read RAX s = FST ((arith_f:A->int32->int64#int64) (st:A) ((g_a:num->int32) (i:num))) /\
                                (~(ival (FST ((arith_f:A->int32->int64#int64) st ((g_a:num->int32) i))) <= &0)
                                 ==> read (memory :> bytes64 (word_sub (stackpointer:int64) (word 88))) s = SND ((arith_f:A->int32->int64#int64) st ((g_a:num->int32) i))) /\
                                (vm_mem:A->x86state->bool) (st:A) s`;
                           `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                             MAYCHANGE SOME_FLAGS ,,
                             MAYCHANGE [memory :> bytes (word_sub (word_sub (stackpointer:int64) (word 96)) (word 64), 64);
                                        memory :> bytes (word_sub (stackpointer:int64) (word 88), 8)] ,,
                             MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
                        ANTS_TAC THENL [
                          REPEAT CONJ_TAC THENL [
                            NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `576`) THEN NONOVERLAPPING_TAC;
                            NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `576`) THEN NONOVERLAPPING_TAC;
                            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
                            REPEAT CONJ_TAC THEN
                            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                            TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
                            DGX_VM_PRES;
                            BETA_TAC THEN NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[CONJ_ASSOC; SOME_FLAGS; ext_core_ws_frame] THEN TRAMP_ACCEPT_TAC "dgx_arith1" (REWRITE_RULE[CONJ_ASSOC; SOME_FLAGS; ext_core_ws_frame] (NORM_STACK_RULE ac))
                          ];
                          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                        ])) THEN
                  REPEAT CONJ_TAC THENL [
                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                    MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_EXT_TRAMPOLINE) THEN ASM_REWRITE_TAC[];
                    NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[ext_core_ws_frame; SOME_FLAGS] THEN
                    REWRITE_TAC (stack_frame_rews `576`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                    NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["rc1"; "va"; "ea"] THEN ASM_REWRITE_TAC[] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `576`)) THEN REWRITE_TAC (stack_frame_rews `576`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (DGX_OUT_PRES THEN NO_TAC) THEN
                    DGX_RO_PRES
                  ]
                ];
                (* Step 3b: branch on ival rc1 <= 0 *)
                ASM_CASES_TAC `ival (rc1:int64) <= &0` THENL [
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_GUARDS) THEN
                  ABBREV_TAC `pc_dg = pc + 0x896` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x10e)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 270 = pc + 2468`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (1--2) THEN
                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0; EXT_TEST64_JLE_EQ] THEN
                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                  TRY (EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 340 = pc + 2538`] THEN NO_TAC) THEN
                  TRY (DGX_RO_PRES THEN NO_TAC) THEN
                  TRY (DGX_VM_PRES THEN NO_TAC) THEN
                  STACK_MAYCHANGE_TAC `576`;
                  (* rc1 > 0: call fn_arith(vm, g_b i, sp-80) -> pc + 0x9c2 *)
                  ENSURES_SEQUENCE_TAC `pc + 0x9c2`
                   `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                        read RSP s = word_sub (stackpointer:int64) (word 88) /\
                        read RAX s = rc2 /\
                        read RBX s = vm /\ read RBP s = word_add guards (word (40 * i)) /\
                        read R12 s = guards /\ read R13 s = nguards /\
                        read R14 s = out_fail /\ read R15 s = word i /\
                        read (memory :> bytes64 (word_sub (stackpointer:int64) (word 88))) s = va /\
                        (~(ival rc2 <= &0) ==> read (memory :> bytes64 (word_sub (stackpointer:int64) (word 80))) s = vb) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = ext /\
                        read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                        ext_decide_guards_ro_mem vm ext guards nguards nodes nnodes fn_same fn_poss fn_arith flags_fn g_kind g_a g_b s /\
                        (vm_mem:A->x86state->bool) (st:A) s` THEN
                  CONJ_TAC THENL [
                    ENSURES_SEQUENCE_TAC `pc:num`
                     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                          read RSP s = word_sub (stackpointer:int64) (word 96) /\
                          read (memory :> bytes64 (word_sub (stackpointer:int64) (word 96))) s = word (pc + 0x9c2) /\
                          read R11 s = fn_arith /\ read RDI s = vm /\ read ESI s = g_b i /\
                          read RDX s = word_sub (stackpointer:int64) (word 80) /\
                          read RBX s = vm /\ read RBP s = word_add guards (word (40 * i)) /\
                          read R12 s = guards /\ read R13 s = nguards /\
                          read R14 s = out_fail /\ read R15 s = word i /\
                          read (memory :> bytes64 (word_sub (stackpointer:int64) (word 88))) s = va /\
                          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = ext /\
                          read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                          ext_decide_guards_ro_mem vm ext guards nguards nodes nnodes fn_same fn_poss fn_arith flags_fn g_kind g_a g_b s /\
                          (vm_mem:A->x86state->bool) (st:A) s` THEN
                    CONJ_TAC THENL [
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_GUARDS) THEN
                      UNPACK_DGX_NONOVERLAP_TAC THEN
                      FIRST_ASSUM (fun th ->
                        if can (find_term ((=) `ext_decide_guards_ro_mem`)) (concl th) then
                          let d = REWRITE_RULE[ext_decide_guards_ro_mem; LET_DEF; LET_END_DEF] th in
                          STRIP_ASSUME_TAC d THEN
                          STRIP_ASSUME_TAC (MP (SPEC `i:num` (el 5 (CONJUNCTS d))) (ASSUME `i < val (nguards:int64)`))
                        else fail()) THEN
                      ABBREV_TAC `gp_i:int64 = word_add guards (word (40 * i))` THEN
                      ABBREV_TAC `pc_dg = pc + 0x896` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x10e)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 270 = pc + 2468`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0; EXT_TEST64_JLE_EQ] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (3--8) THEN
                      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                      TRY_CONJS_TAC [
                        PRESERVE_EXT_BYTES_TAC;
                        EXPAND_TAC "pc_dg" THEN WORD_PC_TAC;
                        EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 300 = pc + 2498`];
                        PRESERVE_REG32_TAC ESI;
                        ALL_TAC
                      ] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `576`)) THEN REWRITE_TAC (stack_frame_rews `576`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (DGX_OUT_PRES THEN NO_TAC) THEN
                      TRY (DGX_RO_PRES THEN NO_TAC) THEN
                      TRY (DGX_VM_PRES THEN NO_TAC) THEN
                      (STACK_MAYCHANGE_TAC `576` ORELSE (fun (_, w) -> failwith ("dgx_arith2_pre failed: " ^ string_of_term w)));
                      (* Trampoline -> fn_arith(vm, g_b i, sp-80) *)
                      UNPACK_DGX_NONOVERLAP_TAC THEN
                      MP_TAC (SPECL [`pc:num`; `fn_arith:int64`; `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x9c2):int64`]
                                    EXT_TRAMPOLINE_DISPATCH) THEN
                      DISCH_THEN (fun dth ->
                        FIRST_ASSUM (fun cth ->
                          if can (find_term (fun t -> is_const t && fst (dest_const t) = "ext_eval_arith_contract")) (concl cth) then
                            MP_TAC cth
                          else fail()) THEN
                        DISCH_THEN (fun cth ->
                            let ac = MP (SPECL [`st:A`; `(g_b:num->int32) i`; `word_sub (stackpointer:int64) (word 80)`;
                                                `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x9c2):int64`]
                                               (REWRITE_RULE[ext_eval_arith_contract] cth))
                                        (prove (`nonoverlapping (word_sub (word_sub (stackpointer:int64) (word 96)) (word 64), 72)
                                                                (word_sub (stackpointer:int64) (word 80), 8)`,
                                                NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `576`) THEN NONOVERLAPPING_TAC)) in
                            MP_TAC (ISPECL
                              [`\s. read RDI s = vm /\ read ESI s = g_b (i:num) /\ read RDX s = word_sub (stackpointer:int64) (word 80) /\ vm_mem (st:A) s`;
                               `\s. read RIP s = word (pc + 0x9c2) /\
                                    read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                    read RAX s = FST ((arith_f:A->int32->int64#int64) (st:A) ((g_b:num->int32) (i:num))) /\
                                    (~(ival (FST ((arith_f:A->int32->int64#int64) st ((g_b:num->int32) i))) <= &0)
                                     ==> read (memory :> bytes64 (word_sub (stackpointer:int64) (word 80))) s = SND ((arith_f:A->int32->int64#int64) st ((g_b:num->int32) i))) /\
                                    (vm_mem:A->x86state->bool) (st:A) s`;
                               `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                                 MAYCHANGE SOME_FLAGS ,,
                                 MAYCHANGE [memory :> bytes (word_sub (word_sub (stackpointer:int64) (word 96)) (word 64), 64);
                                            memory :> bytes (word_sub (stackpointer:int64) (word 80), 8)] ,,
                                 MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
                            ANTS_TAC THENL [
                              REPEAT CONJ_TAC THENL [
                                NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `576`) THEN NONOVERLAPPING_TAC;
                                NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `576`) THEN NONOVERLAPPING_TAC;
                                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
                                REPEAT CONJ_TAC THEN
                                TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
                                DGX_VM_PRES;
                                BETA_TAC THEN NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[CONJ_ASSOC; SOME_FLAGS; ext_core_ws_frame] THEN TRAMP_ACCEPT_TAC "dgx_arith2" (REWRITE_RULE[CONJ_ASSOC; SOME_FLAGS; ext_core_ws_frame] (NORM_STACK_RULE ac))
                              ];
                              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                            ])) THEN
                      REPEAT CONJ_TAC THENL [
                        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                        MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_EXT_TRAMPOLINE) THEN ASM_REWRITE_TAC[];
                        NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[ext_core_ws_frame; SOME_FLAGS] THEN
                        REWRITE_TAC (stack_frame_rews `576`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                        NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["rc2"; "vb"; "eb"] THEN ASM_REWRITE_TAC[] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `576`)) THEN REWRITE_TAC (stack_frame_rews `576`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (DGX_OUT_PRES THEN NO_TAC) THEN
                        DGX_RO_PRES
                      ]
                    ];
                    (* Step 3c: branch on ival rc2 <= 0, then compare va vs vb *)
                    ASM_CASES_TAC `ival (rc2:int64) <= &0` THENL [
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_GUARDS) THEN
                      ABBREV_TAC `pc_dg = pc + 0x896` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x12c)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 300 = pc + 2498`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0; EXT_TEST64_JLE_EQ] THEN
                      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                      TRY (EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 340 = pc + 2538`] THEN NO_TAC) THEN
                      TRY (DGX_RO_PRES THEN NO_TAC) THEN
                      TRY (DGX_VM_PRES THEN NO_TAC) THEN
                      STACK_MAYCHANGE_TAC `576`;
                      ASM_CASES_TAC `g_kind (i:num):int32 = word 7` THENL [
                        ENSURES_INIT_TAC "s0" THEN
                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_GUARDS) THEN
                        FIRST_ASSUM (fun th ->
                          if can (find_term ((=) `ext_decide_guards_ro_mem`)) (concl th) then
                            let d = REWRITE_RULE[ext_decide_guards_ro_mem; LET_DEF; LET_END_DEF] th in
                            STRIP_ASSUME_TAC d THEN
                            STRIP_ASSUME_TAC (MP (SPEC `i:num` (el 5 (CONJUNCTS d))) (ASSUME `i < val (nguards:int64)`))
                          else fail()) THEN
                        ABBREV_TAC `gp_i:int64 = word_add guards (word (40 * i))` THEN
                        ABBREV_TAC `pc_dg = pc + 0x896` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x12c)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 300 = pc + 2498`]; ALL_TAC] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (1--2) THEN
                        RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0; EXT_TEST64_JLE_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (3--6) THEN
                        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (7--9) THEN
                        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[EXT_CMP64_SETL_ZBL] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                        TRY (EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 340 = pc + 2538`] THEN NO_TAC) THEN
                        TRY (DGX_RO_PRES THEN NO_TAC) THEN
                        TRY (DGX_VM_PRES THEN NO_TAC) THEN
                        STACK_MAYCHANGE_TAC `576`;
                        ENSURES_INIT_TAC "s0" THEN
                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_GUARDS) THEN
                        FIRST_ASSUM (fun th ->
                          if can (find_term ((=) `ext_decide_guards_ro_mem`)) (concl th) then
                            let d = REWRITE_RULE[ext_decide_guards_ro_mem; LET_DEF; LET_END_DEF] th in
                            STRIP_ASSUME_TAC d THEN
                            STRIP_ASSUME_TAC (MP (SPEC `i:num` (el 5 (CONJUNCTS d))) (ASSUME `i < val (nguards:int64)`))
                          else fail()) THEN
                        ABBREV_TAC `gp_i:int64 = word_add guards (word (40 * i))` THEN
                        ABBREV_TAC `pc_dg = pc + 0x896` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x12c)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 300 = pc + 2498`]; ALL_TAC] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (1--2) THEN
                        RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0; EXT_TEST64_JLE_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (3--6) THEN
                        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (7--10) THEN
                        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[EXT_CMP64_SETLE_ZBL] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                        TRY (EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 340 = pc + 2538`] THEN NO_TAC) THEN
                        TRY (DGX_RO_PRES THEN NO_TAC) THEN
                        TRY (DGX_VM_PRES THEN NO_TAC) THEN
                        STACK_MAYCHANGE_TAC `576`
                      ]
                    ]
                  ]
                ]
              ];
              (* --- Case 4: G_NONE(1), G_COUNT(2), G_ANY(5), G_COLLECT(9) -> guard_scan_ext --- *)
              SUBGOAL_THEN `g_kind (i:num):int32 = word 1 \/ g_kind i = word 2 \/ g_kind i = word 5 \/ g_kind i = word 9`
                ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
              SUBGOAL_THEN `grc:int64 = FST (scan_f (st:A) (i:num)) /\ st1:A = SND (scan_f st i)` STRIP_ASSUME_TAC THENL
              [MAP_EVERY EXPAND_TAC ["grc"; "st1"; "eg"] THEN
               REWRITE_TAC[eval_one_ext_guard_spec; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
              ENSURES_SEQUENCE_TAC `pc + 0x98f`
               `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                    read RSP s = word_sub (stackpointer:int64) (word 88) /\
                    read RAX s = grc /\
                    read RBX s = vm /\ read R12 s = guards /\ read R13 s = nguards /\
                    read R14 s = out_fail /\ read R15 s = word i /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = ext /\
                    read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                    ext_decide_guards_ro_mem vm ext guards nguards nodes nnodes fn_same fn_poss fn_arith flags_fn g_kind g_a g_b s /\
                    (vm_mem:A->x86state->bool) (st1:A) s` THEN
              CONJ_TAC THENL [
                ENSURES_SEQUENCE_TAC `pc + 0x5a6`
                 `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                      read RSP s = word_sub (stackpointer:int64) (word 96) /\
                      read (memory :> bytes64 (word_sub (stackpointer:int64) (word 96))) s = word (pc + 0x98f) /\
                      read RDI s = vm /\ read RSI s = ext /\ read RDX s = word_add guards (word (40 * i)) /\
                      read RBX s = vm /\ read RBP s = word_add guards (word (40 * i)) /\
                      read R12 s = guards /\ read R13 s = nguards /\
                      read R14 s = out_fail /\ read R15 s = word i /\
                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = ext /\
                      read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                      ext_decide_guards_ro_mem vm ext guards nguards nodes nnodes fn_same fn_poss fn_arith flags_fn g_kind g_a g_b s /\
                      (vm_mem:A->x86state->bool) (st:A) s` THEN
                CONJ_TAC THENL [
                  (let SCAN_DISPATCH_TAC extra_cmps =
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_GUARDS) THEN
                    UNPACK_DGX_NONOVERLAP_TAC THEN
                    FIRST_ASSUM (fun th ->
                      if can (find_term ((=) `ext_decide_guards_ro_mem`)) (concl th) then
                        let d = REWRITE_RULE[ext_decide_guards_ro_mem; LET_DEF; LET_END_DEF] th in
                        STRIP_ASSUME_TAC d THEN
                        STRIP_ASSUME_TAC (MP (SPEC `i:num` (el 5 (CONJUNCTS d))) (ASSUME `i < val (nguards:int64)`))
                      else fail()) THEN
                    ABBREV_TAC `pc_dg = pc + 0x896` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x02a)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 42 = pc + 2240`]; ALL_TAC] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (3--5) THEN
                    RULE_ASSUM_TAC (REWRITE_RULE[EXT_GUARD_ADDR_40]) THEN
          ABBREV_TAC `gp_i:int64 = word_add guards (word (40 * i))` THEN
                    X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (6--9) THEN
                    RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (10--11) THEN
                    RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (12--13) THEN
                    RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (14--15) THEN
                    RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    extra_cmps THEN
                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                    TRY_CONJS_TAC [
                      PRESERVE_EXT_BYTES_TAC;
                      EXPAND_TAC "pc_dg" THEN WORD_PC_TAC;
                      EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 249 = pc + 2447`];
                      ALL_TAC
                    ] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `576`)) THEN REWRITE_TAC (stack_frame_rews `576`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (DGX_OUT_PRES THEN NO_TAC) THEN
                    TRY (DGX_RO_PRES THEN NO_TAC) THEN
                    TRY (DGX_VM_PRES THEN NO_TAC) THEN
                    STACK_MAYCHANGE_TAC `576` in
                  REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC (ASSUME `g_kind (i:num):int32 = word 1 \/ g_kind i = word 2 \/ g_kind i = word 5 \/ g_kind i = word 9`) THENL [
                    SCAN_DISPATCH_TAC
                      (X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (16--17) THEN
                       RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                       X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (18--20));
                    SCAN_DISPATCH_TAC
                      (X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (16--17) THEN
                       RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ;
                                       VAL_WORD; DIMINDEX_32; ARITH_RULE `~(2 MOD 2 EXP 32 = 1 MOD 2 EXP 32)`] THEN
                       X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (18--19) THEN
                       RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                       X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (20--22));
                    SCAN_DISPATCH_TAC
                      (X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (16--17) THEN
                       RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ;
                                       VAL_WORD; DIMINDEX_32; ARITH_RULE `~(5 MOD 2 EXP 32 = 1 MOD 2 EXP 32)`] THEN
                       X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (18--19) THEN
                       RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ;
                                       VAL_WORD; DIMINDEX_32; ARITH_RULE `~(5 MOD 2 EXP 32 = 2 MOD 2 EXP 32)`] THEN
                       X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (20--21) THEN
                       RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                       X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (22--24));
                    SCAN_DISPATCH_TAC
                      (X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (16--17) THEN
                       RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ;
                                       VAL_WORD; DIMINDEX_32; ARITH_RULE `~(9 MOD 2 EXP 32 = 1 MOD 2 EXP 32)`] THEN
                       X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (18--19) THEN
                       RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ;
                                       VAL_WORD; DIMINDEX_32; ARITH_RULE `~(9 MOD 2 EXP 32 = 2 MOD 2 EXP 32)`] THEN
                       X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (20--21) THEN
                       RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ;
                                       VAL_WORD; DIMINDEX_32; ARITH_RULE `~(9 MOD 2 EXP 32 = 5 MOD 2 EXP 32)`] THEN
                       X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (22--23) THEN
                       RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                       X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (24--26))
                  ]);
                  (* Direct call to tcalc_x86_guard_scan_ext via ext_guard_scan_ext_contract *)
                  UNPACK_DGX_NONOVERLAP_TAC THEN
                  FIRST_ASSUM (fun cth ->
                    if can (find_term (fun t -> is_const t && fst (dest_const t) = "ext_guard_scan_ext_contract")) (concl cth) then
                      MP_TAC cth
                    else fail()) THEN
                  DISCH_THEN (fun cth ->
                    let gsc = MP (SPECL [`st:A`; `i:num`; `word_sub (stackpointer:int64) (word 96)`;
                                         `word (pc + 0x98f):int64`;
                                         `vm:int64`; `word_add guards (word (40 * i)):int64`;
                                         `guards:int64`; `nguards:int64`; `out_fail:int64`; `word i:int64`]
                                        (REWRITE_RULE[ext_guard_scan_ext_contract] cth))
                                 (ASSUME `i < val (nguards:int64)`) in
                    MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE gsc))) THEN
                  REPEAT CONJ_TAC THENL [
                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                    NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[ext_core_ws_frame; SOME_FLAGS] THEN
                    REWRITE_TAC (stack_frame_rews `576`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                    RULE_ASSUM_TAC (REWRITE_RULE[ext_core_ws_frame; SOME_FLAGS]) THEN
                    NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `576`)) THEN REWRITE_TAC (stack_frame_rews `576`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (DGX_OUT_PRES THEN NO_TAC) THEN
                    DGX_RO_PRES
                  ]
                ];
                (* jmp +0x154 (pc + 0x9ea) *)
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_GUARDS) THEN
                ABBREV_TAC `pc_dg = pc + 0x896` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x0f9)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 249 = pc + 2447`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC [1] THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 340 = pc + 2538`] THEN NO_TAC) THEN
                TRY (DGX_RO_PRES THEN NO_TAC) THEN
                TRY (DGX_VM_PRES THEN NO_TAC) THEN
                STACK_MAYCHANGE_TAC `576`
              ]
            ]
          ]
        ];
        (* Phase 2: .Ldgx_check (pc + 0x9ea): branch on grc = 1, grc = -1, else .Ldgx_fail *)
        ASM_CASES_TAC `grc:int64 = word 1` THENL [
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x8c0`
           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                read RSP s = word_sub (stackpointer:int64) (word 88) /\
                read RBX s = vm /\ read R12 s = guards /\ read R13 s = nguards /\
                read R14 s = out_fail /\ read R15 s = word (SUC i) /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = ext /\
                read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                ext_decide_guards_ro_mem vm ext guards nguards nodes nnodes fn_same fn_poss fn_arith flags_fn g_kind g_a g_b s /\
                (vm_mem:A->x86state->bool) (st1:A) s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_GUARDS) THEN
            ABBREV_TAC `pc_dg = pc + 0x896` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x154)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 340 = pc + 2538`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (3--4) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1; GSYM WORD_ADD] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_dg" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (DGX_RO_PRES THEN NO_TAC) THEN
            TRY (DGX_VM_PRES THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `576`;
            FIRST_X_ASSUM (MP_TAC o SPECL
              [`pc:num`; `vm:int64`; `ext:int64`; `guards:int64`; `nguards:int64`; `nodes:int64`;
               `out_fail:int64`; `out_fail0:int64`;
               `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
               `nnodes:num`; `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
               `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
               `vm_mem:A->x86state->bool`; `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
               `arith_f:A->int32->int64#int64`; `scan_f:A->num->int64#A`;
               `flags_fn:int32->byte`; `g_kind:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
               `SUC i`; `any_undet:bool`; `st1:A`;
               `stackpointer:int64`; `returnaddress:int64`;
               `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
            REWRITE_TAC[dgx_write_frame; ext_core_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
            ANTS_TAC THENL [SAFE_ARITH_TAC; IH_ENSURES_TAC]
          ];
          ASM_CASES_TAC `grc:int64 = word 0xffffffffffffffff` THENL [
            ASM_REWRITE_TAC[] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x8c0`
             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                  read RSP s = word_sub (stackpointer:int64) (word 88) /\
                  read RBX s = vm /\ read R12 s = guards /\ read R13 s = nguards /\
                  read R14 s = out_fail /\ read R15 s = word (SUC i) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = ext /\
                  read (memory :> bytes32 (word_sub stackpointer (word 64))) s = word 1 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                  ext_decide_guards_ro_mem vm ext guards nguards nodes nnodes fn_same fn_poss fn_arith flags_fn g_kind g_a g_b s /\
                  (vm_mem:A->x86state->bool) (st1:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_GUARDS) THEN
              UNPACK_DGX_NONOVERLAP_TAC THEN
              ABBREV_TAC `pc_dg = pc + 0x896` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x154)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 340 = pc + 2538`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (3--4) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (5--7) THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1; GSYM WORD_ADD] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_dg" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `576`)) THEN REWRITE_TAC (stack_frame_rews `576`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              (fun (asl, w as gl) -> if is_imp w && fst (dest_imp w) = `~(out_fail:int64 = word 0)` then DGX_OUT_PRES gl else ALL_TAC gl) THEN
              TRY (DGX_RO_PRES THEN NO_TAC) THEN
              TRY (DGX_VM_PRES THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `576`;
              FIRST_X_ASSUM (MP_TAC o SPECL
                [`pc:num`; `vm:int64`; `ext:int64`; `guards:int64`; `nguards:int64`; `nodes:int64`;
                 `out_fail:int64`; `out_fail0:int64`;
                 `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
                 `nnodes:num`; `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
                 `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
                 `vm_mem:A->x86state->bool`; `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
                 `arith_f:A->int32->int64#int64`; `scan_f:A->num->int64#A`;
                 `flags_fn:int32->byte`; `g_kind:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
                 `SUC i`; `T`; `st1:A`;
                 `stackpointer:int64`; `returnaddress:int64`;
                 `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
              REWRITE_TAC[dgx_write_frame; ext_core_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
              ANTS_TAC THENL [SAFE_ARITH_TAC; IH_ENSURES_TAC]
            ];
            (* grc != 1 and grc != -1: jump to .Ldgx_fail (pc + 0xa1f) *)
            ASM_REWRITE_TAC[FST; SND] THEN
            ENSURES_SEQUENCE_TAC `pc + 0xa1f`
             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                  read RSP s = word_sub (stackpointer:int64) (word 88) /\
                  read RAX s = grc /\
                  read R14 s = out_fail /\ read R15 s = word i /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  (vm_mem:A->x86state->bool) (st1:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_GUARDS) THEN
              ABBREV_TAC `pc_dg = pc + 0x896` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x154)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 340 = pc + 2538`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (3--4) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC [5] THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 393 = pc + 2591`] THEN NO_TAC) THEN
              TRY (DGX_VM_PRES THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `576`;
              DGX_FAIL_DISCHARGE_TAC
            ]
          ]
        ]
      ]
    ]
  ]);;

(* ========================================================================= *)
(* Top-level theorem: TCALC_X86_DECIDE_GUARDS_EXT_CORRECT (off=0x896, 416B)  *)
(* ========================================================================= *)

let TCALC_X86_DECIDE_GUARDS_EXT_CORRECT = prove
 (`!pc vm ext guards nguards nodes out_fail out_fail0
    bind_p env_p trail seen_buf work pairs
    nnodes capbind capenv captrail capwork mask
    fn_same fn_poss fn_arith
    vm_mem same_f poss_f arith_f scan_f
    flags_fn g_kind g_a g_b st
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ext_same_contract fn_same vm same_f vm_mem
        (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
      ext_possible_contract fn_poss vm poss_f vm_mem
        (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
      ext_eval_arith_contract fn_arith vm arith_f vm_mem /\
      ext_guard_scan_ext_contract pc vm ext guards nguards scan_f vm_mem
        (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
      (!st0:A s s'.
         vm_mem st0 s /\
         (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
          MAYCHANGE SOME_FLAGS ,,
          MAYCHANGE [memory :> bytes (word_sub stackpointer (word 576), 576);
                     memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8)] ,,
          MAYCHANGE [events]) s s'
         ==> vm_mem st0 s') /\
      (!j:num. j < val nguards /\ g_kind j = word 0 ==> val (g_a j) < nnodes /\ val (g_b j) < nnodes) /\
      40 * nnodes <= 2 EXP 64 /\ 40 * val nguards <= 2 EXP 64 /\
      dgx_nonoverlap pc vm ext guards nguards nodes out_fail
                     bind_p env_p trail seen_buf work pairs
                     nnodes capbind capenv captrail capwork mask stackpointer
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                 read RIP s = word (pc + 0x896) /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 read RDI s = vm /\ read RSI s = ext /\ read RDX s = guards /\
                 read RCX s = nguards /\ read R8 s = out_fail /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                 ext_decide_guards_ro_mem vm ext guards nguards nodes nnodes fn_same fn_poss fn_arith flags_fn g_kind g_a g_b s /\
                 vm_mem st s)
            (\s. let res = decide_guards_ext_spec flags_fn same_f poss_f arith_f scan_f
                             g_kind g_a g_b nguards st in
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 read RAX s = FST res /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 (~(out_fail = word 0)
                  ==> read (memory :> bytes64 out_fail) s =
                      if FST (SND res) then word (FST (SND (SND res))) else out_fail0) /\
                 vm_mem (SND (SND (SND res))) s)
            (dgx_write_frame stackpointer out_fail vm bind_p env_p trail seen_buf work pairs
                             capbind capenv captrail nnodes capwork mask)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[decide_guards_ext_spec; dgx_write_frame; ext_core_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + 0x8c0`
   `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
        read RSP s = word_sub (stackpointer:int64) (word 88) /\
        read RBX s = vm /\ read R12 s = guards /\ read R13 s = nguards /\
        read R14 s = out_fail /\ read R15 s = word 0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = ext /\
        read (memory :> bytes32 (word_sub stackpointer (word 64))) s = word 0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
        ext_decide_guards_ro_mem vm ext guards nguards nodes nnodes fn_same fn_poss fn_arith flags_fn g_kind g_a g_b s /\
        (vm_mem:A->x86state->bool) (st:A) s` THEN
  CONJ_TAC THENL [
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_GUARDS) THEN
    UNPACK_DGX_NONOVERLAP_TAC THEN
    ABBREV_TAC `pc_dg = pc + 0x896` THEN
    X86_STEPS_NORM_TAC TCALC_X86_DECIDE_GUARDS_EXT_EXEC (1--14) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_XOR_REFL] THEN
    REPEAT CONJ_TAC THEN
    TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
    TRY (EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 2198) + 42 = pc + 2240`] THEN NO_TAC) THEN
    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `576`)) THEN REWRITE_TAC (stack_frame_rews `576`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (DISCH_THEN (fun h ->
           ASSUME_TAC h THEN
           EVERY_ASSUM (fun th ->
             if is_imp (concl th) && fst (dest_imp (concl th)) = concl h
             then STRIP_ASSUME_TAC (MP th h)
             else ALL_TAC)) THEN
         RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `576`)) THEN
         REWRITE_TAC (stack_frame_rews `576`) THEN
         PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (MATCH_MP_TAC EXT_DGX_RO_PRESERVED THEN
         MAP_EVERY EXISTS_TAC [`pc:num`; `out_fail:int64`; `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`;
                               `work:int64`; `pairs:int64`; `capbind:num`; `capenv:num`; `captrail:int64`;
                               `capwork:int64`; `mask:int64`; `stackpointer:int64`; `s0:x86state`] THEN
         REPEAT CONJ_TAC THENL [
           ASM_REWRITE_TAC[];
           FIRST_X_ASSUM (fun h ->
             if can (find_term ((=) `ext_decide_guards_ro_mem`)) (concl h) then
               MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC
             else fail());
           REWRITE_TAC[dgx_write_frame; ext_core_ws_frame; SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `576`
         ] THEN NO_TAC) THEN
    TRY (FIRST_ASSUM (fun pth ->
           if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
              can (find_term ((=) `576`)) (concl pth) then
             MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
             STACK_MAYCHANGE_TAC `576`
           else fail()) THEN NO_TAC) THEN
    STACK_MAYCHANGE_TAC `576`;
    MP_TAC (SPECL
      [`val (nguards:int64)`; `pc:num`; `vm:int64`; `ext:int64`; `guards:int64`; `nguards:int64`; `nodes:int64`;
       `out_fail:int64`; `out_fail0:int64`;
       `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
       `nnodes:num`; `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
       `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
       `vm_mem:A->x86state->bool`; `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
       `arith_f:A->int32->int64#int64`; `scan_f:A->num->int64#A`;
       `flags_fn:int32->byte`; `g_kind:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
       `0`; `F`; `st:A`;
       `stackpointer:int64`; `returnaddress:int64`;
       `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
      TCALC_X86_DGX_LOOP) THEN
    ASM_REWRITE_TAC[dgx_write_frame; ext_core_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF; SUB_0; LE_0] THEN
    IH_ENSURES_TAC
  ]);;

Printf.printf "[PROVED] TCALC_X86_DECIDE_GUARDS_EXT_CORRECT (off=0x896, 416B)\n%!";;
